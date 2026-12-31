use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::net::{IpAddr, Ipv4Addr, SocketAddr};

use anon_rpc_tor::client::{
    Client, Component, Config, ConnId, Fallback, Input, IsolationKey, Key, Output, RequestId,
    SimLimits, Span, StorageError, StreamId, Target, Transport,
};
use anon_rpc_tor::conn::TlsFailure;
use anon_rpc_tor::kind::Kind;
use anon_rpc_tor::path::cbt;
use anon_rpc_tor::path::guard::Now;
use anon_rpc_tor::path::state;
use anon_rpc_tor::rng::Drbg;
use sha2_hmac::Sha256;

use crate::Draw;
use crate::compress::Encoding;
use crate::dirauth::{self, Authority, ConsensusPlan, Listing, OR_PORT, RelayCrypt, RelayDesc};
use crate::identity::Identity;
use crate::keys;
use crate::onion::{
    Behavior as OnionBehavior, Consensus as OnionConsensus, RelayKeys, Service, ServicePlan,
};
use crate::relay::{Behavior, DirService, Event, Link, Network, PaddingLog, Relay};
use crate::tls::SimTls;
use crate::world::{NOW_S, seeded};

pub const RELAYS: usize = 16;
pub const AUTHORITIES: usize = 3;
pub const FALLBACKS: usize = 4;
pub const GUARDS: usize = 6;
pub const FALLBACKS_FROM: usize = GUARDS;
pub const EXITS_FROM: usize = 10;
pub const STEPS_MAX: u32 = 20_000;
pub const STEP_MS: u64 = 10;
pub const SIM_MD_BATCH_MAX: usize = 2;
pub const SIM_OUTBOX_LEN_MAX: usize = 4_096;
pub const LISTED_ONLY_RELAYS: usize = 1_200;
const LARGE_MD_BATCH_MAX: usize = 500;
const DESC_LEN_MAX_LARGE: u32 = 100_000;
const WRITES_PER_STEP_MAX: usize = 64;
pub const OPENS_MAX: u64 = 4;
pub const PAYLOAD_LEN_MAX: u64 = 60_000;
const BROKEN_TLS_WRITES: u32 = 5;
pub const GUARDS_BACK_MS: u64 = 30_000;
pub const READY_TIMEOUT_MS: u64 = 180_000;
pub const RESTART_DELAY_MIN_MS: u64 = 1_000;
pub const RESTART_DELAY_MAX_MS: u64 = 60_000;
pub const BOOT_RESTARTS_MAX: u32 = 128;
pub const REFRESH_KEEPS_KEYS_ONE_IN: u64 = 8;
pub const BOOT_MS_MAX: u64 = 30_000;
pub const CONNECTS_PER_ATTEMPT_MAX: u32 = 40;
pub const OUTAGE_SEEDS_FROM: u64 = 1 << 32;
const OUTAGE_FROM_MS_MAX: u64 = 400;
const OUTAGE_SHORT_MS_MAX: u64 = 600_000;
pub const OUTAGE_PAST_BOUND_MS: u64 = 4 * 3_600_000;
const OUTAGE_OPEN_MS_MAX: u64 = 300_000;
pub const WAIT_REQUEST: u64 = 2_000;
pub const JOIN_REQUEST: u64 = 3_000;
pub const JOINS_ONE_IN: u64 = 4;
pub const OPEN_TIMEOUT_MS: u64 = 60_000;
pub const OPEN_END_SLACK_MS: u64 = 1_000;
pub const WAIT_STATUS: &str = "waiting to retry the directory: ";
const STALE_REASONS_MAX: usize = 16;
pub const SKEW_S: u64 = 4 * 24 * 3_600;
pub const TOLERATED_SLOW_S: u64 = 12 * 3_600;
const DAY_S: u64 = 24 * 3_600;
const GUARD_CONFIRMED_LIFETIME_S: u64 = 60 * DAY_S;
const GUARD_UNCONFIRMED_LIFETIME_S: u64 = 120 * DAY_S;
pub const CONFIRMED_EXPIRED_AGE_S: u64 = GUARD_CONFIRMED_LIFETIME_S + DAY_S;
pub const ALL_EXPIRED_AGE_S: u64 =
    GUARD_UNCONFIRMED_LIFETIME_S + GUARD_UNCONFIRMED_LIFETIME_S / 10 + DAY_S;
pub const VALID_AFTER_S: u64 = NOW_S - NOW_S % 3_600;
pub const REFRESH_VALID_AFTER_S: u64 = VALID_AFTER_S + 2 * 3_600;
pub const REFRESH_WALL_S: u64 = VALID_AFTER_S + dirauth::CONSENSUS_LIFETIME_S - 60;
const REFRESH_PAYLOAD_LEN: usize = 512;
pub const LATE_STORES_ONE_IN: u64 = 2;
const THROTTLED_PAYLOAD_LEN: usize = 400_000;
const HELD_XOFF_IDLE_MS: u64 = 5_000;
const CERTS_LIFETIME_S: u64 = 30 * 24 * 3_600;
const ECHO_PORT: u16 = 443;
pub const ONION_REQUEST: u64 = 1_000;
pub const ONION_PAYLOAD_LEN_MAX: u64 = 4_000;
pub const INTRO_POINTS: usize = 3;
const ROTATED_ISOLATION: u64 = 3;
const STALL_WAIT_MS: u64 = cbt::FALLBACK_MS_MAX + STEP_MS;
pub const SHARED_RANDOM: dirauth::SharedRandom = dirauth::SharedRandom {
    previous: [0x5a; 32],
    current: [0xa5; 32],
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    None,
    RefuseConnect { relay: usize },
    SilentConnect { relay: usize },
    SilentFallbacks,
    GuardsDown,
    GuardsFlap,
    GuardRetries { create: bool, refusing: usize },
    UnlistedGuard,
    LegacyRelay { relay: usize },
    Outage(Outage),
    SlowCache { relay: usize },
    LyingCache { relay: usize },
    AllCachesLying,
    LyingMicrodescs { relay: usize },
    TruncatingCache { relay: usize },
    ResetCache { relay: usize },
    SilentRelay { relay: usize },
    SilentExit { relay: usize },
    ExtendsRefused,
    SlowerThanHistory,
    RefusingExits,
    ThrottlingExits,
    LostTunnels,
    GuardHangsUp,
    GuardLostAtReady,
    OfflineAtReady,
    MitmTls { relay: usize },
    BrokenTls { relay: usize },
    ClockSkew,
    ToleratedSkew,
    SlowClock,
    LyingClock { relay: usize },
    ObsoleteSoftware,
    CorruptState,
    CorruptConsensus,
    CorruptMicrodesc,
    PermissionDenied,
    CacheReadFailed,
    FullDisk,
    TornAppend,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outage {
    pub from_ms: u64,
    pub back_ms: Option<u64>,
    pub lying_after: bool,
    pub open_during_ms: Option<u64>,
}

impl Outage {
    fn back_within_bound(self) -> bool {
        self.back_ms
            .is_some_and(|back_ms| back_ms < OUTAGE_PAST_BOUND_MS)
    }

    pub fn recovers(self) -> bool {
        !self.lying_after && self.back_within_bound()
    }

    pub fn block_kind(self) -> Kind {
        if self.lying_after && self.back_within_bound() {
            Kind::TorDirectoryError
        } else {
            Kind::TorAccessFailed
        }
    }

    pub fn kind_after_block(self) -> Option<Kind> {
        match (self.back_ms, self.lying_after) {
            (Some(_), false) => None,
            (_, true) => Some(Kind::TorDirectoryError),
            (None, false) => Some(Kind::TorAccessFailed),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub kind: Kind,
    pub reason: String,
    pub at_ms: u64,
    pub restarts: u32,
    pub last_wait: Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Warm {
    Cold,
    Everything,
    WithoutMicrodescs,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenPlan {
    pub isolation: u64,
    pub payload_len: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AddressedOpen {
    pub host: String,
    pub port: u16,
    pub addrport: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalOpen {
    pub host: String,
    pub port: u16,
    pub kind: Kind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reader {
    Prompt,
    Slow {
        bytes: u64,
        every_ms: u64,
        pace_after_bytes: Option<u64>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    pub congestion_control: bool,
    pub encodings: Vec<Encoding>,
    pub fault: Fault,
    pub opens: Vec<OpenPlan>,
    pub warm: Warm,
    pub refresh: bool,
    pub onion: Option<OnionBehavior>,
    pub rotate_guards: bool,
    pub directory: DirectorySize,
    pub later: Vec<OpenPlan>,
    pub stored_cbt: Option<Vec<u8>>,
    pub idle_ms: u64,
    pub first_wave: FirstWave,
    pub exit: Exit,
    pub joining: Vec<OpenPlan>,
    pub latency_ms: u64,
    pub readers: BTreeMap<u64, Reader>,
    pub local: Vec<LocalOpen>,
    pub addressed: Vec<AddressedOpen>,
    pub warm_age_s: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FirstWave {
    StaysOpen,
    ClosesBeforeLater,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exit {
    Close,
    Kill,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DirectorySize {
    Small,
    Large,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Pass([u8; 32]),
    Fail(String),
    Inconclusive(String),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each flag is an independent fact, not a state"
)]
pub struct Observed {
    pub bootstrapped: u32,
    pub boot_failure: Option<Kind>,
    pub boot_failure_detail: Option<String>,
    pub boot_waiting: Option<Kind>,
    pub boot_restarts: u32,
    pub down_connects: u32,
    pub wait_opens: usize,
    pub joined_ms: Option<u64>,
    pub join_answered_ms: Option<u64>,
    pub cut_waits: u32,
    pub ready_at_ms: Option<u64>,
    pub longest_wait_ms: u64,
    pub stale_reasons: Vec<String>,
    pub blocked: Option<Block>,
    pub restarts_after_block: Option<u32>,
    pub rewaited: Option<Kind>,
    pub asked_ms: BTreeMap<u64, u64>,
    pub failed_ms: BTreeMap<u64, u64>,
    pub reason_after_ready: Option<Kind>,
    pub opened: BTreeMap<u64, StreamId>,
    pub echoed: BTreeMap<u64, Vec<u8>>,
    pub failed: BTreeMap<u64, Kind>,
    pub local_failed: BTreeMap<u64, (Kind, u64)>,
    pub ended: BTreeMap<u32, Option<Kind>>,
    pub connected: BTreeSet<u32>,
    pub progress: Vec<String>,
    pub events: Vec<Event>,
    pub warm_events: Vec<Event>,
    pub warm_bootstrapped: u32,
    pub warm_restarted: bool,
    pub warm_held_consensus_len: usize,
    pub warm_refetched: usize,
    pub warm_connects: Vec<usize>,
    pub refresh_dir_relays: Vec<usize>,
    pub unlisted_guards: usize,
    pub refused_connects_ms: Vec<(usize, u64)>,
    pub refused_creates_ms: Vec<(usize, u64)>,
    pub first_refusal_primary: BTreeMap<usize, bool>,
    pub retry_delays_ms: Vec<(usize, u64)>,
    pub unlisted_marked: bool,
    pub window_faults: Vec<String>,
    pub aged_stale_guards: usize,
    pub aged_dropped_live: usize,
    pub refresh_spans: Vec<Span>,
    pub refresh_echoed: bool,
    pub refresh_dropped: Vec<usize>,
    pub refresh_creates: Vec<usize>,
    pub refresh_refetched: usize,
    pub dropped_unlisted: usize,
    pub stalled: usize,
    pub stalls_open: Vec<(usize, u32)>,
    pub sent: BTreeMap<u64, Vec<u8>>,
    pub connects: Vec<usize>,
    pub spans: Vec<Span>,
    pub cpu_ns: BTreeMap<&'static str, u128>,
    pub redundant_stores: u32,
    pub guard_stores_ms: Vec<u64>,
    pub held_consensus_len: usize,
    pub learned_close_ms: Option<u64>,
    pub stored: BTreeMap<Key, Vec<u8>>,
    pub held_microdesc_len: usize,
    pub torn_appends: u32,
    pub md_write_failures: u32,
    pub md_rereads: Vec<MdFileCheck>,
    pub md_file: Option<MdFileCheck>,
    pub idle_links: Option<usize>,
    pub spent_circuits: usize,
    pub refresh_unended: bool,
    pub guard_link_open: Option<bool>,
    pub stale_wakes: Vec<(u64, u64, &'static str)>,
    pub lost_tunnels: usize,
    pub released_xoffs: usize,
    pub unread_max: BTreeMap<u64, u64>,
    pub paced_backlog: BTreeMap<u64, u64>,
    pub answered_ms: BTreeMap<u64, u64>,
    pub hung_up_ms: Option<u64>,
    pub spare_relaunched_ms: Option<u64>,
    pub down_ticks: u32,
    pub sent_after_ready_len: u64,
    pub padding: PaddingLog,
}

pub struct Outcome {
    pub plan: Plan,
    pub digest: [u8; 32],
    pub observed: Observed,
}

fn pick(rng: &mut Drbg, below: u64) -> usize {
    usize::try_from(rng.draw(below)).expect("small")
}

fn fault(rng: &mut Drbg) -> Fault {
    let fallback = FALLBACKS_FROM + pick(rng, FALLBACKS as u64);
    let middle =
        FALLBACKS_FROM + FALLBACKS + pick(rng, (RELAYS - FALLBACKS_FROM - FALLBACKS) as u64);
    match rng.draw(24) {
        0 => Fault::RefuseConnect { relay: fallback },
        1 => Fault::GuardsDown,
        2 => Fault::SlowCache { relay: fallback },
        3 => Fault::LyingCache { relay: fallback },
        4 => Fault::AllCachesLying,
        5 => Fault::TruncatingCache { relay: fallback },
        6 => Fault::ResetCache { relay: fallback },
        7 => Fault::SilentRelay { relay: middle },
        8 => Fault::MitmTls { relay: fallback },
        9 => Fault::ClockSkew,
        10 => Fault::ObsoleteSoftware,
        11 => Fault::CorruptState,
        12 => Fault::PermissionDenied,
        13 => Fault::CacheReadFailed,
        14 => Fault::FullDisk,
        15 => Fault::LyingMicrodescs { relay: middle },
        16 => Fault::SilentConnect { relay: fallback },
        17 => Fault::BrokenTls { relay: fallback },
        _ => Fault::None,
    }
}

pub fn plan(seed: u64) -> Plan {
    if seed >= OUTAGE_SEEDS_FROM {
        return outage_plan(seed);
    }
    drawn_plan(seed)
}

pub fn wait_reason(text: &str) -> Option<&str> {
    let (_, rest) = text.split_once(WAIT_STATUS)?;
    Some(rest.split_once(". ").map_or(rest, |(reason, _)| reason))
}

fn outage_plan(seed: u64) -> Plan {
    let mut rng = seeded(seed, b"client-outage");
    let from_ms = match rng.draw(2) {
        0 => 0,
        _ => 1 + rng.draw(OUTAGE_FROM_MS_MAX),
    };
    let back_ms = match rng.draw(3) {
        0 => Some(from_ms + 1 + rng.draw(OUTAGE_SHORT_MS_MAX)),
        1 => Some(OUTAGE_PAST_BOUND_MS),
        _ => None,
    };
    let outage = Outage {
        from_ms,
        back_ms,
        lying_after: back_ms.is_some() && rng.draw(4) == 0,
        open_during_ms: (rng.draw(2) == 0).then(|| from_ms + rng.draw(OUTAGE_OPEN_MS_MAX)),
    };
    Plan {
        fault: Fault::Outage(outage),
        warm: Warm::Cold,
        refresh: false,
        onion: None,
        ..drawn_plan(seed)
    }
}

fn drawn_plan(seed: u64) -> Plan {
    let mut rng = seeded(seed, b"client-plan");
    let encodings = (0..RELAYS)
        .map(|_| match rng.draw(4) {
            0 => Encoding::Identity,
            1 => Encoding::Deflate,
            2 => Encoding::Zstd { content_size: true },
            _ => Encoding::Zstd {
                content_size: false,
            },
        })
        .collect();
    let opens = (0..=rng.draw(OPENS_MAX))
        .map(|_| OpenPlan {
            isolation: rng.draw(3),
            payload_len: 1 + pick(&mut rng, PAYLOAD_LEN_MAX),
        })
        .collect();
    Plan {
        congestion_control: rng.draw(2) == 0,
        encodings,
        fault: fault(&mut rng),
        opens,
        warm: match (rng.draw(4) == 0, rng.draw(2) == 0) {
            (false, _) => Warm::Cold,
            (true, false) => Warm::Everything,
            (true, true) => Warm::WithoutMicrodescs,
        },
        refresh: rng.draw(4) == 0,
        onion: match rng.draw(12) {
            0..=2 => Some(OnionBehavior::Honest),
            3 => Some(OnionBehavior::Missing),
            4 => Some(OnionBehavior::BadSignature),
            5 => Some(OnionBehavior::IntroRefused),
            6 => Some(OnionBehavior::RendezvousSilent),
            _ => None,
        },
        rotate_guards: rng.draw(2) == 0,
        directory: DirectorySize::Small,
        later: Vec::new(),
        stored_cbt: None,
        idle_ms: 0,
        first_wave: FirstWave::StaysOpen,
        exit: Exit::Close,
        joining: Vec::new(),
        latency_ms: 0,
        readers: BTreeMap::new(),
        local: Vec::new(),
        addressed: Vec::new(),
        warm_age_s: 0,
    }
}

pub const HANG_UP_ONE_IN: u64 = 8;
pub const LATENCY_ONE_IN: u64 = 4;
pub const LATENCY_MS_MIN: u64 = 100;
pub const LATENCY_MS_MAX: u64 = 800;
pub const HELLO_BURST_ONE_IN: u64 = 8;
pub const HELLO_BURST_OPENS_MIN: u64 = 60;
pub const HELLO_BURST_OPENS_MAX: u64 = 120;
pub const HELLO_LEN_MIN: u64 = 1_400;
pub const HELLO_LEN_MAX: u64 = 2_000;
pub const WAVE_ONE_IN: u64 = 16;
pub const WAVE_OPENS_MIN: u64 = 300;
pub const WAVE_OPENS_MAX: u64 = 420;

fn between(rng: &mut Drbg, low: u64, high: u64) -> u64 {
    assert!(low <= high);
    low + rng.draw(high - low + 1)
}

fn burst_drawn(seed: u64, drawn: &mut Plan) {
    let mut rng = seeded(seed, b"client-burst");
    if rng.draw(LATENCY_ONE_IN) == 0 {
        drawn.latency_ms = between(&mut rng, LATENCY_MS_MIN, LATENCY_MS_MAX);
    }
    let Some(isolation) = drawn.opens.first().map(|open| open.isolation) else {
        return;
    };
    let (opens, len_min, len_max) = if rng.draw(HELLO_BURST_ONE_IN) == 0 {
        let opens = between(&mut rng, HELLO_BURST_OPENS_MIN, HELLO_BURST_OPENS_MAX);
        (opens, HELLO_LEN_MIN, HELLO_LEN_MAX)
    } else if rng.draw(WAVE_ONE_IN) == 0 {
        let opens = between(&mut rng, WAVE_OPENS_MIN, WAVE_OPENS_MAX);
        let len = BURST_PAYLOAD_LEN as u64;
        (opens, len, len)
    } else {
        return;
    };
    drawn.opens.extend((0..opens).map(|_| OpenPlan {
        isolation,
        payload_len: usize::try_from(between(&mut rng, len_min, len_max)).expect("small"),
    }));
    if drawn.joining.is_empty() {
        drawn.joining.push(OpenPlan {
            isolation,
            payload_len: usize::try_from(between(&mut rng, len_min, len_max)).expect("small"),
        });
    }
}

pub const PACED_ONE_IN: u64 = 8;
pub const PACED_PAYLOAD_LEN_MIN: u64 = 900_000;
pub const PACED_PAYLOAD_LEN_MAX: u64 = 1_000_000;
pub const SLOW_READ_BYTES_MIN: u64 = 8_192;
pub const SLOW_READ_BYTES_MAX: u64 = 32_768;
pub const SLOW_READ_EVERY_MS_MIN: u64 = 100;
pub const SLOW_READ_EVERY_MS_MAX: u64 = 250;
pub const PACE_AFTER_BYTES: u64 = 128 * 1024;
pub const BESIDE_REQUEST: u64 = 4_000;
pub const BESIDE_AFTER_BYTES: u64 = 200 * 1024;
pub const BESIDE_PAYLOAD_LEN: usize = 4_096;
pub const BESIDE_SLACK_MS: u64 = 200;

fn paced_drawn(seed: u64, drawn: &mut Plan) {
    let mut rng = seeded(seed, b"client-paced");
    if rng.draw(PACED_ONE_IN) != 0 {
        return;
    }
    for request in 0..drawn.opens.len() {
        if rng.draw(2) == 0 {
            let request = u64::try_from(request).expect("few opens");
            drawn.readers.insert(request, Reader::Prompt);
        }
    }
    let request = u64::try_from(drawn.opens.len()).expect("few opens");
    drawn.opens.push(OpenPlan {
        isolation: rng.draw(3),
        payload_len: usize::try_from(between(
            &mut rng,
            PACED_PAYLOAD_LEN_MIN,
            PACED_PAYLOAD_LEN_MAX,
        ))
        .expect("small"),
    });
    let reader = Reader::Slow {
        bytes: between(&mut rng, SLOW_READ_BYTES_MIN, SLOW_READ_BYTES_MAX),
        every_ms: between(&mut rng, SLOW_READ_EVERY_MS_MIN, SLOW_READ_EVERY_MS_MAX),
        pace_after_bytes: (rng.draw(2) == 0).then_some(PACE_AFTER_BYTES),
    };
    drawn.readers.insert(request, reader);
}

pub const LOCAL_ONE_IN: u64 = 4;
pub const LOCAL_OPENS_MAX: u64 = 3;
pub const LOCAL_REQUEST: u64 = 5_000;

pub fn refused_targets() -> Vec<LocalOpen> {
    anon_rpc_tor::sim::refused_targets()
        .map(|refused| LocalOpen {
            host: refused.host.to_owned(),
            port: refused.port,
            kind: refused.kind,
        })
        .collect()
}

fn local_drawn(seed: u64, drawn: &mut Plan) {
    let mut rng = seeded(seed, b"client-local");
    if rng.draw(LOCAL_ONE_IN) != 0 {
        return;
    }
    let refused = refused_targets();
    let count = 1 + rng.draw(LOCAL_OPENS_MAX);
    drawn.local = (0..count)
        .map(|_| refused[pick(&mut rng, refused.len() as u64)].clone())
        .collect();
}

pub const ADDRESSED_ONE_IN: u64 = 3;
pub const ADDRESSED_REQUEST: u64 = 6_000;

fn addressed(written: impl Fn(&str) -> bool) -> Vec<AddressedOpen> {
    anon_rpc_tor::sim::addressed_targets()
        .filter(|target| {
            written(target.host) && target.addrport != format!("{}:{}", target.host, target.port)
        })
        .map(|target| AddressedOpen {
            host: target.host.to_owned(),
            port: target.port,
            addrport: target.addrport.to_owned(),
        })
        .collect()
}

fn addressed_drawn(seed: u64, drawn: &mut Plan) {
    let mut rng = seeded(seed, b"client-addressed");
    if rng.draw(ADDRESSED_ONE_IN) != 0 || drawn.onion.is_some() {
        return;
    }
    let literals = addressed(|host| host.parse::<std::net::Ipv6Addr>().is_ok());
    let cased = addressed(|host| {
        host.parse::<IpAddr>().is_err() && host.bytes().any(|byte| byte.is_ascii_uppercase())
    });
    drawn.addressed = [literals, cased]
        .into_iter()
        .map(|targets| targets[pick(&mut rng, targets.len() as u64)].clone())
        .collect();
}

pub fn hunted_plan(seed: u64) -> Plan {
    let mut drawn = joined_plan(seed);
    burst_drawn(seed, &mut drawn);
    paced_drawn(seed, &mut drawn);
    local_drawn(seed, &mut drawn);
    addressed_drawn(seed, &mut drawn);
    let mut rng = seeded(seed, b"client-hang-up");
    if drawn.fault == Fault::None && rng.draw(HANG_UP_ONE_IN) == 0 {
        drawn.fault = Fault::GuardHangsUp;
    }
    drawn
}

fn joined_plan(seed: u64) -> Plan {
    let mut drawn = plan(seed);
    let mut rng = seeded(seed, b"client-joining");
    let isolation = match drawn.opens.first() {
        Some(open) if rng.draw(JOINS_ONE_IN) == 0 => open.isolation,
        _ => return drawn,
    };
    let crowd = match rng.draw(2) {
        0 => rng.draw(BURST_OPENS),
        _ => 0,
    };
    drawn.opens.extend((0..crowd).map(|_| OpenPlan {
        isolation,
        payload_len: 1 + pick(&mut rng, BACKLOG_PAYLOAD_LEN as u64),
    }));
    drawn.joining.push(OpenPlan {
        isolation,
        payload_len: 1 + pick(&mut rng, PAYLOAD_LEN_MAX),
    });
    drawn
}

fn silent(fault: Fault, relay: usize) -> bool {
    match fault {
        Fault::SilentConnect { relay: silent } => silent == relay,
        Fault::SilentFallbacks => (FALLBACKS_FROM + 2..FALLBACKS_FROM + FALLBACKS).contains(&relay),
        _ => false,
    }
}

pub fn torn_append_plan(seed: u64) -> Plan {
    Plan {
        fault: Fault::TornAppend,
        warm: Warm::Everything,
        refresh: true,
        onion: None,
        ..drawn_plan(seed)
    }
}

pub fn skew_plan(seed: u64, fault: Fault) -> Plan {
    Plan {
        fault,
        warm: Warm::Cold,
        refresh: false,
        ..drawn_plan(seed)
    }
}

pub fn guard_age_plan(seed: u64, warm_age_s: u64) -> Plan {
    Plan {
        fault: Fault::None,
        warm: Warm::Everything,
        refresh: false,
        onion: None,
        warm_age_s,
        ..drawn_plan(seed)
    }
}

pub const GUARD_RETRY_IDLE_MS: u64 = 200_000;
pub const NONPRIMARY_RETRY_IDLE_MS: u64 = 60_000;
pub const PRIMARY_REFUSING: usize = 2;

pub fn guard_retry_plan(seed: u64, create: bool) -> Plan {
    retry_plan(seed, create, PRIMARY_REFUSING)
}

pub fn nonprimary_retry_plan(seed: u64, create: bool) -> Plan {
    retry_plan(seed, create, GUARDS - 1)
}

fn retry_idle_ms(refusing: usize) -> u64 {
    if refusing > PRIMARY_REFUSING {
        NONPRIMARY_RETRY_IDLE_MS
    } else {
        GUARD_RETRY_IDLE_MS
    }
}

pub const UNLISTED_GUARD: usize = 0;
pub const UNLISTED_KEPT_AGE_S: u64 = 19 * DAY_S;
pub const UNLISTED_EXPIRED_AGE_S: u64 = 21 * DAY_S;
const GUARD_UNLISTED_LIFETIME_S: u64 = 20 * DAY_S;

pub fn unlisted_age_plan(seed: u64, warm_age_s: u64) -> Plan {
    Plan {
        fault: Fault::UnlistedGuard,
        ..guard_age_plan(seed, warm_age_s)
    }
}

fn mark_unlisted(files: &mut BTreeMap<Key, Vec<u8>>, since_s: u64) -> bool {
    let Some(text) = files
        .get(&Key::Guards)
        .and_then(|bytes| String::from_utf8(bytes.clone()).ok())
    else {
        return false;
    };
    let [a, b, c, d] = address(UNLISTED_GUARD);
    let wanted = format!("{a}.{b}.{c}.{d}:");
    let since = since_s.to_string();
    let mut marked = false;
    let lines: Vec<String> = text
        .lines()
        .map(|line| {
            let mut fields: Vec<&str> = line.split(' ').collect();
            let listed = fields.first() == Some(&"g")
                && fields.get(6).is_some_and(|addr| addr.starts_with(&wanted));
            if !listed {
                return line.to_owned();
            }
            marked = true;
            fields[5] = &since;
            fields.join(" ")
        })
        .collect();
    files.insert(Key::Guards, format!("{}\n", lines.join("\n")).into_bytes());
    marked
}

fn retry_plan(seed: u64, create: bool, refusing: usize) -> Plan {
    let drawn = drawn_plan(seed);
    Plan {
        fault: Fault::GuardRetries { create, refusing },
        warm: Warm::Cold,
        refresh: false,
        onion: None,
        later: (0..GUARD_RETRY_LATER)
            .map(|isolation| OpenPlan {
                isolation: 10 + isolation,
                payload_len: 64,
            })
            .collect(),
        ..drawn
    }
}

const GUARD_RETRY_LATER: u64 = 3;

pub fn corrupt_consensus_plan(seed: u64) -> Plan {
    Plan {
        fault: Fault::CorruptConsensus,
        warm: Warm::Everything,
        ..drawn_plan(seed)
    }
}

pub fn corrupt_md_plan(seed: u64) -> Plan {
    Plan {
        fault: Fault::CorruptMicrodesc,
        warm: Warm::Everything,
        ..drawn_plan(seed)
    }
}

pub fn corrupt_first_md(file: &[u8]) -> Option<Vec<u8>> {
    let marker = b"ntor-onion-key ";
    let at = file
        .windows(marker.len())
        .position(|window| window == marker)?
        + marker.len();
    let mut corrupt = file.to_vec();
    corrupt[at] = if corrupt[at] == b'A' { b'B' } else { b'A' };
    Some(corrupt)
}

pub fn guards_flap_plan(seed: u64) -> Plan {
    Plan {
        fault: Fault::GuardsFlap,
        warm: Warm::WithoutMicrodescs,
        opens: Vec::new(),
        onion: None,
        ..plan(seed)
    }
}

pub fn ready_timeout_ms(plan: &Plan) -> u64 {
    match plan.fault {
        Fault::Outage(_) => u64::MAX,
        _ => READY_TIMEOUT_MS,
    }
}

pub fn silent_exit_plan(seed: u64) -> Plan {
    let mut rng = seeded(seed, b"client-silent-exit");
    Plan {
        fault: Fault::SilentExit {
            relay: EXITS_FROM + pick(&mut rng, (RELAYS - EXITS_FROM) as u64),
        },
        warm: Warm::Cold,
        refresh: false,
        onion: None,
        ..plan(seed)
    }
}

pub const LEGACY_OPENS: u64 = 12;

pub fn legacy_relay_plan(seed: u64) -> Plan {
    let mut rng = seeded(seed, b"client-legacy-relay");
    Plan {
        fault: Fault::LegacyRelay {
            relay: EXITS_FROM + pick(&mut rng, (RELAYS - EXITS_FROM) as u64),
        },
        congestion_control: true,
        opens: (0..LEGACY_OPENS)
            .map(|isolation| OpenPlan {
                isolation,
                payload_len: BURST_PAYLOAD_LEN,
            })
            .collect(),
        warm: Warm::Cold,
        refresh: false,
        onion: None,
        ..plan(seed)
    }
}

pub const BURST_OPENS: u64 = 60;
pub const BURST_KEYS: u64 = 3;
pub const BURST_PAYLOAD_LEN: usize = 600;
pub const FULL_CIRCUIT_OPENS: usize = 256;

fn burst_opens() -> Vec<OpenPlan> {
    (0..BURST_OPENS)
        .map(|request| OpenPlan {
            isolation: request % BURST_KEYS,
            payload_len: BURST_PAYLOAD_LEN,
        })
        .collect()
}

pub fn burst_plan(seed: u64) -> Plan {
    Plan {
        opens: burst_opens(),
        onion: None,
        ..plan(seed)
    }
}

pub const UPLOAD_OPENS: usize = 8;
pub const UPLOAD_PAYLOAD_LEN: usize = 60_000;

pub fn upload_plan(seed: u64) -> Plan {
    let mut rng = seeded(seed, b"client-upload");
    let open = OpenPlan {
        isolation: 0,
        payload_len: UPLOAD_PAYLOAD_LEN,
    };
    Plan {
        fault: Fault::None,
        congestion_control: true,
        opens: vec![open; UPLOAD_OPENS],
        later: Vec::new(),
        joining: Vec::new(),
        warm: Warm::Cold,
        refresh: false,
        onion: None,
        latency_ms: between(&mut rng, LATENCY_MS_MIN, LATENCY_MS_MAX),
        ..plan(seed)
    }
}

pub const BACKLOG_PAYLOAD_LEN: usize = 20_000;

pub fn backlog_plan(seed: u64) -> Plan {
    let open = OpenPlan {
        isolation: 0,
        payload_len: BACKLOG_PAYLOAD_LEN,
    };
    Plan {
        fault: Fault::None,
        congestion_control: true,
        opens: vec![open; usize::try_from(BURST_OPENS).expect("few opens")],
        joining: vec![OpenPlan {
            isolation: 0,
            payload_len: BURST_PAYLOAD_LEN,
        }],
        refresh: false,
        onion: None,
        ..plan(seed)
    }
}

pub const LEARN_OPENS: u64 = 110;
pub const NEW_KEYS: u64 = 5;
pub const NEW_KEY_FIRST: u64 = 1_000;
pub const EXTENDS_REFUSED_MS: u64 = 3_000;

fn new_keys() -> Vec<OpenPlan> {
    (0..NEW_KEYS)
        .map(|key| OpenPlan {
            isolation: NEW_KEY_FIRST + key,
            payload_len: BURST_PAYLOAD_LEN,
        })
        .collect()
}

fn opens_on_keys(keys: u64) -> Vec<OpenPlan> {
    (0..keys)
        .map(|key| OpenPlan {
            isolation: key,
            payload_len: BURST_PAYLOAD_LEN,
        })
        .collect()
}

pub fn learned_plan(seed: u64) -> Plan {
    Plan {
        fault: Fault::None,
        opens: opens_on_keys(LEARN_OPENS),
        later: new_keys(),
        warm: Warm::Cold,
        refresh: false,
        onion: None,
        ..plan(seed)
    }
}

pub const MANY_KEYS_WAVES: [u64; 2] = [100, 60];
pub const SPENT_IDLE_MS: u64 = 660_000;

pub fn many_keys_plan(seed: u64) -> Plan {
    let [first, second] = MANY_KEYS_WAVES;
    Plan {
        fault: Fault::None,
        opens: opens_on_keys(first),
        later: opens_on_keys(first + second).split_off(usize::try_from(first).expect("few opens")),
        first_wave: FirstWave::ClosesBeforeLater,
        idle_ms: SPENT_IDLE_MS,
        warm: Warm::Cold,
        refresh: false,
        onion: None,
        ..plan(seed)
    }
}

pub fn extends_refused_plan(seed: u64) -> Plan {
    Plan {
        fault: Fault::ExtendsRefused,
        opens: opens_on_keys(1),
        later: new_keys(),
        warm: Warm::Cold,
        refresh: false,
        onion: None,
        ..plan(seed)
    }
}

pub fn throttled_plan(seed: u64) -> Plan {
    Plan {
        fault: Fault::ThrottlingExits,
        congestion_control: true,
        opens: vec![OpenPlan {
            isolation: 0,
            payload_len: THROTTLED_PAYLOAD_LEN,
        }],
        later: Vec::new(),
        refresh: false,
        onion: None,
        ..plan(seed)
    }
}

pub fn lost_tunnels_plan(seed: u64) -> Plan {
    Plan {
        fault: Fault::LostTunnels,
        opens: opens_on_keys(1),
        later: new_keys().into_iter().take(1).collect(),
        refresh: false,
        onion: None,
        ..plan(seed)
    }
}

pub fn stored_history(times: &[u32]) -> Vec<u8> {
    let history = cbt::Cbt::from_times(times).expect("a short history");
    state::encode_cbt(&history).into_bytes()
}

pub fn stored_history_plan(seed: u64, stored: Vec<u8>, keys: u64, fault: Fault) -> Plan {
    Plan {
        fault,
        opens: opens_on_keys(keys),
        later: new_keys().into_iter().take(1).collect(),
        warm: Warm::Cold,
        refresh: false,
        onion: None,
        stored_cbt: Some(stored),
        ..plan(seed)
    }
}

pub fn full_circuit_plan(seed: u64) -> Plan {
    Plan {
        fault: Fault::None,
        opens: (0..FULL_CIRCUIT_OPENS)
            .map(|_| OpenPlan {
                isolation: 0,
                payload_len: BURST_PAYLOAD_LEN,
            })
            .collect(),
        onion: None,
        ..plan(seed)
    }
}

pub fn silent_exit_burst_plan(seed: u64) -> Plan {
    Plan {
        opens: burst_opens(),
        ..silent_exit_plan(seed)
    }
}

pub fn silent_relay_burst_plan(seed: u64) -> Plan {
    let mut rng = seeded(seed, b"client-silent-relay-burst");
    let middle = FALLBACKS_FROM + FALLBACKS;
    Plan {
        fault: Fault::SilentRelay {
            relay: middle + pick(&mut rng, (RELAYS - middle) as u64),
        },
        warm: Warm::Cold,
        refresh: false,
        opens: burst_opens(),
        onion: None,
        ..plan(seed)
    }
}

pub const HANG_UP_PAYLOAD_LEN: usize = 16_000;

pub fn guard_hangs_up_plan(seed: u64) -> Plan {
    Plan {
        fault: Fault::GuardHangsUp,
        warm: Warm::Cold,
        refresh: false,
        opens: (0..BURST_OPENS)
            .map(|request| OpenPlan {
                isolation: request % BURST_KEYS,
                payload_len: HANG_UP_PAYLOAD_LEN,
            })
            .collect(),
        onion: None,
        ..plan(seed)
    }
}

pub const OFFLINE_MS: u64 = 60_000;
pub const PREEMPTIVE_WATCH_MS: u64 = 90_000;

pub fn preemptive_plan(seed: u64, fault: Fault) -> Plan {
    Plan {
        fault,
        opens: Vec::new(),
        later: Vec::new(),
        joining: Vec::new(),
        onion: None,
        refresh: false,
        warm: Warm::Cold,
        ..plan(seed)
    }
}

pub fn large_onion_plan(seed: u64) -> Plan {
    Plan {
        fault: Fault::None,
        congestion_control: true,
        onion: Some(OnionBehavior::Large),
        warm: Warm::Cold,
        refresh: false,
        ..plan(seed)
    }
}

pub fn dead_fallbacks_plan(seed: u64) -> Plan {
    Plan {
        fault: Fault::SilentFallbacks,
        warm: Warm::Cold,
        ..plan(seed)
    }
}

pub fn slow_clock_plan(seed: u64) -> Plan {
    Plan {
        fault: Fault::SlowClock,
        warm: Warm::Cold,
        ..plan(seed)
    }
}

pub fn lying_clock_plan(seed: u64) -> Plan {
    let mut rng = seeded(seed, b"client-lying-clock");
    Plan {
        fault: Fault::LyingClock {
            relay: FALLBACKS_FROM + pick(&mut rng, FALLBACKS as u64),
        },
        warm: Warm::Cold,
        ..plan(seed)
    }
}

pub fn large_plan(seed: u64) -> Plan {
    Plan {
        fault: Fault::None,
        directory: DirectorySize::Large,
        ..plan(seed)
    }
}

fn limits(plan: &Plan) -> SimLimits {
    let (md_batch_max, md_lanes_max) = match plan.directory {
        DirectorySize::Large => (LARGE_MD_BATCH_MAX, 1),
        DirectorySize::Small => (SIM_MD_BATCH_MAX, 4),
    };
    SimLimits {
        md_batch_max,
        md_lanes_max,
        outbox_len_max: SIM_OUTBOX_LEN_MAX,
    }
}

fn listed_only(index: usize, rng: &mut Drbg) -> RelayDesc {
    let mut rsa_id = [0u8; 20];
    rng.fill(&mut rsa_id);
    let mut ntor = [0u8; 32];
    rng.fill(&mut ntor);
    let mut ed_id = [0u8; 32];
    rng.fill(&mut ed_id);
    let [_, _, hi, lo] = u32::try_from(index).expect("few").to_be_bytes();
    RelayDesc {
        nickname: format!("listed{index}"),
        rsa_id,
        address: [100, 64, hi, lo],
        guard: false,
        exit: false,
        congestion_control: false,
        relay_crypt: RelayCrypt::Tor1,
        bandwidth: 0,
        microdesc: format!(
            "onion-key\nntor-onion-key {}\np reject 1-65535\nid ed25519 {}\n",
            dirauth::b64(&ntor),
            dirauth::b64(&ed_id)
        ),
        listing: Listing::ListedOnly,
        legacy: false,
    }
}

fn listed(plan: &Plan, descs: &[RelayDesc]) -> Vec<RelayDesc> {
    let mut all = descs.to_vec();
    if plan.directory == DirectorySize::Large {
        let mut rng = seeded(0, b"client-listed-only");
        all.extend((0..LISTED_ONLY_RELAYS).map(|index| listed_only(index, &mut rng)));
    }
    all
}

pub struct SimTransport {
    digests: BTreeMap<SocketAddr, [u8; 32]>,
    broken: Option<SocketAddr>,
}

impl Transport for SimTransport {
    type Tls = SimTls;

    fn start(
        &mut self,
        address: SocketAddr,
        rng: &mut Drbg,
        _wall_s: u64,
    ) -> Result<SimTls, TlsFailure> {
        let digest = self
            .digests
            .get(&address)
            .copied()
            .unwrap_or_else(|| rng.array());
        if self.broken == Some(address) {
            return Ok(SimTls::breaking_after(digest, BROKEN_TLS_WRITES));
        }
        Ok(SimTls::new(digest))
    }
}

pub fn address(index: usize) -> [u8; 4] {
    [20 + u8::try_from(index).expect("few relays"), 7, 0, 1]
}

pub fn socket(index: usize) -> SocketAddr {
    let [a, b, c, d] = address(index);
    SocketAddr::new(IpAddr::V4(Ipv4Addr::new(a, b, c, d)), OR_PORT)
}

fn behavior(plan: &Plan, index: usize) -> Behavior {
    match plan.fault {
        Fault::SlowCache { relay } if relay == index => Behavior::SlowCache,
        Fault::LyingCache { relay } if relay == index => Behavior::LyingCache,
        Fault::AllCachesLying
        | Fault::Outage(Outage {
            lying_after: true, ..
        }) => Behavior::LyingCache,
        Fault::TruncatingCache { relay } if relay == index => Behavior::TruncatingCache,
        Fault::ResetCache { relay } if relay == index => Behavior::ResetCache,
        Fault::SilentRelay { relay } if relay == index => Behavior::Silent,
        Fault::SilentExit { relay } if relay == index => Behavior::SilentExit,
        Fault::RefusingExits => Behavior::RefusingExit,
        Fault::ThrottlingExits => Behavior::ThrottlingExit,
        Fault::GuardRetries {
            create: true,
            refusing,
        } if index < refusing => Behavior::RefusingCreate,
        Fault::LyingClock { relay } if relay == index => Behavior::LyingClock,
        Fault::LegacyRelay { relay } if relay == index => Behavior::Legacy,
        _ => Behavior::Honest,
    }
}

pub fn relay_crypt(seed: u64, plan: &Plan) -> Vec<bool> {
    let mut rng = seeded(seed, b"client-relay-crypt");
    let mode = rng.draw(3);
    (0..RELAYS)
        .map(|_| {
            let speaks = match mode {
                0 => false,
                1 => true,
                _ => rng.draw(2) == 0,
            };
            plan.congestion_control && speaks
        })
        .collect()
}

pub struct World {
    pub net: Network,
    pub authorities: Vec<Authority>,
    pub descs: Vec<RelayDesc>,
    pub refreshed: Vec<RelayDesc>,
}

pub fn world(seed: u64, plan: &Plan) -> World {
    world_aged(seed, plan, 0)
}

fn world_aged(seed: u64, plan: &Plan, age_s: u64) -> World {
    let mut rng = seeded(seed, b"client-world");
    let cgo = relay_crypt(seed, plan);
    let relays: Vec<Relay> = keys::pool(1024)
        .into_iter()
        .take(RELAYS)
        .enumerate()
        .map(|(index, rsa)| {
            let behavior = behavior(plan, index);
            let expires_s = if behavior == Behavior::LyingClock {
                NOW_S + age_s - crate::relay::LYING_CERTS_EXPIRED_S
            } else {
                NOW_S + age_s + CERTS_LIFETIME_S
            };
            Relay {
                identity: Identity::new(&mut rng, rsa, expires_s),
                address: address(index),
                behavior,
                cgo: cgo[index],
            }
        })
        .collect();
    let mut big = keys::pool(2048).into_iter();
    let authorities: Vec<Authority> = (0..AUTHORITIES)
        .map(|index| Authority {
            nickname: format!("simauth{index}"),
            identity: big.next().expect("an identity key"),
            signing: big.next().expect("a signing key"),
            address: [10, 0, 0, u8::try_from(index + 1).expect("few")],
        })
        .collect();
    let descs: Vec<RelayDesc> = relays
        .iter()
        .enumerate()
        .map(|(index, relay)| {
            let exit = index >= EXITS_FROM;
            RelayDesc {
                nickname: format!("sim{index}"),
                rsa_id: relay.identity.rsa_id(),
                address: relay.address,
                guard: index < GUARDS
                    && !(plan.fault == Fault::UnlistedGuard
                        && age_s > 0
                        && index == UNLISTED_GUARD),
                exit,
                congestion_control: plan.congestion_control,
                relay_crypt: if relay.cgo {
                    RelayCrypt::Cgo
                } else {
                    RelayCrypt::Tor1
                },
                bandwidth: 1_000 + 37 * u32::try_from(index).expect("few"),
                microdesc: dirauth::microdesc(&relay.identity, exit),
                listing: Listing::Serving,
                legacy: relay.behavior == Behavior::Legacy,
            }
        })
        .collect();
    let mut net = Network::new(relays, seeded(seed, b"client-relays"), NOW_S + age_s);
    if plan.congestion_control {
        net.pad_window_ms = dirauth::PAD_WINDOW_CC_MS;
    }
    net.dir = DirService {
        docs: docs_at(plan, &authorities, &descs, VALID_AFTER_S + age_s, age_s),
        encodings: plan.encodings.clone(),
    };
    net.onion = plan
        .onion
        .map(|behavior| onion_service(seed, behavior, &net));
    let refreshed = rotate_ntor_keys(seed, plan, &mut net, &descs);
    World {
        net,
        authorities,
        descs,
        refreshed,
    }
}

fn rotate_ntor_keys(
    seed: u64,
    plan: &Plan,
    net: &mut Network,
    descs: &[RelayDesc],
) -> Vec<RelayDesc> {
    let mut refreshed = descs.to_vec();
    let keeps_keys = seeded(seed, b"refresh-keeps-keys").draw(REFRESH_KEEPS_KEYS_ONE_IN) == 0;
    if !plan.refresh || keeps_keys {
        return refreshed;
    }
    let mut rng = seeded(seed, b"client-rotate");
    for (relay, desc) in net.relays.iter_mut().zip(&mut refreshed) {
        if rng.draw(2) == 0 {
            relay.identity.rotate_ntor(&mut rng);
            desc.microdesc = dirauth::microdesc(&relay.identity, desc.exit);
        }
    }
    refreshed
}

fn newer_docs(
    plan: &Plan,
    authorities: &[Authority],
    listed: &[RelayDesc],
    served: &dirauth::Docs,
) -> dirauth::Docs {
    let mut newer = docs_at(plan, authorities, listed, REFRESH_VALID_AFTER_S, 0);
    for (digest, text) in &served.microdescs {
        newer
            .microdescs
            .entry(*digest)
            .or_insert_with(|| text.clone());
    }
    newer
}

pub fn refresh_docs(plan: &Plan, world: &World) -> dirauth::Docs {
    newer_docs(
        plan,
        &world.authorities,
        &world.refreshed,
        &world.net.dir.docs,
    )
}

fn docs_at(
    plan: &Plan,
    authorities: &[Authority],
    descs: &[RelayDesc],
    valid_after_s: u64,
    age_s: u64,
) -> dirauth::Docs {
    let consensus_plan = ConsensusPlan {
        valid_after_s,
        congestion_control: plan.congestion_control,
        future_protocols: plan.fault == Fault::ObsoleteSoftware,
        shared_random: Some(SHARED_RANDOM),
        desc_len_max: (plan.onion == Some(OnionBehavior::Large)).then_some(DESC_LEN_MAX_LARGE),
    };
    let signers: Vec<usize> = (0..authorities.len()).collect();
    let descs = &listed(plan, descs);
    let consensus = dirauth::consensus(consensus_plan, authorities, &signers, descs);
    let certs: String = authorities
        .iter()
        .map(|authority| authority.cert(NOW_S + age_s - 86_400))
        .collect();
    let mut docs = dirauth::docs(consensus, certs, descs);
    if let Fault::LyingMicrodescs { relay } = plan.fault
        && let Some(desc) = descs.iter().find(|desc| desc.address == address(relay))
    {
        let honest = &desc.microdesc;
        let altered = honest.replacen("1-65535", "1-65534", 1);
        assert_ne!(&altered, honest, "the microdescriptor names a port range");
        docs.microdescs
            .insert(sha2_hmac::sha256(honest.as_bytes()), altered);
    }
    docs
}

fn onion_service(seed: u64, behavior: OnionBehavior, net: &Network) -> Service {
    let mut rng = seeded(seed, b"client-onion");
    let relays: Vec<RelayKeys> = net
        .relays
        .iter()
        .map(|relay| RelayKeys {
            ed_id: relay.identity.ed_id(),
            rsa_id: relay.identity.rsa_id(),
            address: relay.address,
            port: OR_PORT,
            ntor: relay.identity.ntor_public,
        })
        .collect();
    let mut intro_relays: Vec<usize> = Vec::new();
    for _ in 0..RELAYS {
        let relay = GUARDS + pick(&mut rng, (RELAYS - GUARDS) as u64);
        if intro_relays.len() < INTRO_POINTS && !intro_relays.contains(&relay) {
            intro_relays.push(relay);
        }
    }
    let hsdirs: Vec<(usize, [u8; 32])> = relays
        .iter()
        .enumerate()
        .map(|(index, relay)| (index, relay.ed_id))
        .collect();
    let plan = ServicePlan {
        relays: &relays,
        intro_relays: &intro_relays,
        hsdirs: &hsdirs,
        consensus: OnionConsensus {
            valid_after_s: VALID_AFTER_S,
            srv_current: SHARED_RANDOM.current,
            srv_previous: SHARED_RANDOM.previous,
        },
        now_s: NOW_S,
        behavior,
    };
    Service::new(&plan, &mut rng)
}

pub fn config(world: &World) -> Config {
    Config {
        authorities: world.authorities.iter().map(Authority::v3ident).collect(),
        fallbacks: (FALLBACKS_FROM..FALLBACKS_FROM + FALLBACKS)
            .map(|index| {
                let identity = &world.net.relays[index].identity;
                Fallback {
                    rsa_id: identity.rsa_id(),
                    ed_id: identity.ed_id(),
                    address: socket(index),
                }
            })
            .collect(),
        boot_restarts_max: BOOT_RESTARTS_MAX,
        first_paths_pct: 0,
    }
}

pub fn transport(world: &World, plan: &Plan) -> SimTransport {
    let digests = world
        .net
        .relays
        .iter()
        .enumerate()
        .map(|(index, relay)| {
            let digest = match plan.fault {
                Fault::MitmTls { relay } if relay == index => [0xee; 32],
                _ => relay.identity.tls_digest,
            };
            (socket(index), digest)
        })
        .collect();
    let broken = match plan.fault {
        Fault::BrokenTls { relay } => Some(socket(relay)),
        _ => None,
    };
    SimTransport { digests, broken }
}

pub struct Fs {
    pub files: BTreeMap<Key, Vec<u8>>,
    fault: Fault,
    tear: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MdFileCheck {
    pub unstored: usize,
    pub live_bytes: u64,
    pub waste_bytes: u64,
    pub loaded: bool,
}

impl Fs {
    fn load(&self, key: Key) -> Result<&[u8], StorageError> {
        match (self.fault, key) {
            (Fault::PermissionDenied, Key::Guards) => Err(StorageError::Permission),
            (Fault::CacheReadFailed, Key::Consensus) => Err(StorageError::AccessFailed),
            (Fault::CorruptState, Key::Guards) => Ok(b"not a guard state file\n"),
            (Fault::CorruptConsensus, Key::Consensus) => self
                .files
                .get(&key)
                .map(|file| file.get(..file.len() / 2).unwrap_or_default())
                .ok_or(StorageError::Missing),
            _ => self
                .files
                .get(&key)
                .map(Vec::as_slice)
                .ok_or(StorageError::Missing),
        }
    }

    fn append(&mut self, key: Key, offset_bytes: u64, bytes: &[u8]) -> Result<bool, StorageError> {
        if self.fault == Fault::FullDisk {
            return Err(StorageError::Full);
        }
        let file = self.files.entry(key).or_default();
        let offset = usize::try_from(offset_bytes).map_err(|_| StorageError::AccessFailed)?;
        if file.len() < offset {
            return Err(StorageError::AccessFailed);
        }
        file.truncate(offset);
        if std::mem::take(&mut self.tear) {
            file.extend_from_slice(bytes.get(..=bytes.len().div_ceil(2)).unwrap_or(bytes));
            return Ok(true);
        }
        file.extend_from_slice(bytes);
        Ok(false)
    }

    fn store(&mut self, key: Key, bytes: Vec<u8>) -> Result<(), StorageError> {
        if self.fault == Fault::FullDisk {
            return Err(StorageError::Full);
        }
        self.files.insert(key, bytes);
        Ok(())
    }
}

fn input_name(input: &Input<'_>) -> &'static str {
    match input {
        Input::Tick { .. } => "tick",
        Input::Connected { .. } | Input::ConnectFailed { .. } | Input::Closed { .. } => "connect",
        Input::Received { .. } => "received",
        Input::Loaded { .. } | Input::Stored { .. } => "storage",
        Input::Bootstrap => "bootstrap",
        Input::Open { .. } => "open",
        Input::Write { .. } | Input::Shutdown { .. } | Input::Release { .. } => "write",
        Input::Pace { .. } | Input::Read { .. } => "read",
    }
}

pub enum Pending {
    Connected(ConnId, bool),
    Loaded(Key),
    Stored(Key, Result<(), StorageError>),
}

pub struct Driver {
    pub client: Client<SimTransport>,
    pub net: Network,
    links: BTreeMap<ConnId, Link>,
    pending: Vec<Pending>,
    late_stores: Option<LateStores>,
    pub fs: Fs,
    rng: Drbg,
    transcript: Sha256,
    mono_ms: u64,
    wall_offset_s: i64,
    relay_offset_s: i64,
    wake_ms: Option<u64>,
    refused: BTreeSet<usize>,
    pub observed: Observed,
    requests: BTreeMap<StreamId, u64>,
    trace: bool,
    authorities: Vec<Authority>,
    refreshed: Vec<RelayDesc>,
    stall_ms: BTreeMap<(usize, u32), u64>,
    events_seen: usize,
    creates_seen: usize,
    last_refusal_ms: BTreeMap<usize, u64>,
    retry_seen_ms: BTreeMap<usize, u64>,
    unsent: BTreeMap<StreamId, Vec<u8>>,
    exiting: bool,
    hung_up: bool,
    refuse_until_ms: Option<u64>,
    latency_ms: u64,
    delayed: BTreeMap<ConnId, VecDeque<(u64, Vec<u8>)>>,
    readers: BTreeMap<u64, Reader>,
    reading: BTreeMap<StreamId, Reading>,
    beside: Option<OpenPlan>,
}

pub fn beside_of(plan: &Plan) -> Option<OpenPlan> {
    let (request, _) = plan
        .readers
        .iter()
        .find(|(_, reader)| matches!(reader, Reader::Slow { .. }))?;
    let slow = plan.opens.get(usize::try_from(*request).ok()?)?;
    Some(OpenPlan {
        isolation: slow.isolation,
        payload_len: BESIDE_PAYLOAD_LEN,
    })
}

struct Reading {
    request: u64,
    reader: Reader,
    unread_bytes: u64,
    next_read_ms: u64,
    paced: bool,
}

fn now(mono_ms: u64, wall_offset_s: i64) -> Now {
    Now {
        wall_s: NOW_S.saturating_add_signed(wall_offset_s) + mono_ms / 1_000,
        mono_ms,
    }
}

fn refused(plan: &Plan) -> BTreeSet<usize> {
    match plan.fault {
        Fault::RefuseConnect { relay } => BTreeSet::from([relay]),
        Fault::GuardsDown => (0..2).collect(),
        Fault::GuardRetries {
            create: false,
            refusing,
        } => (0..refusing).collect(),
        _ => BTreeSet::new(),
    }
}

impl Driver {
    fn new(seed: u64, plan: &Plan, world: World, files: BTreeMap<Key, Vec<u8>>) -> Self {
        Self::aged(seed, plan, world, files, 0)
    }

    fn aged(
        seed: u64,
        plan: &Plan,
        world: World,
        files: BTreeMap<Key, Vec<u8>>,
        age_s: u64,
    ) -> Self {
        let skew_s = |s: u64| i64::try_from(s).expect("days fit in i64");
        let relay_offset_s = skew_s(age_s);
        let wall_offset_s = relay_offset_s
            + match plan.fault {
                Fault::ClockSkew => skew_s(SKEW_S),
                Fault::SlowClock => -skew_s(SKEW_S),
                Fault::ToleratedSkew => -skew_s(TOLERATED_SLOW_S),
                _ => 0,
            };
        let mut entropy = [0u8; anon_rpc_tor::rng::SEED_LEN];
        seeded(seed, b"client-entropy").fill(&mut entropy);
        let mut client = Client::new(
            config(&world),
            transport(&world, plan),
            &entropy,
            now(0, wall_offset_s),
        )
        .expect("the simulated configuration is valid");
        client.set_sim_limits(limits(plan));
        let World {
            mut net,
            authorities,
            refreshed,
            ..
        } = world;
        net.police_window = true;
        Self {
            client,
            net,
            links: BTreeMap::new(),
            pending: Vec::new(),
            fs: Fs {
                files,
                fault: plan.fault,
                tear: false,
            },
            late_stores: late_stores(seed),
            rng: seeded(seed, b"client-driver"),
            transcript: Sha256::new(),
            mono_ms: 0,
            wall_offset_s,
            relay_offset_s,
            wake_ms: None,
            refused: refused(plan),
            observed: Observed::default(),
            requests: BTreeMap::new(),
            trace: std::env::var_os("SIM_TRACE").is_some(),
            authorities,
            refreshed,
            stall_ms: BTreeMap::new(),
            events_seen: 0,
            creates_seen: 0,
            last_refusal_ms: BTreeMap::new(),
            retry_seen_ms: BTreeMap::new(),
            unsent: BTreeMap::new(),
            exiting: false,
            hung_up: false,
            refuse_until_ms: None,
            latency_ms: plan.latency_ms,
            delayed: BTreeMap::new(),
            readers: plan.readers.clone(),
            reading: BTreeMap::new(),
            beside: beside_of(plan),
        }
    }

    fn record(&mut self, label: &str, line: &str) {
        self.transcript.update(label.as_bytes());
        self.transcript.update(line.as_bytes());
        if self.trace {
            println!("{:>8}ms {label} {line}", self.mono_ms);
        }
    }

    fn feed(&mut self, input: Input<'_>) {
        let line = format!("{input:?}");
        self.record("in", &line);
        let kind = input_name(&input);
        let started = std::time::Instant::now();
        self.client.handle(input);
        *self.observed.cpu_ns.entry(kind).or_default() += started.elapsed().as_nanos();
        self.drain();
        if self.observed.guard_link_open.is_none() && self.client.has_open_guard_channel() {
            let open = self
                .links
                .values()
                .any(|link| link.open && link.relay < GUARDS);
            self.observed.guard_link_open = Some(open);
        }
    }

    fn drain(&mut self) {
        // Bound: the client holds at most `OUTPUTS_MAX` outputs.
        while let Some(output) = self.client.poll_output() {
            let line = format!("{output:?}");
            self.record("out", &line);
            self.on_output(output);
        }
    }

    fn relay_at(&self, address: SocketAddr) -> Option<usize> {
        (0..self.net.relays.len()).find(|&index| socket(index) == address)
    }

    fn on_output(&mut self, output: Output) {
        match output {
            Output::Connect { conn, address } => self.on_connect(conn, address),
            Output::Send { conn, bytes } => {
                if self.observed.bootstrapped > 0 {
                    self.observed.sent_after_ready_len += bytes.len() as u64;
                }
                if let Some(link) = self.links.get_mut(&conn) {
                    link.from_client.extend_from_slice(&bytes);
                    link.note_send();
                }
            }
            Output::Close { conn } => {
                self.links.remove(&conn);
            }
            Output::WakeAt { now_ms } => self.wake_ms = Some(now_ms),
            Output::Load { key } => {
                self.note_md_reread(key);
                self.pending.push(Pending::Loaded(key));
            }
            Output::Store { key, bytes } => self.on_store(key, bytes),
            Output::Append {
                key,
                offset_bytes,
                bytes,
            } => self.on_append(key, offset_bytes, &bytes),
            Output::Progress { text } => self.observed.progress.push(text),
            Output::Span(span) => self.observed.spans.push(span),
            Output::Bootstrapped => {
                self.observed.bootstrapped += 1;
                self.observed.ready_at_ms.get_or_insert(self.mono_ms);
            }
            Output::Opened { request, stream } => self.on_opened(request, stream),
            Output::Connected { stream } => {
                self.observed.connected.insert(stream.0);
            }
            Output::Data { stream, bytes } => {
                if let Some(&request) = self.requests.get(&stream) {
                    if request == JOIN_REQUEST {
                        self.observed.join_answered_ms.get_or_insert(self.mono_ms);
                    }
                    let echoed = self.observed.echoed.entry(request).or_default();
                    echoed.extend_from_slice(&bytes);
                    let echoed_len = echoed.len();
                    if self.observed.sent.get(&request).map(Vec::len) == Some(echoed_len) {
                        self.observed.answered_ms.insert(request, self.mono_ms);
                    }
                }
                self.arrive(stream, bytes.len() as u64);
            }
            Output::Ended { stream, kind } => {
                self.observed.ended.insert(stream.0, kind);
            }
            Output::Failed {
                request,
                kind,
                detail,
            } => {
                if let Some(RequestId(request)) = request
                    && (LOCAL_REQUEST..LOCAL_REQUEST + LOCAL_OPENS_MAX).contains(&request)
                {
                    self.observed
                        .local_failed
                        .insert(request, (kind, self.mono_ms));
                } else if let Some(RequestId(request)) = request {
                    self.observed.failed.insert(request, kind);
                    self.observed.failed_ms.insert(request, self.mono_ms);
                } else {
                    self.observed.boot_failure = Some(kind);
                    self.observed.boot_failure_detail = Some(detail);
                }
            }
        }
    }

    fn on_connect(&mut self, conn: ConnId, address: SocketAddr) {
        let relay = self.relay_at(address);
        if let Some(relay) = relay {
            self.observed.connects.push(relay);
        }
        if relay.is_some_and(|relay| silent(self.fs.fault, relay)) {
            return;
        }
        let flapping = self.fs.fault == Fault::GuardsFlap && self.mono_ms < GUARDS_BACK_MS;
        let down = self.network_down();
        self.observed.down_connects += u32::from(down);
        let ok = !down
            && relay.is_some_and(|relay| {
                !self.refused.contains(&relay) && (!flapping || relay >= GUARDS)
            });
        if let (true, Some(relay)) = (ok, relay) {
            self.links.insert(conn, Link::new(relay));
        }
        if let (false, Some(relay)) = (ok, relay) {
            self.observed
                .refused_connects_ms
                .push((relay, self.mono_ms));
            self.note_refusal(relay, self.mono_ms);
        }
        self.pending.push(Pending::Connected(conn, ok));
    }

    fn on_store(&mut self, key: Key, bytes: Vec<u8>) {
        let small = matches!(key, Key::Guards | Key::Cbt);
        if small && self.fs.files.get(&key) == Some(&bytes) {
            self.observed.redundant_stores += 1;
        }
        if key == Key::Guards && !self.exiting {
            self.observed.guard_stores_ms.push(self.mono_ms);
        }
        self.note_md_reread(key);
        let result = self.fs.store(key, bytes);
        self.reply_stored(key, result);
    }

    fn note_md_reread(&mut self, key: Key) {
        let held = self.fs.files.get(&key).is_some_and(|file| !file.is_empty());
        if key != Key::Microdescs || !held || self.observed.bootstrapped == 0 {
            return;
        }
        if self.observed.md_write_failures == 0 {
            let check = md_file_check(&self.fs.files, &self.net.dir.docs, false);
            self.observed.md_rereads.push(check);
        }
    }

    fn reply_stored(&mut self, key: Key, result: Result<(), StorageError>) {
        if key == Key::Microdescs && result.is_err() {
            self.observed.md_write_failures += 1;
        }
        match &mut self.late_stores {
            Some(late) => late.held.push((key, result)),
            None => self.pending.push(Pending::Stored(key, result)),
        }
    }

    fn release_late_stores(&mut self) -> bool {
        let Some(LateStores { rng, held }) = &mut self.late_stores else {
            return false;
        };
        // Bound: each pass releases one of the held replies.
        while !held.is_empty() && rng.draw(2) == 0 {
            let at = usize::try_from(rng.draw(held.len() as u64)).unwrap_or(0);
            let (key, result) = held.remove(at);
            self.pending.push(Pending::Stored(key, result));
        }
        !held.is_empty()
    }

    fn on_append(&mut self, key: Key, offset_bytes: u64, bytes: &[u8]) {
        let result = match self.fs.append(key, offset_bytes, bytes) {
            Ok(true) => {
                self.observed.torn_appends += 1;
                Err(StorageError::AccessFailed)
            }
            Ok(false) => Ok(()),
            Err(error) => Err(error),
        };
        self.reply_stored(key, result);
    }

    fn on_opened(&mut self, request: RequestId, stream: StreamId) {
        self.observed.opened.insert(request.0, stream);
        self.requests.insert(stream, request.0);
        if let Some(&reader) = self.readers.get(&request.0) {
            let paced = !matches!(
                reader,
                Reader::Slow {
                    pace_after_bytes: Some(_),
                    ..
                }
            );
            self.reading.insert(
                stream,
                Reading {
                    request: request.0,
                    reader,
                    unread_bytes: 0,
                    next_read_ms: self.mono_ms,
                    paced,
                },
            );
            if paced {
                self.feed(Input::Pace { stream });
            }
        }
        let Some(payload) = self.observed.sent.get(&request.0).cloned() else {
            return;
        };
        self.unsent.insert(stream, payload);
        self.write_stream(stream);
    }

    fn arrive(&mut self, stream: StreamId, len: u64) {
        let Some(reading) = self.reading.get_mut(&stream) else {
            return;
        };
        reading.unread_bytes += len;
        let most = self.observed.unread_max.entry(reading.request).or_default();
        *most = (*most).max(reading.unread_bytes);
        if reading.reader == Reader::Prompt {
            reading.unread_bytes = 0;
            self.feed(Input::Read { stream, bytes: len });
            return;
        }
        let unread_bytes = reading.unread_bytes;
        let Reader::Slow {
            pace_after_bytes, ..
        } = reading.reader
        else {
            return;
        };
        if unread_bytes >= BESIDE_AFTER_BYTES {
            self.open_beside();
        }
        let Some(reading) = self.reading.get_mut(&stream) else {
            return;
        };
        if !reading.paced && pace_after_bytes.is_some_and(|after| reading.unread_bytes > after) {
            reading.paced = true;
            self.observed
                .paced_backlog
                .insert(reading.request, reading.unread_bytes);
            self.feed(Input::Pace { stream });
        }
    }

    fn open_beside(&mut self) {
        let Some(beside) = self.beside.take() else {
            return;
        };
        self.readers.insert(BESIDE_REQUEST, Reader::Prompt);
        self.observed.wait_opens += 1;
        self.open_wave(&[beside], BESIDE_REQUEST);
    }

    fn read_slowly(&mut self) -> bool {
        let now_ms = self.mono_ms;
        let due: Vec<(StreamId, u64)> = self
            .reading
            .iter_mut()
            .filter(|(_, reading)| reading.unread_bytes > 0 && reading.next_read_ms <= now_ms)
            .filter_map(|(stream, reading)| {
                let Reader::Slow {
                    bytes, every_ms, ..
                } = reading.reader
                else {
                    return None;
                };
                let take = bytes.min(reading.unread_bytes);
                reading.unread_bytes -= take;
                reading.next_read_ms = now_ms + every_ms;
                Some((*stream, take))
            })
            .collect();
        for (stream, bytes) in &due {
            self.feed(Input::Read {
                stream: *stream,
                bytes: *bytes,
            });
        }
        !due.is_empty()
    }

    fn unread(&self) -> bool {
        self.reading
            .values()
            .any(|reading| reading.unread_bytes > 0)
    }

    fn write_stream(&mut self, stream: StreamId) -> bool {
        let mut wrote = false;
        for _ in 0..WRITES_PER_STEP_MAX {
            if !self.write_some(stream) {
                break;
            }
            wrote = true;
        }
        wrote
    }

    fn write_unsent(&mut self) -> bool {
        let streams: Vec<StreamId> = self.unsent.keys().copied().collect();
        let mut wrote = false;
        for stream in streams {
            wrote |= self.write_stream(stream);
        }
        wrote
    }

    fn write_some(&mut self, stream: StreamId) -> bool {
        let Some(room) = self.client.outbox_room(stream) else {
            self.unsent.remove(&stream);
            return false;
        };
        let Some(rest) = self.unsent.get_mut(&stream) else {
            return false;
        };
        let take = room.min(rest.len());
        if take == 0 {
            return false;
        }
        let chunk: Vec<u8> = rest.drain(..take).collect();
        if rest.is_empty() {
            self.unsent.remove(&stream);
        }
        self.feed(Input::Write {
            stream,
            bytes: &chunk,
        });
        if let Some(request) = self.requests.get(&stream) {
            for link in self.links.values_mut() {
                link.note_first_write(*request);
            }
        }
        true
    }

    fn deliver_pending(&mut self) -> bool {
        let wrote = self.write_unsent();
        let late = self.release_late_stores();
        let pending = std::mem::take(&mut self.pending);
        let any = wrote || late || !pending.is_empty();
        for item in pending {
            match item {
                Pending::Connected(conn, true) => self.feed(Input::Connected { conn }),
                Pending::Connected(conn, false) => self.feed(Input::ConnectFailed { conn }),
                Pending::Loaded(key) => {
                    let result = self.fs.load(key).map(<[u8]>::to_vec);
                    let result = match (self.fs.fault, key, result) {
                        (Fault::CorruptMicrodesc, Key::Microdescs, Ok(file)) => {
                            Ok(corrupt_first_md(&file).unwrap_or(file))
                        }
                        (_, _, result) => result,
                    };
                    self.feed(Input::Loaded { key, result });
                }
                Pending::Stored(key, result) => self.feed(Input::Stored { key, result }),
            }
        }
        any
    }

    fn exchange(&mut self) -> bool {
        let conns: Vec<ConnId> = self.links.keys().copied().collect();
        let mut any = false;
        self.net.now_s = now(self.mono_ms, self.relay_offset_s).wall_s;
        self.net.now_ms = self.mono_ms;
        for conn in conns {
            let Some(link) = self.links.get_mut(&conn) else {
                continue;
            };
            self.net.serve(link);
            let Some(arrived) = self.arrived(conn) else {
                continue;
            };
            let available = arrived.len();
            if available == 0 {
                continue;
            }
            let take = 1 + pick(&mut self.rng, available as u64);
            let chunk: Vec<u8> = self
                .arrived(conn)
                .map_or_else(Vec::new, |arrived| arrived.drain(..take).collect());
            let delays = self.delays();
            if let Some(link) = self.links.get_mut(&conn) {
                link.fed += chunk.len() as u64;
                if !delays {
                    link.out_moved += chunk.len() as u64;
                }
            }
            any = true;
            self.feed(Input::Received {
                conn,
                bytes: &chunk,
            });
        }
        self.stamp_stalls();
        self.note_create_refusals();
        self.note_retry_delays();
        any
    }

    fn delays(&self) -> bool {
        self.latency_ms > 0 && self.observed.bootstrapped > 0
    }

    fn arrived(&mut self, conn: ConnId) -> Option<&mut Vec<u8>> {
        if !self.delays() {
            return self.links.get_mut(&conn).map(|link| &mut link.to_client);
        }
        let link = self.links.get_mut(&conn)?;
        let queue = self.delayed.entry(conn).or_default();
        if !link.to_client.is_empty() {
            let bytes = std::mem::take(&mut link.to_client);
            link.out_moved += bytes.len() as u64;
            queue.push_back((self.mono_ms + self.latency_ms, bytes));
        }
        let mut due = Vec::new();
        // Bound: each turn removes one queued chunk.
        while let Some((at_ms, _)) = queue.front() {
            if *at_ms > self.mono_ms {
                break;
            }
            if let Some((_, bytes)) = queue.pop_front() {
                due.extend_from_slice(&bytes);
            }
        }
        link.arrived.extend_from_slice(&due);
        Some(&mut link.arrived)
    }

    fn in_flight(&self) -> bool {
        self.delayed
            .iter()
            .any(|(conn, queue)| self.links.contains_key(conn) && !queue.is_empty())
            || self.links.values().any(|link| !link.arrived.is_empty())
    }

    fn note_refusal(&mut self, relay: usize, at_ms: u64) {
        let rsa_id = self.net.relays[relay].identity.rsa_id();
        let primary = self.client.sim_primary_guards().contains(&rsa_id);
        self.observed
            .first_refusal_primary
            .entry(relay)
            .or_insert(primary);
        self.last_refusal_ms.insert(relay, at_ms);
    }

    fn note_retry_delays(&mut self) {
        for (&relay, &at_ms) in &self.last_refusal_ms {
            let rsa_id = self.net.relays[relay].identity.rsa_id();
            let Some(retry_at_ms) = self.client.sim_guard_retry_at_ms(&rsa_id) else {
                continue;
            };
            if self.retry_seen_ms.insert(relay, retry_at_ms) != Some(retry_at_ms) {
                let delay_ms = retry_at_ms.saturating_sub(at_ms);
                self.observed.retry_delays_ms.push((relay, delay_ms));
            }
        }
    }

    fn note_create_refusals(&mut self) {
        let fresh: Vec<(usize, u64)> = self.net.refused_creates_ms[self.creates_seen..].to_vec();
        self.creates_seen = self.net.refused_creates_ms.len();
        for (relay, at_ms) in fresh {
            self.note_refusal(relay, at_ms);
        }
    }

    fn stamp_stalls(&mut self) {
        for event in &self.net.events[self.events_seen..] {
            if let Event::Stalled { circuit } = event {
                self.stall_ms.insert(*circuit, self.mono_ms);
            }
        }
        self.events_seen = self.net.events.len();
    }

    fn stall_deadline_ms(&self) -> Option<u64> {
        stalls_open(&self.net.events)
            .iter()
            .filter_map(|circuit| self.stall_ms.get(circuit))
            .max()
            .map(|stalled_ms| stalled_ms + STALL_WAIT_MS)
    }

    fn release_xoffs(&mut self) -> bool {
        let mut released = false;
        for link in self.links.values_mut() {
            released |= self.net.release_xoffs(link);
        }
        self.observed.released_xoffs += usize::from(released);
        released
    }

    fn tick(&mut self, busy: bool) -> bool {
        let next_ms = if busy {
            self.mono_ms + STEP_MS
        } else {
            match self.wake_ms {
                Some(wake_ms) if wake_ms > self.mono_ms => {
                    let idle = wake_ms - self.mono_ms > HELD_XOFF_IDLE_MS;
                    if idle && self.release_xoffs() {
                        return true;
                    }
                    wake_ms
                }
                _ => {
                    if let Some(wanted_ms) = self.client.wanted_wake_ms() {
                        let source = self.client.stale_wake_source();
                        self.observed
                            .stale_wakes
                            .push((self.mono_ms, wanted_ms, source));
                    }
                    return self.release_xoffs();
                }
            }
        };
        self.mono_ms = next_ms;
        self.feed(Input::Tick {
            now: now(self.mono_ms, self.wall_offset_s),
        });
        if let Some(stale_ms) = self.client.stale_wake_ms() {
            let source = self.client.stale_wake_source();
            self.observed
                .stale_wakes
                .push((self.mono_ms, stale_ms, source));
        }
        true
    }

    fn open_local(&mut self, opens: &[LocalOpen]) {
        for (request, open) in (LOCAL_REQUEST..).zip(opens) {
            let target = Target {
                host: open.host.clone(),
                port: open.port,
            };
            self.feed(Input::Open {
                request: RequestId(request),
                isolation: IsolationKey(0),
                target: &target,
            });
        }
    }

    fn open_addressed(&mut self, opens: &[AddressedOpen]) {
        for (request, open) in (ADDRESSED_REQUEST..).zip(opens) {
            let target = Target {
                host: open.host.clone(),
                port: open.port,
            };
            self.feed(Input::Open {
                request: RequestId(request),
                isolation: IsolationKey(0),
                target: &target,
            });
        }
    }

    fn open_onion(&mut self) {
        let Some(onion) = self.net.onion.as_ref() else {
            return;
        };
        let host = onion.name.clone();
        let len = 1 + pick(&mut self.rng, ONION_PAYLOAD_LEN_MAX);
        let payload: Vec<u8> = (0..len)
            .map(|_| u8::try_from(self.rng.draw(256)).expect("a byte"))
            .collect();
        self.observed.sent.insert(ONION_REQUEST, payload);
        let target = Target {
            host,
            port: ECHO_PORT,
        };
        self.feed(Input::Open {
            request: RequestId(ONION_REQUEST),
            isolation: IsolationKey(0),
            target: &target,
        });
    }

    fn done(&self, opens: usize) -> bool {
        let answered = |request: &u64| {
            self.observed.sent.get(request).map(Vec::len)
                == self.observed.echoed.get(request).map(Vec::len)
        };
        let ended = self
            .observed
            .opened
            .iter()
            .filter(|(request, _)| !answered(request))
            .filter(|(_, stream)| matches!(self.observed.ended.get(&stream.0), Some(Some(_))))
            .count();
        let opens = opens + self.observed.wait_opens;
        let failed = self
            .observed
            .failed
            .keys()
            .filter(|request| !(ADDRESSED_REQUEST..).contains(*request))
            .count();
        let resolved = failed
            + ended
            + self
                .observed
                .sent
                .iter()
                .filter(|(request, sent)| {
                    self.observed.echoed.get(request).map(Vec::len) == Some(sent.len())
                })
                .count();
        self.observed.boot_failure.is_some()
            || self.observed.boot_waiting.is_some()
            || (self.observed.bootstrapped > 0 && resolved >= opens && self.md_settled())
    }

    fn mid_stream(&self) -> bool {
        self.observed.sent.iter().any(|(request, sent)| {
            self.observed
                .echoed
                .get(request)
                .is_some_and(|echoed| !echoed.is_empty() && echoed.len() < sent.len())
        })
    }

    fn join_backlog(&mut self, plan: &Plan) {
        if plan.joining.is_empty() || self.observed.joined_ms.is_some() || !self.mid_stream() {
            return;
        }
        self.observed.joined_ms = Some(self.mono_ms);
        self.observed.wait_opens += plan.joining.len();
        self.open_wave(&plan.joining, JOIN_REQUEST);
    }

    fn hang_up_guards(&mut self) {
        self.hung_up = true;
        self.observed.hung_up_ms = Some(self.mono_ms);
        let guards: Vec<ConnId> = self
            .links
            .iter()
            .filter(|(_, link)| link.relay < GUARDS)
            .map(|(conn, _)| *conn)
            .collect();
        for conn in guards {
            self.links.remove(&conn);
            self.feed(Input::Closed { conn });
        }
    }

    fn watch_preemptive(&mut self, plan: &Plan) {
        let Some(ready_ms) = self.observed.ready_at_ms else {
            return;
        };
        let until_ms = ready_ms + PREEMPTIVE_WATCH_MS;
        for _ in 0..STEPS_MAX {
            if self.mono_ms >= until_ms || self.observed.spare_relaunched_ms.is_some() {
                break;
            }
            self.begin_outage();
            if plan.fault == Fault::GuardLostAtReady && !self.hung_up {
                self.hang_up_guards();
            }
            let delivered = self.deliver_pending();
            let exchanged = self.exchange();
            self.observed.down_ticks += u32::from(self.network_down());
            self.note_relaunch(ready_ms);
            let busy = delivered
                || exchanged
                || self.in_flight()
                || self.links.values().any(|link| !link.from_client.is_empty());
            if !self.tick(busy) {
                break;
            }
        }
    }

    fn note_relaunch(&mut self, ready_ms: u64) {
        let after_ms = match self.fs.fault {
            Fault::OfflineAtReady => ready_ms + OFFLINE_MS,
            _ => match self.observed.hung_up_ms {
                Some(hung_up_ms) => hung_up_ms + 1,
                None => return,
            },
        };
        let relaunched = self
            .client
            .spare_exit_launches_ms()
            .into_iter()
            .filter(|launched_ms| *launched_ms >= after_ms)
            .min();
        if self.observed.spare_relaunched_ms.is_none() {
            self.observed.spare_relaunched_ms = relaunched;
        }
    }

    fn md_settled(&self) -> bool {
        self.observed.spans.iter().any(|span| {
            span.component == Component::Boot
                && matches!(span.event, "microdescs-complete" | "microdescs-deferred")
        })
    }

    fn measure_idle_links(&mut self) {
        if !self.md_settled() {
            return;
        }
        let idle = self
            .links
            .values()
            .filter(|link| self.net.holds_no_path(link))
            .count();
        self.observed.idle_links = Some(idle);
    }

    fn judge_silence(&mut self) {
        self.net.now_ms = self.mono_ms;
        for link in self.links.values() {
            self.net.judge_silence(link);
        }
    }

    fn refresh_in_flight(&self) -> bool {
        let last = |events: &[&str]| {
            self.observed
                .spans
                .iter()
                .rposition(|span| span.component == Component::Boot && events.contains(&span.event))
        };
        last(&["ready"]) > last(&["microdescs", "refresh-deferred"])
    }

    fn network_down(&self) -> bool {
        match self.fs.fault {
            Fault::OfflineAtReady => self.observed.ready_at_ms.is_some_and(|ready_ms| {
                self.mono_ms >= ready_ms && self.mono_ms < ready_ms + OFFLINE_MS
            }),
            Fault::Outage(outage) => {
                self.mono_ms >= outage.from_ms && outage.back_ms.is_none_or(|at| self.mono_ms < at)
            }
            _ => false,
        }
    }

    fn begin_outage(&mut self) {
        if !self.network_down() {
            return;
        }
        let links: Vec<ConnId> = self.links.keys().copied().collect();
        for conn in links {
            self.links.remove(&conn);
            self.feed(Input::Closed { conn });
        }
    }

    fn note_wait(&mut self) {
        if let Some(at_ms) = self.client.boot_restart_at_ms() {
            let wait_ms = at_ms.saturating_sub(self.mono_ms);
            self.observed.longest_wait_ms = self.observed.longest_wait_ms.max(wait_ms);
        }
        let Some((kind, detail)) = self.client.boot_waiting() else {
            return;
        };
        let given = format!("{detail} ({})", kind.name());
        let shown = self
            .observed
            .progress
            .iter()
            .rev()
            .find_map(|text| wait_reason(text));
        if shown != Some(given.as_str()) && self.observed.stale_reasons.len() < STALE_REASONS_MAX {
            self.observed.stale_reasons.push(given);
        }
    }

    fn open_during_outage(&mut self, plan: &Plan) {
        let Fault::Outage(Outage {
            open_during_ms: Some(at_ms),
            ..
        }) = plan.fault
        else {
            return;
        };
        let waiting_ms = self.client.boot_restart_at_ms();
        let settled = waiting_ms.is_some() || !self.network_down();
        if self.observed.wait_opens > 0 || self.mono_ms < at_ms || !settled {
            return;
        }
        self.observed.wait_opens += 1;
        let open = OpenPlan {
            isolation: 0,
            payload_len: 1,
        };
        self.open_wave(&[open], WAIT_REQUEST);
        if waiting_ms.is_some() && self.client.boot_restart_at_ms() != waiting_ms {
            self.observed.cut_waits += 1;
        }
    }

    fn open_wave(&mut self, opens: &[OpenPlan], first: u64) {
        for (index, open) in opens.iter().enumerate() {
            let request = first + u64::try_from(index).expect("few opens");
            let payload: Vec<u8> = (0..open.payload_len)
                .map(|_| u8::try_from(self.rng.draw(256)).expect("a byte"))
                .collect();
            self.observed.sent.insert(request, payload);
            self.observed.asked_ms.insert(request, self.mono_ms);
            let target = Target {
                host: format!("iso{}-req{request}.sim", open.isolation),
                port: ECHO_PORT,
            };
            self.feed(Input::Open {
                request: RequestId(request),
                isolation: IsolationKey(open.isolation),
                target: &target,
            });
        }
    }

    fn drive(&mut self, plan: &Plan, opens: usize) {
        for _ in 0..STEPS_MAX {
            if self.done(opens) {
                break;
            }
            self.note_wait();
            if self.observed.bootstrapped == 0 && self.mono_ms >= ready_timeout_ms(plan) {
                self.observed.boot_waiting = self.client.boot_waiting().map(|(kind, _)| kind);
                break;
            }
            self.observed.boot_restarts = self.client.boot_restarts();
            if self.observed.blocked.is_some() && self.client.boot_restart_at_ms().is_some() {
                self.observed.rewaited = self.client.boot_waiting().map(|(kind, _)| kind);
                break;
            }
            self.begin_outage();
            self.open_during_outage(plan);
            self.join_backlog(plan);
            self.net.refuse_extends = self
                .refuse_until_ms
                .is_some_and(|until| self.mono_ms < until);
            let delivered = self.deliver_pending();
            let read = self.read_slowly();
            let exchanged = self.exchange();
            if plan.fault == Fault::GuardHangsUp && !self.hung_up && self.mid_stream() {
                self.hang_up_guards();
            }
            let busy = delivered
                || read
                || exchanged
                || self.unread()
                || self.in_flight()
                || self.links.values().any(|link| !link.from_client.is_empty());
            if !self.tick(busy) {
                break;
            }
        }
    }

    fn run(&mut self, plan: &Plan) {
        self.feed(Input::Bootstrap);
        self.open_wave(&plan.opens, 0);
        self.open_local(&plan.local);
        self.open_addressed(&plan.addressed);
        self.open_onion();
        let opens = plan.opens.len() + usize::from(plan.onion.is_some());
        self.drive(plan, opens);
        if matches!(plan.fault, Fault::GuardLostAtReady | Fault::OfflineAtReady) {
            self.watch_preemptive(plan);
        }
        if let Fault::Outage(outage) = plan.fault
            && self.observed.boot_failure.is_some()
        {
            self.start_after_block(plan, outage, opens);
        }
        if plan.first_wave == FirstWave::ClosesBeforeLater {
            self.release_all();
        }
        if !plan.later.is_empty() {
            let first = u64::try_from(plan.opens.len()).expect("few opens");
            if plan.fault == Fault::ExtendsRefused {
                self.refuse_until_ms = Some(self.mono_ms + EXTENDS_REFUSED_MS);
            }
            if plan.fault == Fault::LostTunnels {
                self.observed.lost_tunnels = self.client.sim_close_unused_exits();
            }
            if let Fault::GuardRetries { refusing, .. } = plan.fault {
                self.idle(retry_idle_ms(refusing));
            }
            self.open_wave(&plan.later, first);
            self.drive(plan, opens + plan.later.len());
        }
        if matches!(plan.fault, Fault::SilentRelay { .. }) {
            self.await_stalls();
        }
        self.release_all();
        self.idle(plan.idle_ms);
        self.observed.spent_circuits = self.client.idle_spent_circuits();
        if self.observed.bootstrapped > 0 {
            self.observed.reason_after_ready = self.client.boot_waiting().map(|(kind, _)| kind);
        }
        if self.refresh_in_flight() {
            self.pump(STEPS_MAX, |driver| !driver.refresh_in_flight());
            self.observed.refresh_unended = self.refresh_in_flight();
        }
        self.measure_idle_links();
        self.judge_silence();
        if plan.exit == Exit::Kill {
            self.observed.held_consensus_len = self.client.held_consensus_len();
            self.observed.held_microdesc_len = self.client.held_microdesc_len();
        } else {
            self.save_on_exit();
        }
    }

    fn start_after_block(&mut self, plan: &Plan, outage: Outage, opens: usize) {
        let kind = self.observed.boot_failure.take().expect("blocked");
        let detail = self.observed.boot_failure_detail.take().unwrap_or_default();
        let last_wait = self
            .observed
            .progress
            .iter()
            .rev()
            .find_map(|text| wait_reason(text).map(str::to_owned));
        self.observed.blocked = Some(Block {
            kind,
            reason: format!("{detail} ({})", kind.name()),
            at_ms: self.mono_ms,
            restarts: self.client.boot_restarts(),
            last_wait,
        });
        if let Some(back_ms) = outage.back_ms {
            self.idle(back_ms.saturating_sub(self.mono_ms));
        }
        self.feed(Input::Bootstrap);
        self.observed.restarts_after_block = Some(self.client.boot_restarts());
        self.drive(plan, opens);
    }

    fn idle(&mut self, idle_ms: u64) {
        let until_ms = self.mono_ms.saturating_add(idle_ms);
        for _ in 0..STEPS_MAX {
            if self.mono_ms >= until_ms {
                return;
            }
            let busy = self.deliver_pending() | self.exchange();
            let next_ms = match self.wake_ms {
                _ if busy => self.mono_ms + STEP_MS,
                Some(wake_ms) if wake_ms > self.mono_ms => wake_ms.min(until_ms),
                _ => until_ms,
            };
            self.mono_ms = next_ms;
            self.feed(Input::Tick {
                now: now(self.mono_ms, self.wall_offset_s),
            });
        }
    }

    fn save_on_exit(&mut self) {
        self.observed.held_consensus_len = self.client.held_consensus_len();
        self.observed.learned_close_ms = self.client.exit_close_ms();
        self.observed.held_microdesc_len = self.client.held_microdesc_len();
        if self.client.has_unsaved_state() {
            self.client.save_state();
            self.exiting = true;
            self.drain();
            self.exiting = false;
        }
    }

    fn await_stalls(&mut self) {
        let settled = |driver: &Self| {
            driver
                .stall_deadline_ms()
                .is_none_or(|deadline_ms| driver.mono_ms >= deadline_ms)
        };
        self.pump(STEPS_MAX, settled);
        if let Some(deadline_ms) = self.stall_deadline_ms()
            && deadline_ms > self.mono_ms
        {
            self.idle(deadline_ms - self.mono_ms);
            self.deliver_pending();
            self.exchange();
        }
        self.observed.stalled = self
            .net
            .events
            .iter()
            .filter(|event| matches!(event, Event::Stalled { .. }))
            .count();
        self.observed.stalls_open = stalls_open(&self.net.events);
    }

    fn refresh(&mut self, plan: &Plan) -> dirauth::Docs {
        let events_from = self.net.events.len();
        let spans_from = self.observed.spans.len();
        let dropped = if plan.rotate_guards {
            used_guards(&self.net.events)
        } else {
            Vec::new()
        };
        let stored = stored_md_digests(&self.fs.files, &self.net.dir.docs);
        let newer = self.refreshed_docs(plan, &dropped);
        self.observed.refresh_dropped = dropped;
        self.net.dir.docs = newer.clone();
        self.wall_offset_s =
            i64::try_from(REFRESH_WALL_S.saturating_sub(NOW_S + self.mono_ms / 1_000))
                .expect("the refresh offset fits in i64");
        self.relay_offset_s = self.wall_offset_s;
        let settled = |driver: &Self| {
            driver.observed.spans[spans_from..].iter().any(|span| {
                span.component == Component::Boot
                    && matches!(span.event, "microdescs" | "refresh-deferred")
            }) || driver.observed.boot_failure.is_some()
        };
        self.pump(STEPS_MAX, settled);
        let installed_at = self.net.events.len();
        let request = u64::try_from(plan.opens.len()).expect("few opens");
        let payload: Vec<u8> = (0..REFRESH_PAYLOAD_LEN)
            .map(|_| u8::try_from(self.rng.draw(256)).expect("a byte"))
            .collect();
        self.observed.sent.insert(request, payload);
        let isolation = if plan.rotate_guards {
            ROTATED_ISOLATION
        } else {
            0
        };
        let target = Target {
            host: format!("iso{isolation}-req{request}.sim"),
            port: ECHO_PORT,
        };
        self.feed(Input::Open {
            request: RequestId(request),
            isolation: IsolationKey(isolation),
            target: &target,
        });
        let answered = |driver: &Self| {
            driver.observed.failed.contains_key(&request)
                || driver.observed.echoed.get(&request).map(Vec::len) == Some(REFRESH_PAYLOAD_LEN)
        };
        self.pump(STEPS_MAX, answered);
        let md_settled = |driver: &Self| {
            driver.observed.spans[spans_from..].iter().any(|span| {
                span.component == Component::Boot
                    && matches!(
                        span.event,
                        "microdescs-complete" | "microdescs-deferred" | "refresh-deferred"
                    )
            }) || driver.observed.boot_failure.is_some()
        };
        self.pump(STEPS_MAX, md_settled);
        self.measure_idle_links();
        self.judge_silence();
        self.save_on_exit();
        self.observed.refresh_echoed =
            self.observed.echoed.get(&request) == self.observed.sent.get(&request);
        self.observed.refresh_dir_relays = self.net.events[events_from..]
            .iter()
            .filter_map(|event| match event {
                Event::DirRequest { relay, path } if path.contains("consensus") => Some(*relay),
                _ => None,
            })
            .collect();
        self.observed.refresh_spans = self.observed.spans[spans_from..].to_vec();
        self.observed.refresh_refetched = md_requests(&self.net.events[events_from..])
            .filter(|digest| stored.contains(digest))
            .count();
        self.observed.refresh_creates = self.net.events[installed_at..]
            .iter()
            .filter_map(|event| match event {
                Event::Create { relay } => Some(*relay),
                _ => None,
            })
            .collect();
        self.release_all();
        newer
    }

    fn refreshed_docs(&self, plan: &Plan, dropped: &[usize]) -> dirauth::Docs {
        let listed: Vec<RelayDesc> = self
            .refreshed
            .iter()
            .enumerate()
            .filter(|(index, _)| !dropped.contains(index))
            .map(|(_, desc)| desc.clone())
            .collect();
        newer_docs(plan, &self.authorities, &listed, &self.net.dir.docs)
    }

    fn pump(&mut self, steps: u32, done: impl Fn(&Self) -> bool) {
        self.feed(Input::Tick {
            now: now(self.mono_ms, self.wall_offset_s),
        });
        for _ in 0..steps {
            if done(self) {
                return;
            }
            let delivered = self.deliver_pending();
            let exchanged = self.exchange();
            let busy = delivered
                || exchanged
                || self.in_flight()
                || self.links.values().any(|link| !link.from_client.is_empty());
            if !self.tick(busy) {
                return;
            }
        }
    }

    fn release_all(&mut self) {
        let streams: Vec<StreamId> = self.observed.opened.values().copied().collect();
        for stream in streams {
            self.feed(Input::Release { stream });
        }
        self.deliver_pending();
        self.exchange();
    }
}

fn unlisted_guards(files: &BTreeMap<Key, Vec<u8>>) -> usize {
    files
        .get(&Key::Guards)
        .and_then(|bytes| state::decode_guards(bytes).ok())
        .map_or(0, |set| {
            set.sample()
                .iter()
                .filter(|guard| guard.unlisted_since_s.is_some())
                .count()
        })
}

fn guard_expired(guard: &anon_rpc_tor::path::guard::Guard, now_s: u64) -> bool {
    (match guard.confirmed_at_s {
        Some(at_s) => now_s.saturating_sub(at_s) > GUARD_CONFIRMED_LIFETIME_S,
        None => now_s.saturating_sub(guard.added_at_s) > GUARD_UNCONFIRMED_LIFETIME_S,
    }) || guard
        .unlisted_since_s
        .is_some_and(|at_s| now_s.saturating_sub(at_s) > GUARD_UNLISTED_LIFETIME_S)
}

fn aged_guards(
    cold: Option<&Vec<u8>>,
    warm: Option<&Vec<u8>>,
    start_s: u64,
    end_s: u64,
) -> (usize, usize) {
    let decode = |bytes: Option<&Vec<u8>>| bytes.and_then(|bytes| state::decode_guards(bytes).ok());
    let (Some(cold), Some(warm)) = (decode(cold), decode(warm)) else {
        return (0, 0);
    };
    let held = |kept: &anon_rpc_tor::path::guard::Guard| {
        warm.sample()
            .iter()
            .any(|guard| guard.ids == kept.ids && guard.added_at_s == kept.added_at_s)
    };
    let stale = cold
        .sample()
        .iter()
        .filter(|guard| guard_expired(guard, start_s) && held(guard))
        .count();
    let dropped = cold
        .sample()
        .iter()
        .filter(|guard| !guard_expired(guard, end_s) && !held(guard))
        .count();
    (stale, dropped)
}

fn stalls_open(events: &[Event]) -> Vec<(usize, u32)> {
    let mut open: Vec<(usize, u32)> = Vec::new();
    for event in events {
        match event {
            Event::Stalled { circuit } => open.push(*circuit),
            Event::Destroyed { circuit } => open.retain(|stalled| stalled != circuit),
            _ => {}
        }
    }
    open
}

fn used_guards(events: &[Event]) -> Vec<usize> {
    let used: BTreeSet<usize> = events
        .iter()
        .filter_map(|event| match event {
            Event::Create { relay } if *relay < GUARDS => Some(*relay),
            _ => None,
        })
        .collect();
    used.into_iter().collect()
}

fn dropped_unlisted(files: &BTreeMap<Key, Vec<u8>>, net: &Network, dropped: &[usize]) -> usize {
    files
        .get(&Key::Guards)
        .and_then(|bytes| state::decode_guards(bytes).ok())
        .map_or(0, |set| {
            set.sample()
                .iter()
                .filter(|guard| guard.unlisted_since_s.is_some())
                .filter(|guard| {
                    dropped
                        .iter()
                        .any(|&relay| net.relays[relay].identity.rsa_id() == guard.ids.rsa)
                })
                .count()
        })
}

pub fn run(seed: u64) -> Outcome {
    run_plan(seed, hunted_plan(seed))
}

fn observe_warm(observed: &mut Observed, warm: &mut Driver, stored: &BTreeSet<[u8; 32]>) {
    observed.warm_bootstrapped = warm.observed.bootstrapped;
    observed.warm_restarted = warm
        .observed
        .spans
        .iter()
        .any(|span| span.component == Component::Boot && span.event == "restart-wait");
    observed.warm_held_consensus_len = warm.observed.held_consensus_len;
    observed.warm_refetched = md_requests(&warm.net.events)
        .filter(|digest| stored.contains(digest))
        .count();
    observed.warm_connects = std::mem::take(&mut warm.observed.connects);
    observed.md_file = Some(md_file_check(&warm.fs.files, &warm.net.dir.docs, true));
    observed.warm_events = std::mem::take(&mut warm.net.events);
    let warm_padding = std::mem::take(&mut warm.net.padding);
    observed.padding.cells += warm_padding.cells;
    observed.padding.negotiations += warm_padding.negotiations;
    observed.padding.faults.extend(warm_padding.faults);
    observed.window_faults.append(&mut warm.net.window_faults);
}

pub fn run_plan(seed: u64, plan: Plan) -> Outcome {
    let cold = world(seed, &plan);
    let mut files = BTreeMap::new();
    if let Some(bytes) = &plan.stored_cbt {
        files.insert(Key::Cbt, bytes.clone());
    }
    let mut driver = Driver::new(seed, &plan, cold, files);
    driver.fs.tear = plan.fault == Fault::TornAppend;
    driver.run(&plan);
    let mut served = None;
    if plan.refresh && driver.observed.bootstrapped == 1 && driver.observed.boot_failure.is_none() {
        served = Some(driver.refresh(&plan));
    }
    let mut observed = std::mem::take(&mut driver.observed);
    observed.unlisted_guards = unlisted_guards(&driver.fs.files);
    observed.dropped_unlisted =
        dropped_unlisted(&driver.fs.files, &driver.net, &observed.refresh_dropped);
    observed.events = std::mem::take(&mut driver.net.events);
    observed.padding = std::mem::take(&mut driver.net.padding);
    observed.window_faults = std::mem::take(&mut driver.net.window_faults);
    observed.refused_creates_ms = std::mem::take(&mut driver.net.refused_creates_ms);
    observed.stored = driver.fs.files.clone();
    observed.md_file = Some(md_file_check(&driver.fs.files, &driver.net.dir.docs, false));
    let mut transcript = driver.transcript;
    if plan.warm != Warm::Cold && observed.bootstrapped == 1 {
        let warm_plan = Plan {
            opens: Vec::new(),
            local: Vec::new(),
            addressed: Vec::new(),
            joining: Vec::new(),
            onion: None,
            ..plan.clone()
        };
        let stored = if plan.warm == Warm::WithoutMicrodescs {
            BTreeSet::new()
        } else {
            stored_md_digests(&driver.fs.files, &driver.net.dir.docs)
        };
        if plan.fault == Fault::UnlistedGuard {
            observed.unlisted_marked = mark_unlisted(&mut driver.fs.files, NOW_S);
        }
        let cold_guards = driver.fs.files.get(&Key::Guards).cloned();
        let mut files = std::mem::take(&mut driver.fs.files);
        if plan.warm == Warm::WithoutMicrodescs {
            files.remove(&Key::Microdescs);
        }
        let mut warm_world = world_aged(seed, &plan, plan.warm_age_s);
        if let Some(docs) = served {
            warm_world.net.dir.docs = docs;
        }
        let mut warm = Driver::aged(seed ^ 1, &warm_plan, warm_world, files, plan.warm_age_s);
        warm.run(&warm_plan);
        if plan.warm_age_s > 0 {
            let start_s = NOW_S + plan.warm_age_s;
            (observed.aged_stale_guards, observed.aged_dropped_live) = aged_guards(
                cold_guards.as_ref(),
                warm.fs.files.get(&Key::Guards),
                start_s,
                start_s + warm.mono_ms / 1_000,
            );
        }
        observe_warm(&mut observed, &mut warm, &stored);
        transcript.update(&warm.transcript.finalize());
    }
    Outcome {
        plan,
        digest: transcript.finalize(),
        observed,
    }
}

pub fn md_requests(events: &[Event]) -> impl Iterator<Item = [u8; 32]> + '_ {
    events
        .iter()
        .filter_map(|event| match event {
            Event::DirRequest { path, .. } => path.strip_prefix("/tor/micro/d/"),
            _ => None,
        })
        .flat_map(|wanted| wanted.split('-'))
        .filter_map(|name| {
            let digest =
                ct_base64::decode(name.as_bytes(), ct_base64::Alphabet::StandardUnpadded).ok()?;
            digest.try_into().ok()
        })
}

struct LateStores {
    rng: Drbg,
    held: Vec<(Key, Result<(), StorageError>)>,
}

fn late_stores(seed: u64) -> Option<LateStores> {
    let mut rng = seeded(seed, b"client-store-replies");
    (rng.draw(LATE_STORES_ONE_IN) == 0).then(|| LateStores {
        rng,
        held: Vec::new(),
    })
}

pub fn md_file_check(
    files: &BTreeMap<Key, Vec<u8>>,
    docs: &dirauth::Docs,
    loaded: bool,
) -> MdFileCheck {
    let file = files.get(&Key::Microdescs).map_or(&[][..], Vec::as_slice);
    let text = String::from_utf8_lossy(file);
    let listed: BTreeSet<[u8; 32]> = anon_rpc_tor::dir::Consensus::parse(&docs.consensus)
        .map(|consensus| {
            consensus
                .relays
                .iter()
                .map(|relay| relay.md_digest)
                .collect()
        })
        .unwrap_or_default();
    let mut held = BTreeSet::new();
    let mut check = MdFileCheck {
        loaded,
        ..MdFileCheck::default()
    };
    for document in anon_rpc_tor::dir::microdescs(&text) {
        let len_bytes = u64::try_from(document.text.len()).expect("a length");
        let digest = anon_rpc_tor::dir::microdesc_digest(document.text);
        let live = document.parsed.is_ok() && listed.contains(&digest);
        if live && held.insert(digest) {
            check.live_bytes += len_bytes;
        } else {
            check.waste_bytes += len_bytes;
        }
    }
    check.unstored = listed
        .iter()
        .filter(|digest| docs.microdescs.contains_key(*digest) && !held.contains(*digest))
        .count();
    check
}

pub fn stored_md_digests(
    files: &BTreeMap<Key, Vec<u8>>,
    docs: &dirauth::Docs,
) -> BTreeSet<[u8; 32]> {
    let Some(file) = files.get(&Key::Microdescs) else {
        return BTreeSet::new();
    };
    let file = String::from_utf8_lossy(file);
    docs.microdescs
        .iter()
        .filter(|(_, text)| file.contains(text.as_str()))
        .map(|(digest, _)| *digest)
        .collect()
}
