use anon_rpc_tor::rng::{Drbg, SEED_LEN};
use anon_rpc_tor_sim::Draw as _;
use anon_rpc_tor_sim::client::{self, FALLBACKS, FALLBACKS_FROM, LocalOpen, RELAYS};
use anon_rpc_tor_sim::compress::Encoding;
use anon_rpc_tor_sim::onion::Behavior as OnionBehavior;

pub const OPENS_MAX: u64 = 5;
pub const GROUPS: u64 = 3;
pub const PAYLOAD_LEN_MAX: usize = 200_000;
pub const READ_DELAY_MS_MAX: u64 = 2_000;
pub const BURST_OPENS: u64 = 90;
pub const BURST_PAYLOAD_LEN: usize = 600;
pub const REFRESH_PAYLOAD_LEN: usize = 4_096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    None,
    RefusedConnect { relay: usize },
    SilentRelay { relay: usize },
    RefusingExits,
    BlackHole { relay: usize },
    MuteRelay { relay: usize },
    LoopFaults,
    FullDisk,
    PermissionDenied,
    CorruptState,
    ClockSkew,
    TearGuards,
    NoNetwork,
    RenameFails,
    RemoveFails,
    LockFails,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Upgrade {
    Valid,
    Torn,
    TooLarge,
    Stale,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refresh {
    Clean,
    AppendFull,
    AppendRefused,
    PowerLossCut,
    PowerLossPartial,
    CacheDeleted,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpensAt {
    AfterBoot,
    BeforeBoot,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpenPlan {
    pub group: u64,
    pub payload_len: usize,
    pub read_delay_ms: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    pub fault: Fault,
    pub opens: Vec<OpenPlan>,
    pub onion: Option<OnionBehavior>,
    pub congestion_control: bool,
    pub encodings: Vec<Encoding>,
    pub warm: bool,
    pub idle: bool,
    pub opens_at: OpensAt,
    pub upgrade: Option<Upgrade>,
    pub refresh: Option<Refresh>,
    pub local: Vec<LocalOpen>,
}

pub fn seeded(seed: u64, label: &[u8]) -> Drbg {
    let mut bytes = [0_u8; SEED_LEN];
    bytes[..8].copy_from_slice(&seed.to_be_bytes());
    bytes[8..8 + label.len()].copy_from_slice(label);
    Drbg::new(&bytes)
}

fn pick(rng: &mut Drbg, below: usize) -> usize {
    usize::try_from(rng.draw(below as u64)).expect("small")
}

fn fault(rng: &mut Drbg) -> Fault {
    let fallback = FALLBACKS_FROM + pick(rng, FALLBACKS);
    let middle = FALLBACKS_FROM + FALLBACKS + pick(rng, RELAYS - FALLBACKS_FROM - FALLBACKS);
    match rng.draw(16) {
        0 => Fault::RefusedConnect { relay: fallback },
        1 => Fault::SilentRelay { relay: middle },
        2 => Fault::LoopFaults,
        3 => Fault::FullDisk,
        4 => Fault::PermissionDenied,
        5 => Fault::CorruptState,
        6 => Fault::ClockSkew,
        7 | 8 => Fault::TearGuards,
        9 => Fault::BlackHole { relay: fallback },
        10 => Fault::MuteRelay { relay: fallback },
        _ => Fault::None,
    }
}

pub fn plan(seed: u64) -> Plan {
    if seed >= client::OUTAGE_SEEDS_FROM {
        return Plan {
            fault: Fault::NoNetwork,
            warm: false,
            ..drawn_plan(seed)
        };
    }
    drawn_plan(seed)
}

fn upgrade(rng: &mut Drbg, fault: Fault) -> Option<Upgrade> {
    let drawn = match rng.draw(8) {
        0 | 1 => Some(Upgrade::Valid),
        2 => Some(Upgrade::Torn),
        3 => Some(Upgrade::TooLarge),
        4 => Some(Upgrade::Stale),
        _ => None,
    };
    drawn.filter(|_| fault == Fault::None)
}

fn drawn_plan(seed: u64) -> Plan {
    let mut rng = seeded(seed, b"native-plan");
    let encodings = (0..RELAYS)
        .map(|_| match rng.draw(3) {
            0 => Encoding::Identity,
            1 => Encoding::Deflate,
            _ => Encoding::Zstd { content_size: true },
        })
        .collect();
    let opens = (0..=rng.draw(OPENS_MAX))
        .map(|_| OpenPlan {
            group: rng.draw(GROUPS),
            payload_len: 1 + pick(&mut rng, PAYLOAD_LEN_MAX),
            read_delay_ms: if rng.draw(3) == 0 {
                rng.draw(READ_DELAY_MS_MAX)
            } else {
                0
            },
        })
        .collect();
    let fault = fault(&mut rng);
    let mut plan = Plan {
        fault,
        opens,
        onion: match rng.draw(8) {
            0 | 1 => Some(OnionBehavior::Honest),
            2 => Some(OnionBehavior::Missing),
            _ => None,
        },
        congestion_control: rng.draw(2) == 0,
        encodings,
        warm: fault == Fault::TearGuards || rng.draw(4) == 0,
        idle: rng.draw(3) == 0,
        opens_at: OpensAt::AfterBoot,
        upgrade: None,
        refresh: None,
        local: local(seed),
    };
    plan.upgrade = upgrade(&mut rng, fault);
    if plan.upgrade.is_some() {
        plan.warm = true;
        plan.idle = false;
    }
    plan
}

pub const LOCAL_ONE_IN: u64 = 4;
pub const LOCAL_OPENS_MAX: u64 = 3;

fn local(seed: u64) -> Vec<LocalOpen> {
    let mut rng = seeded(seed, b"native-local");
    if rng.draw(LOCAL_ONE_IN) != 0 {
        return Vec::new();
    }
    let refused = client::refused_targets();
    (0..=rng.draw(LOCAL_OPENS_MAX - 1))
        .map(|_| refused[pick(&mut rng, refused.len())].clone())
        .collect()
}

pub fn burst(seed: u64) -> Plan {
    let opens = (0..BURST_OPENS)
        .map(|request| OpenPlan {
            group: request % GROUPS,
            payload_len: BURST_PAYLOAD_LEN,
            read_delay_ms: 0,
        })
        .collect();
    Plan {
        fault: Fault::None,
        opens,
        onion: None,
        congestion_control: true,
        warm: false,
        idle: false,
        opens_at: OpensAt::BeforeBoot,
        upgrade: None,
        ..plan(seed)
    }
}

pub fn refusing(seed: u64) -> Plan {
    Plan {
        fault: Fault::RefusingExits,
        onion: None,
        warm: false,
        upgrade: None,
        ..plan(seed)
    }
}

pub fn refresh_plan(seed: u64) -> Plan {
    let mut rng = seeded(seed, b"native-refresh");
    let refresh = match rng.draw(6) {
        0 => Refresh::AppendFull,
        1 => Refresh::AppendRefused,
        2 => Refresh::PowerLossCut,
        3 => Refresh::PowerLossPartial,
        4 => Refresh::CacheDeleted,
        _ => Refresh::Clean,
    };
    Plan {
        fault: Fault::None,
        opens: vec![OpenPlan {
            group: 0,
            payload_len: REFRESH_PAYLOAD_LEN,
            read_delay_ms: 0,
        }],
        onion: None,
        warm: false,
        idle: false,
        opens_at: OpensAt::AfterBoot,
        upgrade: None,
        refresh: Some(refresh),
        ..drawn_plan(seed)
    }
}

pub fn network_plan(plan: &Plan) -> client::Plan {
    client::Plan {
        congestion_control: plan.congestion_control,
        encodings: plan.encodings.clone(),
        fault: match plan.fault {
            Fault::SilentRelay { relay } => client::Fault::SilentRelay { relay },
            Fault::RefusingExits => client::Fault::RefusingExits,
            _ => client::Fault::None,
        },
        opens: Vec::new(),
        warm: client::Warm::Cold,
        refresh: plan.refresh.is_some(),
        rotate_guards: false,
        onion: plan.onion,
        directory: client::DirectorySize::Small,
        later: Vec::new(),
        first_wave: client::FirstWave::StaysOpen,
        stored_cbt: None,
        idle_ms: 0,
        exit: client::Exit::Close,
        joining: Vec::new(),
        latency_ms: 0,
        readers: std::collections::BTreeMap::new(),
        local: Vec::new(),
        addressed: Vec::new(),
        warm_age_s: 0,
    }
}

pub fn shrink_steps(plan: &Plan) -> Vec<Plan> {
    let mut smaller = Vec::new();
    if !plan.local.is_empty() {
        smaller.push(Plan {
            local: Vec::new(),
            ..plan.clone()
        });
    }
    for at in 0..plan.opens.len() {
        let mut fewer = plan.clone();
        fewer.opens.remove(at);
        smaller.push(fewer);
    }
    if plan.onion.is_some() {
        smaller.push(Plan {
            onion: None,
            ..plan.clone()
        });
    }
    if plan.upgrade.is_some() {
        smaller.push(Plan {
            upgrade: None,
            ..plan.clone()
        });
    }
    if plan.warm && plan.fault != Fault::TearGuards && plan.upgrade.is_none() {
        smaller.push(Plan {
            warm: false,
            ..plan.clone()
        });
    }
    if plan.idle {
        smaller.push(Plan {
            idle: false,
            ..plan.clone()
        });
    }
    if plan.fault != Fault::None {
        smaller.push(Plan {
            fault: Fault::None,
            warm: false,
            ..plan.clone()
        });
    }
    for (at, open) in plan.opens.iter().enumerate() {
        if open.payload_len > 1 || open.read_delay_ms > 0 {
            let mut lighter = plan.clone();
            lighter.opens[at] = OpenPlan {
                group: open.group,
                payload_len: open.payload_len.div_ceil(2),
                read_delay_ms: open.read_delay_ms / 2,
            };
            smaller.push(lighter);
        }
    }
    smaller
}
