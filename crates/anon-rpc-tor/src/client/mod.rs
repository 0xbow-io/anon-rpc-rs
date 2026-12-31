mod boot;
mod chan;
mod circ;
mod fetch;
mod mdfetch;
mod netdir;
mod onion;
mod paced;
mod pad;
mod preemptive;
mod progress;
mod span;
mod store;
mod stream;
mod transport;
mod verified;

use alloc::collections::VecDeque;
use alloc::string::String;
use alloc::vec::Vec;
use core::net::SocketAddr;

use crate::kind::Kind;
use crate::path::guard::Now;
use crate::path::manager::GuardMgr;
use crate::rng::{Drbg, SEED_LEN};

pub use boot::{ATTEMPT_OUTLIVED, BOOT_RESTARTS_MAX};
pub use fetch::{DECODED_LEN_MAX, decode_dir_response};
pub use pad::{ITO_HIGH_MS_DEFAULT, ITO_LOW_MS_DEFAULT, ITO_MS_MAX};
pub use span::{Component, SPAN_DETAIL_LEN_MAX, Scope, Span};
pub use store::{MD_FILE_WASTE_PERCENT_MAX, md_file_lines};
pub use transport::{LinkTransport, Transport, date_time};
pub use verified::{VerifiedDirectory, process_directory};

pub const OUTPUTS_MAX: usize = 65_536;
pub const WORK_MAX: usize = 4_096;

pub(crate) enum Work {
    FetchDone(
        fetch::Doc,
        fetch::Source,
        Result<Vec<u8>, fetch::FetchError>,
    ),
    CircuitLost(circ::CircId, Kind),
    OnionDescribe(onion::ConnectId),
    OnionAttempt(onion::ConnectId),
    ServePending,
    StreamLeft(circ::CircId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ConnId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StreamId(pub u32);

#[cfg(feature = "sim")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SimLimits {
    pub md_batch_max: usize,
    pub md_lanes_max: usize,
    pub outbox_len_max: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RequestId(pub u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IsolationKey(pub u64);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Key {
    Guards,
    Cbt,
    Consensus,
    AuthCerts,
    Microdescs,
}

impl Key {
    pub const ALL: [Self; 5] = [
        Self::Guards,
        Self::Cbt,
        Self::Consensus,
        Self::AuthCerts,
        Self::Microdescs,
    ];

    pub fn in_state_dir(self) -> bool {
        matches!(self, Self::Guards | Self::Cbt)
    }

    pub fn file_name(self) -> &'static str {
        match self {
            Self::Guards => "guards",
            Self::Cbt => "build-times",
            Self::Consensus => "consensus-microdesc",
            Self::AuthCerts => "authority-certs",
            Self::Microdescs => "microdescs",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StorageError {
    Missing,
    Permission,
    AccessFailed,
    Full,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Target {
    pub host: String,
    pub port: u16,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Input<'a> {
    Tick {
        now: Now,
    },
    Connected {
        conn: ConnId,
    },
    ConnectFailed {
        conn: ConnId,
    },
    Received {
        conn: ConnId,
        bytes: &'a [u8],
    },
    Closed {
        conn: ConnId,
    },
    Loaded {
        key: Key,
        result: Result<Vec<u8>, StorageError>,
    },
    Stored {
        key: Key,
        result: Result<(), StorageError>,
    },
    Bootstrap,
    Open {
        request: RequestId,
        isolation: IsolationKey,
        target: &'a Target,
    },
    Write {
        stream: StreamId,
        bytes: &'a [u8],
    },
    Shutdown {
        stream: StreamId,
    },
    Release {
        stream: StreamId,
    },
    Pace {
        stream: StreamId,
    },
    Read {
        stream: StreamId,
        bytes: u64,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Output {
    Connect {
        conn: ConnId,
        address: SocketAddr,
    },
    Send {
        conn: ConnId,
        bytes: Vec<u8>,
    },
    Close {
        conn: ConnId,
    },
    WakeAt {
        now_ms: u64,
    },
    Load {
        key: Key,
    },
    Store {
        key: Key,
        bytes: Vec<u8>,
    },
    Append {
        key: Key,
        offset_bytes: u64,
        bytes: Vec<u8>,
    },
    Progress {
        text: String,
    },
    Span(Span),
    Bootstrapped,
    Opened {
        request: RequestId,
        stream: StreamId,
    },
    Connected {
        stream: StreamId,
    },
    Data {
        stream: StreamId,
        bytes: Vec<u8>,
    },
    Ended {
        stream: StreamId,
        kind: Option<Kind>,
    },
    Failed {
        request: Option<RequestId>,
        kind: Kind,
        detail: String,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fallback {
    pub rsa_id: [u8; 20],
    pub ed_id: [u8; 32],
    pub address: SocketAddr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Config {
    pub authorities: Vec<[u8; 20]>,
    pub fallbacks: Vec<Fallback>,
    pub boot_restarts_max: u32,
    pub first_paths_pct: u32,
}

pub const FALLBACKS_MAX: usize = 256;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConfigError {
    NoAuthorities,
    TooManyAuthorities,
    NoFallbacks,
    TooManyFallbacks,
    TooManyBootRestarts,
    FirstPathsPastWhole,
}

impl Config {
    pub fn tor_network() -> Self {
        let authorities = crate::dir::AUTHORITIES
            .iter()
            .map(|authority| authority.v3ident)
            .collect();
        let fallbacks = crate::dir::FALLBACK_DIRS
            .iter()
            .filter_map(|dir| {
                let address = dir.or_ports.iter().find(|address| address.is_ipv4())?;
                Some(Fallback {
                    rsa_id: dir.rsa_identity,
                    ed_id: dir.ed25519_identity,
                    address: *address,
                })
            })
            .take(FALLBACKS_MAX)
            .collect();
        Self {
            authorities,
            fallbacks,
            boot_restarts_max: BOOT_RESTARTS_MAX,
            first_paths_pct: 0,
        }
    }
}

const _: () = assert!(crate::dir::FALLBACK_DIRS.len() <= FALLBACKS_MAX);
const _: () = assert!(crate::dir::AUTHORITIES.len() <= crate::dir::AUTHORITY_ENTRIES_MAX);

pub struct Client<T: Transport> {
    config: Config,
    transport: T,
    rng: Drbg,
    now: Now,
    outputs: VecDeque<Output>,
    wake_ms: Option<u64>,
    chans: chan::Chans<T::Tls>,
    circs: circ::Circs,
    streams: stream::Streams,
    fetches: fetch::Fetches,
    boot: boot::Boot,
    store: store::Store,
    guards: GuardMgr,
    cbt: crate::path::cbt::Cbt,
    onions: onion::Onions,
    vanguards: crate::path::vanguard::VanguardSet,
    work: VecDeque<Work>,
}

impl<T: Transport> Client<T> {
    pub fn new(
        config: Config,
        transport: T,
        entropy_seed: &[u8; SEED_LEN],
        now: Now,
    ) -> Result<Self, ConfigError> {
        let _dit = ecc_field::dit::Guard::set();
        if config.authorities.is_empty() {
            return Err(ConfigError::NoAuthorities);
        }
        if config.authorities.len() > crate::dir::AUTHORITY_ENTRIES_MAX {
            return Err(ConfigError::TooManyAuthorities);
        }
        if config.fallbacks.is_empty() {
            return Err(ConfigError::NoFallbacks);
        }
        if config.fallbacks.len() > FALLBACKS_MAX {
            return Err(ConfigError::TooManyFallbacks);
        }
        if config.boot_restarts_max > BOOT_RESTARTS_MAX {
            return Err(ConfigError::TooManyBootRestarts);
        }
        if config.first_paths_pct > 100 {
            return Err(ConfigError::FirstPathsPastWhole);
        }
        Ok(Self {
            config,
            transport,
            rng: Drbg::new(entropy_seed),
            now,
            outputs: VecDeque::new(),
            wake_ms: None,
            chans: chan::Chans::new(),
            circs: circ::Circs::new(),
            streams: stream::Streams::new(),
            fetches: fetch::Fetches::new(),
            boot: boot::Boot::new(),
            store: store::Store::new(),
            guards: GuardMgr::new(crate::path::guard::GuardSet::default(), now),
            cbt: crate::path::cbt::Cbt::default(),
            onions: onion::Onions::new(),
            vanguards: crate::path::vanguard::VanguardSet::new(),
            work: VecDeque::new(),
        })
    }

    pub fn has_unsaved_state(&self) -> bool {
        self.store.unsaved()
    }

    pub fn save_state(&mut self) {
        self.flush_state(true);
        self.settle();
    }

    pub fn outbox_room(&self, stream: StreamId) -> Option<usize> {
        self.streams.outbox_room(stream)
    }

    pub fn outbox_len_max(&self) -> usize {
        self.streams.outbox_len_max()
    }

    #[cfg(feature = "sim")]
    pub fn sim_primary_guards(&self) -> Vec<[u8; 20]> {
        let primary = self.guards.guards().primary();
        primary.iter().map(|ids| ids.rsa).collect()
    }

    #[cfg(feature = "sim")]
    pub fn sim_guard_retry_at_ms(&self, rsa_id: &[u8; 20]) -> Option<u64> {
        let sample = self.guards.guards().sample();
        let guard = sample.iter().find(|guard| guard.ids.rsa == *rsa_id)?;
        guard.sim_retry_at_ms()
    }

    #[cfg(feature = "sim")]
    pub fn sim_close_unused_exits(&mut self) -> usize {
        self.close_unused_exits()
    }

    pub fn boot_waiting(&self) -> Option<(Kind, &'static str)> {
        self.boot.waiting()
    }

    #[cfg(feature = "sim")]
    pub fn spare_exit_launches_ms(&self) -> Vec<u64> {
        self.circs
            .iter()
            .filter(|(_, circ)| circ.purpose == circ::Purpose::Exit && circ.is_built())
            .filter(|(_, circ)| circ.isolation.is_none() && circ.streams == 0)
            .map(|(_, circ)| circ.launched_ms)
            .collect()
    }

    #[cfg(feature = "sim")]
    pub fn idle_spent_circuits(&mut self) -> usize {
        let spent_ms = self.now.mono_ms.saturating_sub(circ::DIRTY_MS_MAX);
        let spent: Vec<circ::CircId> = self
            .circs
            .iter()
            .filter(|(_, circ)| circ.is_built())
            .filter(|(_, circ)| circ.dirty_since_ms.is_some_and(|since| since <= spent_ms))
            .map(|(id, _)| id)
            .collect();
        let idle = spent.into_iter().filter(|id| !self.carries_streams(*id));
        idle.count()
    }

    #[cfg(feature = "sim")]
    pub fn boot_restarts(&self) -> u32 {
        self.boot.restarts()
    }

    #[cfg(feature = "sim")]
    pub fn boot_restart_at_ms(&self) -> Option<u64> {
        self.boot.restart_at_ms()
    }

    #[cfg(feature = "sim")]
    pub fn wanted_wake_ms(&self) -> Option<u64> {
        self.next_wake_ms()
    }

    #[cfg(feature = "sim")]
    pub fn stale_wake_ms(&self) -> Option<u64> {
        self.next_wake_ms()
            .filter(|at_ms| *at_ms <= self.now.mono_ms)
    }

    #[cfg(feature = "sim")]
    pub fn stale_wake_source(&self) -> &'static str {
        [
            ("circuits", self.circs.next_deadline_ms()),
            ("fetches", self.fetches.next_deadline_ms()),
            ("streams", self.streams.next_deadline_ms()),
            ("onions", self.onions.next_deadline_ms()),
            ("refresh", self.boot.refresh_at_ms()),
            ("restart", self.boot.restart_at_ms()),
            ("preemptive", self.boot.preemptive_wake_ms()),
            ("hedge", self.boot.md.hedge_wake_ms()),
            ("flush", self.store.flush_at_ms()),
            ("padding", self.next_padding_ms()),
        ]
        .into_iter()
        .filter_map(|(name, at)| at.map(|at_ms| (at_ms, name)))
        .min()
        .map_or("none", |(_, name)| name)
    }

    #[cfg(feature = "sim")]
    pub fn held_consensus_len(&self) -> usize {
        self.boot.consensus_text().len()
    }

    #[cfg(feature = "sim")]
    pub fn held_microdesc_len(&self) -> usize {
        if self.boot.md.active || !self.store_loaded() {
            return 0;
        }
        self.boot.mds_text().len()
    }

    pub fn has_open_guard_channel(&self) -> bool {
        let any_relay = sim_canary!("client-guard-channel-any-relay");
        self.chans
            .open_relays()
            .any(|relay| any_relay || self.guards.guards().get(relay).is_some())
    }

    pub fn has_every_microdesc(&self) -> bool {
        self.boot
            .net
            .as_ref()
            .is_some_and(netdir::NetDir::has_every_microdesc)
    }

    #[cfg(feature = "sim")]
    pub fn exit_close_ms(&mut self) -> Option<u64> {
        let length = 3;
        let timeouts = self
            .cbt
            .timeouts(crate::path::cbt::Action::BuildCircuit { length });
        (!self.cbt.learning()).then_some(timeouts.close_ms)
    }

    #[cfg(feature = "sim")]
    pub fn set_sim_limits(&mut self, limits: SimLimits) {
        self.boot
            .md
            .set_limits(limits.md_batch_max, limits.md_lanes_max);
        self.streams.set_outbox_len_max(limits.outbox_len_max);
    }

    pub fn poll_output(&mut self) -> Option<Output> {
        self.outputs.pop_front()
    }

    pub fn handle(&mut self, input: Input<'_>) {
        let _dit = ecc_field::dit::Guard::set();
        if let Input::Read { stream, bytes } = input {
            if !self.read(stream, bytes) {
                return;
            }
        } else {
            self.take(input);
        }
        // Bound: a round that leaves work behind removed a channel in its flush.
        for _ in 0..=chan::CHANNELS_MAX {
            self.run_work();
            self.flush_all();
            if self.work.is_empty() {
                break;
            }
        }
        assert!(self.work.is_empty());
        self.settle();
    }

    fn take(&mut self, input: Input<'_>) {
        match input {
            Input::Tick { now } => self.tick(now),
            Input::Connected { conn } => self.on_connected(conn),
            Input::ConnectFailed { conn } | Input::Closed { conn } => self.on_conn_lost(conn),
            Input::Received { conn, bytes } => self.on_received(conn, bytes),
            Input::Loaded { key, result } => self.on_loaded(key, result),
            Input::Stored { key, result } => self.on_stored(key, result),
            Input::Bootstrap => self.bootstrap(),
            Input::Open {
                request,
                isolation,
                target,
            } => self.open(request, isolation, target),
            Input::Write { stream, bytes } => self.write(stream, bytes),
            Input::Shutdown { stream } => self.shutdown(stream),
            Input::Release { stream } => self.release(stream),
            Input::Pace { stream } => self.pace(stream),
            Input::Read { stream, bytes } => {
                self.read(stream, bytes);
            }
        }
    }

    fn defer(&mut self, work: Work) {
        assert!(self.work.len() < WORK_MAX);
        self.work.push_back(work);
    }

    fn run_work(&mut self) {
        for _ in 0..WORK_MAX {
            let Some(work) = self.work.pop_front() else {
                return;
            };
            match work {
                Work::FetchDone(doc, source, result) => self.fetch_done(doc, source, result),
                Work::CircuitLost(id, kind) => {
                    self.fetches_lost(id, kind);
                    self.onions_lost(id, kind);
                    self.streams_lost(id, kind);
                    self.preemptive_lost(id);
                    self.serve_pending();
                }
                Work::OnionDescribe(id) => self.describe_next(id),
                Work::OnionAttempt(id) => self.attempt_next(id),
                Work::ServePending => self.serve_pending(),
                Work::StreamLeft(id) => self.retire_if_spent(id),
            }
        }
        assert!(self.work.is_empty());
    }

    fn emit(&mut self, output: Output) {
        assert!(self.outputs.len() < OUTPUTS_MAX);
        self.outputs.push_back(output);
    }

    fn fail(&mut self, request: Option<RequestId>, kind: Kind, detail: &str) {
        let scope = request.map_or(Scope::Client, |_| Scope::Unattributed);
        self.span_scoped(scope, Component::Client, "failed", 0, kind.name());
        self.emit(Output::Failed {
            request,
            kind,
            detail: String::from(detail),
        });
    }

    fn span(&mut self, component: Component, event: &'static str, detail: &str) {
        self.span_elapsed(component, event, 0, detail);
    }

    fn span_elapsed(
        &mut self,
        component: Component,
        event: &'static str,
        elapsed_ms: u64,
        detail: &str,
    ) {
        self.span_in(None, component, event, elapsed_ms, detail);
    }

    fn span_in(
        &mut self,
        isolation: Option<IsolationKey>,
        component: Component,
        event: &'static str,
        elapsed_ms: u64,
        detail: &str,
    ) {
        let scope = Scope::of(component, isolation);
        self.span_scoped(scope, component, event, elapsed_ms, detail);
    }

    fn span_scoped(
        &mut self,
        scope: Scope,
        component: Component,
        event: &'static str,
        elapsed_ms: u64,
        detail: &str,
    ) {
        self.emit(Output::Span(Span {
            at_ms: self.now.mono_ms,
            elapsed_ms,
            component,
            event,
            detail: span::clip(detail),
            scope,
        }));
    }

    fn tick(&mut self, now: Now) {
        if now.mono_ms >= self.now.mono_ms {
            self.now = now;
        }
        self.expire_circuits();
        self.expire_fetches();
        self.expire_streams();
        self.expire_onions();
        self.boot_tick();
        self.serve_pending();
        self.flush_state(false);
        self.pad_idle_channels();
    }

    fn settle(&mut self) {
        let wake_ms = self.next_wake_ms();
        if wake_ms != self.wake_ms {
            self.wake_ms = wake_ms;
            if let Some(now_ms) = wake_ms {
                self.emit(Output::WakeAt { now_ms });
            }
        }
    }

    fn next_wake_ms(&self) -> Option<u64> {
        [
            self.circs.next_deadline_ms(),
            self.fetches.next_deadline_ms(),
            self.streams.next_deadline_ms(),
            self.onions.next_deadline_ms(),
            self.boot.refresh_at_ms(),
            self.boot.restart_at_ms(),
            self.boot.preemptive_wake_ms(),
            self.boot.md.hedge_wake_ms(),
            self.store.flush_at_ms(),
            self.next_padding_ms(),
        ]
        .into_iter()
        .flatten()
        .min()
    }

    fn now_us(&self) -> u64 {
        self.now.mono_ms.saturating_mul(1_000)
    }
}
