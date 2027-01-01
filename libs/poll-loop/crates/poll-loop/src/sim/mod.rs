mod cell;
mod executor;
mod home;
mod pipe;
mod rng;
mod timer;
mod trace;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::future::Future;
use std::net::{IpAddr, SocketAddr};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::bounds::{ADDRESSES_MAX, STORED_BYTES_MAX};
use crate::key;
use crate::seam::{Bound, BoxFuture, ByteStream, Net, NetError};
use cell::Kept;
use executor::{SimTask, TaskKey};
use home::Homes;
pub use home::{DRIVERS_MAX, SimDriver, TURN_EDGES_MAX};
pub use pipe::SimListener;
use pipe::{Conn, ListenerState};
use rng::SplitMix64;
use trace::{Event, Trace};

pub const STEPS_MAX: u32 = 1 << 20;
pub const DELAY_MS_MAX: u64 = 10_000;
pub const PIPE_BYTES_MAX: u64 = 64 * 1024;
pub const BACKLOG_MAX: u32 = 64;
pub const UNIX_TIME_S_AT_START: u64 = 1_798_761_600;
pub const PER_MILLE_MAX: u16 = 1000;
const TEARDOWN_ROUNDS_MAX: u32 = 8;

macro_rules! sim_canary {
    ($state:expr, $name:literal) => {
        $state.armed == Some($name)
    };
}
use sim_canary;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Canary {
    pub name: &'static str,
    pub sentence: &'static str,
}

pub const CANARIES: &[Canary] = &[
    Canary {
        name: "clock-overshoots-a-timer",
        sentence: "The clock jumps to the last timer's deadline instead of the next one.",
    },
    Canary {
        name: "pipe-drops-a-byte",
        sentence: "A write reports every byte written but delivers one fewer.",
    },
    Canary {
        name: "reader-wake-lost",
        sentence: "A write that delivers at once never wakes the waiting reader.",
    },
    Canary {
        name: "faults-ignore-their-setting",
        sentence: "Connect refusals and resets are never injected, whatever the faults ask.",
    },
    Canary {
        name: "connect-times-out-early",
        sentence: "A connect whose handshake never answers times out at half of CONNECT_TIMEOUT_MS.",
    },
    Canary {
        name: "driver-close-strands-wakers",
        sentence: "A caller that stops turning its driver keeps the edges routed to it instead of handing them back.",
    },
    Canary {
        name: "panic-ends-the-loop",
        sentence: "A task that panics ends every task on its loop, as a loop without a guard around each poll would.",
    },
    Canary {
        name: "turn-drops-an-edge",
        sentence: "A driver's turn wakes every waiting caller but the last edge it took.",
    },
    Canary {
        name: "heavy-step-never-resumes",
        sentence: "A heavy step that the world put off to a later turn is never woken again.",
    },
    Canary {
        name: "turn-leaves-edges",
        sentence: "A driver's turn takes one kernel batch of edges and leaves the rest, which an edge-triggered host never hears of again.",
    },
];

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Faults {
    pub connect_refused_per_mille: u16,
    pub reset_per_mille: u16,
    pub delay_ms_max: u64,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Injected {
    pub refused: u32,
    pub resets: u32,
    pub delayed: u32,
    pub timeouts: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SimError {
    Stalled { now_ms: u64 },
    StepsExhausted,
}

impl fmt::Display for SimError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Stalled { now_ms } => {
                write!(
                    formatter,
                    "every task waits and no event is due at {now_ms} ms"
                )
            }
            Self::StepsExhausted => write!(formatter, "the run took {STEPS_MAX} polls"),
        }
    }
}

impl std::error::Error for SimError {}

pub(super) struct State {
    rng: SplitMix64,
    now_ms: u64,
    unix_start_s: u64,
    trace: Trace,
    armed: Option<&'static str>,
    faults: Faults,
    timeouts_per_mille: u16,
    heavy_per_mille: u16,
    heavy_deferred: Vec<std::task::Waker>,
    heavy_deferrals: u32,
    injected: Injected,
    tasks: Vec<Option<SimTask>>,
    free: Vec<u32>,
    generation: u64,
    timers: BTreeMap<(u64, u64), std::task::Waker>,
    timer_seq: u64,
    listeners: BTreeMap<SocketAddr, ListenerState>,
    black_holes: BTreeSet<SocketAddr>,
    names: BTreeMap<String, Vec<IpAddr>>,
    conns: BTreeMap<u64, Conn>,
    conn_seq: u64,
    storage: BTreeMap<PathBuf, Vec<u8>>,
}

impl State {
    fn record(&mut self, event: &Event) {
        self.trace.record(self.now_ms, event);
    }
}

pub(super) struct Ready {
    set: BTreeSet<TaskKey>,
    woken: std::sync::mpsc::Receiver<TaskKey>,
}

impl Ready {
    fn gather(&mut self) -> &mut BTreeSet<TaskKey> {
        // Bound: one wake a turn; each task is queued at most once a wake, and wakes happen on the world's thread between turns.
        while let Ok(key) = self.woken.try_recv() {
            self.set.insert(key);
        }
        &mut self.set
    }

    fn clear(&mut self) {
        self.gather().clear();
    }
}

pub(super) struct Inner {
    state: Kept<State>,
    ready: Kept<Ready>,
    wakes: std::sync::mpsc::Sender<TaskKey>,
    homes: Kept<Homes>,
}

pub struct World {
    inner: Arc<Inner>,
    seed: u64,
}

impl fmt::Debug for World {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("World")
            .field("seed", &self.seed)
            .field("now_ms", &self.now_ms())
            .finish_non_exhaustive()
    }
}

impl World {
    pub fn new(seed: u64) -> Self {
        let state = State {
            rng: SplitMix64::new(seed),
            now_ms: 0,
            unix_start_s: UNIX_TIME_S_AT_START,
            trace: Trace::new(seed, std::env::var_os("SIM_TRACE").is_some()),
            armed: None,
            faults: Faults::default(),
            timeouts_per_mille: 0,
            heavy_per_mille: 0,
            heavy_deferred: Vec::new(),
            heavy_deferrals: 0,
            injected: Injected::default(),
            tasks: Vec::new(),
            free: Vec::new(),
            generation: 0,
            timers: BTreeMap::new(),
            timer_seq: 0,
            listeners: BTreeMap::new(),
            black_holes: BTreeSet::new(),
            names: BTreeMap::new(),
            conns: BTreeMap::new(),
            conn_seq: 0,
            storage: BTreeMap::new(),
        };
        let (wakes, woken) = std::sync::mpsc::channel();
        let ready = Ready {
            set: BTreeSet::new(),
            woken,
        };
        let inner = Arc::new(Inner {
            state: Kept::new(state),
            ready: Kept::new(ready),
            wakes,
            homes: Kept::new(Homes::default()),
        });
        Self { inner, seed }
    }

    pub fn seed(&self) -> u64 {
        self.seed
    }

    pub fn net(&self) -> Arc<dyn Net> {
        Arc::new(SimNet {
            inner: Arc::clone(&self.inner),
        })
    }

    pub fn set_faults(&self, faults: Faults) {
        let faults = Faults {
            delay_ms_max: faults.delay_ms_max.min(DELAY_MS_MAX),
            ..faults
        };
        self.inner.state.with(|state| state.faults = faults);
    }

    pub fn set_connect_timeouts(&self, per_mille: u16) {
        let per_mille = per_mille.min(PER_MILLE_MAX);
        self.inner
            .state
            .with(|state| state.timeouts_per_mille = per_mille);
    }

    pub fn set_heavy_deferrals(&self, per_mille: u16) {
        let per_mille = per_mille.min(PER_MILLE_MAX);
        self.inner
            .state
            .with(|state| state.heavy_per_mille = per_mille);
    }

    pub fn heavy_deferrals(&self) -> u32 {
        self.inner.state.with(|state| state.heavy_deferrals)
    }

    pub fn set_unix_time_s(&self, unix_time_s: u64) {
        self.inner.state.with(|state| {
            state.unix_start_s = unix_time_s.saturating_sub(state.now_ms / 1000);
        });
    }

    pub fn arm(&self, canary: Option<&str>) -> bool {
        let found = canary.map(|name| CANARIES.iter().find(|known| known.name == name));
        if found.is_some_and(|known| known.is_none()) {
            return false;
        }
        let armed = found.flatten().map(|known| known.name);
        self.inner.state.with(|state| state.armed = armed);
        self.inner.homes.with(|homes| homes.arm(armed));
        true
    }

    pub fn driver(&self) -> Option<SimDriver> {
        home::open(&self.inner)
    }

    pub fn name(&self, host: &str, addresses: &[IpAddr]) -> Result<(), NetError> {
        if u32::try_from(addresses.len()).map_or(true, |count| count > ADDRESSES_MAX) {
            return Err(NetError::Full(Bound::Addresses));
        }
        self.inner.state.with(|state| {
            state.names.insert(host.to_owned(), addresses.to_vec());
        });
        Ok(())
    }

    pub fn listen(&self, address: SocketAddr) -> Result<SimListener, NetError> {
        pipe::listen(&self.inner, address)
    }

    pub fn black_hole(&self, address: SocketAddr) -> Result<(), NetError> {
        self.inner.state.with(|state| {
            let full =
                u32::try_from(state.black_holes.len()).map_or(true, |count| count >= ADDRESSES_MAX);
            if full && !state.black_holes.contains(&address) {
                return Err(NetError::Full(Bound::Addresses));
            }
            state.black_holes.insert(address);
            Ok(())
        })
    }

    pub fn block_on<F: Future>(&self, future: F) -> Result<F::Output, SimError> {
        executor::block_on(&self.inner, future)
    }

    pub fn now_ms(&self) -> u64 {
        self.inner.state.with(|state| state.now_ms)
    }

    pub fn digest(&self) -> u64 {
        self.inner.state.with(|state| state.trace.digest())
    }

    pub fn injected(&self) -> Injected {
        self.inner.state.with(|state| state.injected)
    }
}

impl Drop for World {
    fn drop(&mut self) {
        // Bound: each round drops the tasks that the last round's drops spawned.
        for _ in 0..TEARDOWN_ROUNDS_MAX {
            let parts = self.inner.state.with(|state| {
                state.free.clear();
                (
                    std::mem::take(&mut state.tasks),
                    std::mem::take(&mut state.timers),
                    std::mem::take(&mut state.conns),
                    std::mem::take(&mut state.listeners),
                    std::mem::take(&mut state.heavy_deferred),
                )
            });
            let spawned = parts.0.iter().any(Option::is_some);
            drop(parts);
            if !spawned {
                break;
            }
        }
        self.inner.ready.with(Ready::clear);
    }
}

struct SimNet {
    inner: Arc<Inner>,
}

impl Net for SimNet {
    fn now_ms(&self) -> u64 {
        self.inner.state.with(|state| state.now_ms)
    }

    fn unix_time_s(&self) -> u64 {
        self.inner
            .state
            .with(|state| state.unix_start_s.saturating_add(state.now_ms / 1000))
    }

    fn fill_entropy(&self, out: &mut [u8]) -> Result<(), NetError> {
        self.inner.state.with(|state| {
            state.rng.fill(out);
            let bytes = u64::try_from(out.len()).unwrap_or(u64::MAX);
            state.record(&Event::Entropy { bytes });
        });
        Ok(())
    }

    fn sleep_until_ms(&self, deadline_ms: u64) -> BoxFuture<Result<(), NetError>> {
        Box::pin(timer::SimSleep::new(Arc::clone(&self.inner), deadline_ms))
    }

    fn spawn(&self, task: BoxFuture<()>) -> Result<(), NetError> {
        executor::spawn(&self.inner, task, false)
    }

    fn spawn_host(&self, task: BoxFuture<()>) -> Result<(), NetError> {
        executor::spawn(&self.inner, task, true)
    }

    fn poll_heavy(&self, cx: &mut std::task::Context<'_>) -> std::task::Poll<()> {
        self.inner.state.with(|state| state.defer_heavy(cx.waker()))
    }

    fn resolve(&self, host: &str, port: u16) -> BoxFuture<Result<Vec<SocketAddr>, NetError>> {
        let found = self.inner.state.with(|state| {
            let found = state.names.get(host).cloned();
            let count = found.as_ref().map_or(0, Vec::len);
            let found_count = u32::try_from(count).unwrap_or(u32::MAX);
            state.record(&Event::Resolve { found: found_count });
            found
        });
        let addresses = found
            .filter(|addresses| !addresses.is_empty())
            .map(|addresses| {
                addresses
                    .into_iter()
                    .map(|ip| SocketAddr::new(ip, port))
                    .collect()
            })
            .ok_or(NetError::Resolve);
        Box::pin(async move { addresses })
    }

    fn connect(&self, address: SocketAddr) -> BoxFuture<Result<Box<dyn ByteStream>, NetError>> {
        Box::pin(pipe::connect(Arc::clone(&self.inner), address))
    }

    fn load(&self, dir: &Path, key: &str) -> BoxFuture<Result<Option<Vec<u8>>, NetError>> {
        let loaded = key::check(key).map(|()| {
            self.inner.state.with(|state| {
                let found = state.storage.get(&dir.join(key)).cloned();
                state.record(&Event::Load {
                    found: found.is_some(),
                });
                found
            })
        });
        Box::pin(async move { loaded })
    }

    fn store(&self, dir: &Path, key: &str, bytes: Vec<u8>) -> BoxFuture<Result<(), NetError>> {
        let stored = key::check(key).and_then(|()| {
            let length = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
            if length > STORED_BYTES_MAX {
                return Err(NetError::Full(Bound::StoredBytes));
            }
            self.inner.state.with(|state| {
                state.record(&Event::Store { bytes: length });
                state.storage.insert(dir.join(key), bytes);
            });
            Ok(())
        });
        Box::pin(async move { stored })
    }
}
