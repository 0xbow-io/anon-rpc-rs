// Thin handles on the copied Arti code for the congestion benchmark. Unlike
// `driver.rs`, they hand Arti its own types (a decoded `SendmeTag`, a
// `CongestionSignals`) and a clock that costs one atomic load, so the
// benchmark times Arti's congestion code rather than the harness. Not copied
// from Arti.

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use tor_cell::relaycell::msg::SendmeTag;
use tor_rtcompat::{
    CoarseInstant, CoarseTimeProvider, DynTimeProvider, RealCoarseTimeProvider, SleepProvider,
};
use web_time_compat::{Duration, Instant};

use crate::ccparams::CongestionControlParams;
use crate::congestion::rtt::RoundtripTimeEstimator;
use crate::congestion::{CongestionControl, CongestionSignals, CongestionWindow, State};

#[derive(Clone)]
pub struct FastClock {
    base: Instant,
    now_us: Arc<AtomicU64>,
}

impl FastClock {
    pub fn new() -> Self {
        Self {
            base: Instant::now(),
            now_us: Arc::new(AtomicU64::new(0)),
        }
    }

    pub fn set_us(&self, now_us: u64) {
        self.now_us.store(now_us, Ordering::Relaxed);
    }

    pub fn at(&self, now_us: u64) -> Instant {
        self.base + Duration::from_micros(now_us)
    }
}

impl SleepProvider for FastClock {
    type SleepFuture = futures::future::Pending<()>;

    fn sleep(&self, _duration: Duration) -> Self::SleepFuture {
        futures::future::pending()
    }

    fn now(&self) -> Instant {
        self.base + Duration::from_micros(self.now_us.load(Ordering::Relaxed))
    }
}

impl CoarseTimeProvider for FastClock {
    fn now_coarse(&self) -> CoarseInstant {
        RealCoarseTimeProvider::new().now_coarse()
    }
}

pub struct ArtiCc {
    clock: FastClock,
    time: DynTimeProvider,
    inner: CongestionControl,
}

impl ArtiCc {
    pub fn new(params: &CongestionControlParams, clock: &FastClock) -> Self {
        Self {
            clock: clock.clone(),
            time: DynTimeProvider::new(clock.clone()),
            inner: CongestionControl::new(params),
        }
    }

    pub fn can_send(&self) -> bool {
        self.inner.can_send()
    }

    pub fn data_sent(&mut self, tag: &SendmeTag, now_us: u64) -> bool {
        self.clock.set_us(now_us);
        self.inner.note_data_sent(&self.time, tag).unwrap();
        self.inner.is_next_cell_sendme()
    }

    pub fn data_received(&mut self) -> bool {
        let due = self.inner.note_data_received().unwrap();
        if due {
            self.inner.note_sendme_sent().unwrap();
        }
        due
    }

    pub fn sendme_received(&mut self, tag: SendmeTag, blocked: bool, now_us: u64) -> bool {
        self.clock.set_us(now_us);
        let signals = CongestionSignals::new(blocked, 0);
        self.inner
            .note_sendme_received(&self.time, tag, signals)
            .is_ok()
    }

    pub fn send_window(&self) -> u32 {
        self.inner.send_window()
    }
}

pub struct ArtiRtt {
    clock: FastClock,
    rtt: RoundtripTimeEstimator,
    cwnd: CongestionWindow,
    state: State,
}

impl ArtiRtt {
    pub fn new(params: &CongestionControlParams, clock: &FastClock) -> Self {
        let cwnd = CongestionControl::new(params).cwnd().unwrap();
        Self {
            clock: clock.clone(),
            rtt: RoundtripTimeEstimator::new(params.rtt_params()),
            cwnd,
            state: State::Steady,
        }
    }

    pub fn sample(&mut self, sent_us: u64, now_us: u64) -> Option<u64> {
        self.rtt.expect_sendme(self.clock.at(sent_us));
        self.rtt
            .update(self.clock.at(now_us), &self.state, &self.cwnd)
            .unwrap();
        self.rtt
            .ewma_rtt()
            .map(|d| u64::try_from(d.as_micros()).unwrap())
    }
}

pub fn arti_params(
    netstatus: &tor_netdoc::doc::netstatus::NetParams,
) -> crate::circmgr::CircParameters {
    let net = tor_netdir::params::NetParameters::from_netstatus(netstatus);
    crate::circmgr::exit_circparams_from_netparams(&net).unwrap()
}
