use super::params::{CircuitParams, RttParams};
use super::window::Cwnd;

pub const DELTA_DISCREPANCY_RATIO_MAX: u64 = 5000;
const EWMA_N_MIN: u64 = 2;
const PERCENT: u64 = 100;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClockStall {
    Detected,
    NotDetected,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rtt {
    params: RttParams,
    us_last: Option<u64>,
    us_ewma: Option<u64>,
    us_min: Option<u64>,
    us_max: Option<u64>,
    clock_stalled: bool,
}

fn scaled(value_us: u64) -> u128 {
    u128::from(value_us) * u128::from(DELTA_DISCREPANCY_RATIO_MAX)
}

impl Rtt {
    pub fn new(params: &CircuitParams) -> Self {
        Self {
            params: params.rtt(),
            us_last: None,
            us_ewma: None,
            us_min: None,
            us_max: None,
            clock_stalled: false,
        }
    }

    pub fn is_ready(&self) -> bool {
        !self.clock_stalled && self.us_last.is_some()
    }

    pub fn clock_stalled(&self) -> bool {
        self.clock_stalled
    }

    pub fn us_last(&self) -> Option<u64> {
        self.us_last
    }

    pub fn us_ewma(&self) -> Option<u64> {
        self.us_ewma
    }

    pub fn us_min(&self) -> Option<u64> {
        self.us_min
    }

    pub fn us_max(&self) -> Option<u64> {
        self.us_max
    }

    fn is_clock_stalled(&mut self, raw_us: u64, in_slow_start: bool) -> bool {
        if raw_us == 0 {
            self.clock_stalled = true;
            return true;
        }
        let Some(us_ewma) = self.us_ewma.filter(|_| !in_slow_start) else {
            return false;
        };
        if u128::from(raw_us) > scaled(us_ewma) {
            true
        } else if u128::from(us_ewma) > scaled(raw_us) {
            self.clock_stalled
        } else {
            self.clock_stalled = false;
            false
        }
    }

    fn ewma_n(&self, in_slow_start: bool, cwnd: &Cwnd) -> u64 {
        let n = if in_slow_start {
            u64::from(self.params.ewma_ss_max)
        } else {
            let rate = u64::from(cwnd.update_rate(false));
            (rate * u64::from(self.params.ewma_cwnd_pct) / PERCENT)
                .min(u64::from(self.params.ewma_max))
        };
        n.max(EWMA_N_MIN)
    }

    pub fn update(
        &mut self,
        sent_us: u64,
        now_us: u64,
        in_slow_start: bool,
        cwnd: &Cwnd,
    ) -> ClockStall {
        let raw_us = now_us.saturating_sub(sent_us);
        if self.is_clock_stalled(raw_us, in_slow_start) {
            return ClockStall::Detected;
        }
        self.us_max = self.us_max.max(Some(raw_us));
        self.us_last = Some(raw_us);
        let n = u128::from(self.ewma_n(in_slow_start, cwnd));
        let us_ewma = match self.us_ewma {
            None => raw_us,
            Some(previous_us) => {
                let sum = u128::from(raw_us) * 2 + (n - 1) * u128::from(previous_us);
                u64::try_from(sum / (n + 1)).unwrap_or(u64::MAX)
            }
        };
        self.us_ewma = Some(us_ewma);
        let Some(us_min) = self.us_min else {
            self.us_min = Some(us_ewma);
            return ClockStall::NotDetected;
        };
        if cwnd.get() == cwnd.cells_min() && !in_slow_start {
            let high = u128::from(us_ewma.max(us_min));
            let low = u128::from(us_ewma.min(us_min));
            let pct = u128::from(self.params.reset_pct);
            let reset = pct * high / u128::from(PERCENT)
                + u128::from(PERCENT).saturating_sub(pct) * low / u128::from(PERCENT);
            self.us_min = Some(u64::try_from(reset).unwrap_or(u64::MAX));
        } else if us_ewma < us_min {
            self.us_min = Some(us_ewma);
        }
        ClockStall::NotDetected
    }
}
