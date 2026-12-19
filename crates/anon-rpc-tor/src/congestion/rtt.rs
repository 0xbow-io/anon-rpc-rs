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
    last_us: Option<u64>,
    ewma_us: Option<u64>,
    min_us: Option<u64>,
    max_us: Option<u64>,
    clock_stalled: bool,
}

fn scaled(value_us: u64) -> u128 {
    u128::from(value_us) * u128::from(DELTA_DISCREPANCY_RATIO_MAX)
}

impl Rtt {
    pub fn new(params: &CircuitParams) -> Self {
        Self {
            params: params.rtt(),
            last_us: None,
            ewma_us: None,
            min_us: None,
            max_us: None,
            clock_stalled: false,
        }
    }

    pub fn is_ready(&self) -> bool {
        !self.clock_stalled && self.last_us.is_some()
    }

    pub fn clock_stalled(&self) -> bool {
        self.clock_stalled
    }

    pub fn last_us(&self) -> Option<u64> {
        self.last_us
    }

    pub fn ewma_us(&self) -> Option<u64> {
        self.ewma_us
    }

    pub fn min_us(&self) -> Option<u64> {
        self.min_us
    }

    pub fn max_us(&self) -> Option<u64> {
        self.max_us
    }

    fn is_clock_stalled(&mut self, raw_us: u64, in_slow_start: bool) -> bool {
        if raw_us == 0 {
            self.clock_stalled = true;
            return true;
        }
        let Some(ewma_us) = self.ewma_us.filter(|_| !in_slow_start) else {
            return false;
        };
        if u128::from(raw_us) > scaled(ewma_us) {
            true
        } else if u128::from(ewma_us) > scaled(raw_us) {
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
        self.max_us = self.max_us.max(Some(raw_us));
        self.last_us = Some(raw_us);
        let n = u128::from(self.ewma_n(in_slow_start, cwnd));
        let ewma_us = match self.ewma_us {
            None => raw_us,
            Some(previous_us) => {
                let sum = u128::from(raw_us) * 2 + (n - 1) * u128::from(previous_us);
                u64::try_from(sum / (n + 1)).unwrap_or(u64::MAX)
            }
        };
        self.ewma_us = Some(ewma_us);
        let Some(min_us) = self.min_us else {
            self.min_us = Some(ewma_us);
            return ClockStall::NotDetected;
        };
        if cwnd.get() == cwnd.min_cells() && !in_slow_start {
            let high = u128::from(ewma_us.max(min_us));
            let low = u128::from(ewma_us.min(min_us));
            let pct = u128::from(self.params.reset_pct);
            let reset = pct * high / u128::from(PERCENT)
                + u128::from(PERCENT).saturating_sub(pct) * low / u128::from(PERCENT);
            self.min_us = Some(u64::try_from(reset).unwrap_or(u64::MAX));
        } else if ewma_us < min_us {
            self.min_us = Some(ewma_us);
        }
        ClockStall::NotDetected
    }
}
