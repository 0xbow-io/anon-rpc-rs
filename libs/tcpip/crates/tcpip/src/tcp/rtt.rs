use super::{RTO_GRANULARITY_MS, RTO_INITIAL_MS, RTO_MAX_MS, RTO_MIN_MS};

#[derive(Debug, Clone, Copy)]
pub struct Rtt {
    pub srtt_ms: u64,
    pub rttvar_ms: u64,
    pub min_ms: u64,
    pub sampled: bool,
    rto_ms: u64,
    backoff: u8,
}

impl Default for Rtt {
    fn default() -> Rtt {
        Rtt {
            srtt_ms: 0,
            rttvar_ms: 0,
            min_ms: u64::MAX,
            sampled: false,
            rto_ms: RTO_INITIAL_MS,
            backoff: 0,
        }
    }
}

impl Rtt {
    pub fn sample(&mut self, rtt_ms: u64) {
        let rtt_ms = rtt_ms.max(1);
        self.min_ms = self.min_ms.min(rtt_ms);
        if self.sampled {
            let delta = self.srtt_ms.abs_diff(rtt_ms);
            self.rttvar_ms = (3 * self.rttvar_ms + delta).div_ceil(4);
            self.srtt_ms = (7 * self.srtt_ms + rtt_ms).div_ceil(8);
        } else {
            self.srtt_ms = rtt_ms;
            self.rttvar_ms = rtt_ms.div_ceil(2);
            self.sampled = true;
        }
        let base = self.srtt_ms + RTO_GRANULARITY_MS.max(4 * self.rttvar_ms);
        self.rto_ms = base.clamp(RTO_MIN_MS, RTO_MAX_MS);
        self.backoff = 0;
    }

    pub fn rto_ms(&self) -> u64 {
        if sim_canary!("rto-no-backoff") {
            return self.rto_ms;
        }
        let initial = if sim_canary!("rto-initial-one-second") && !self.sampled {
            RTO_MIN_MS
        } else {
            self.rto_ms
        };
        initial
            .checked_shl(u32::from(self.backoff))
            .unwrap_or(RTO_MAX_MS)
            .min(RTO_MAX_MS)
    }

    pub fn back_off(&mut self) {
        self.backoff = self.backoff.saturating_add(1).min(16);
    }

    pub fn clear_backoff(&mut self) {
        self.backoff = 0;
    }

    pub fn smoothed_ms(&self) -> u64 {
        if self.sampled {
            self.srtt_ms
        } else {
            RTO_INITIAL_MS
        }
    }
}
