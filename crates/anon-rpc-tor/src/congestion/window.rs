use super::params::{CircuitParams, CwndParams};

const PERCENT: u64 = 100;
const ROUND_HALF_PERCENT: u64 = 50;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cwnd {
    params: CwndParams,
    value_cells: u32,
    full: bool,
}

pub(crate) fn narrow(value: u64) -> u32 {
    u32::try_from(value).unwrap_or(u32::MAX)
}

impl Cwnd {
    pub fn new(params: &CircuitParams) -> Self {
        let params = params.cwnd();
        assert!(params.sendme_inc_cells > 0);
        assert!(params.inc_rate > 0);
        Self {
            params,
            value_cells: params.init_cells,
            full: false,
        }
    }

    pub fn get(&self) -> u32 {
        self.value_cells
    }

    pub fn set(&mut self, value_cells: u32) {
        self.value_cells = value_cells;
    }

    pub(crate) fn min_cells(&self) -> u32 {
        self.params.min_cells
    }

    pub fn is_full(&self) -> bool {
        self.full
    }

    pub fn sendme_inc_cells(&self) -> u32 {
        u32::from(self.params.sendme_inc_cells)
    }

    pub(crate) fn inc_cells(&self) -> u32 {
        self.params.inc_cells
    }

    pub(crate) fn inc_rate(&self) -> u32 {
        self.params.inc_rate
    }

    pub(crate) fn increase(&mut self) {
        self.value_cells = self
            .value_cells
            .saturating_add(self.params.inc_cells)
            .min(self.params.max_cells);
    }

    pub(crate) fn decrease(&mut self) {
        self.value_cells = self
            .value_cells
            .saturating_sub(self.params.inc_cells)
            .max(self.params.min_cells);
    }

    pub(crate) fn reset_full(&mut self) {
        self.full = false;
    }

    pub fn update_rate(&self, in_slow_start: bool) -> u32 {
        if in_slow_start {
            return 1;
        }
        let step = u64::from(self.params.inc_rate) * u64::from(self.sendme_inc_cells());
        narrow((u64::from(self.value_cells) + step / 2) / step)
    }

    pub(crate) fn sendme_per_cwnd(&self) -> u32 {
        let inc = u64::from(self.sendme_inc_cells());
        narrow((u64::from(self.value_cells) + inc / 2) / inc)
    }

    pub(crate) fn rfc3742_ss_inc(&mut self, ss_cap_cells: u32) -> u32 {
        let sendme_inc = u64::from(self.sendme_inc_cells());
        let cwnd = u64::from(self.value_cells);
        let inc = if self.value_cells <= ss_cap_cells {
            (u64::from(self.params.inc_pct_ss) * sendme_inc + ROUND_HALF_PERCENT) / PERCENT
        } else {
            ((sendme_inc * u64::from(ss_cap_cells) + cwnd) / (cwnd * 2)).max(1)
        };
        let inc = narrow(inc);
        self.value_cells = self.value_cells.saturating_add(inc);
        inc
    }

    pub(crate) fn eval_fullness(&mut self, inflight_cells: u32, full_gap: u32, full_min_pct: u32) {
        let inflight = u64::from(inflight_cells);
        let cwnd = u64::from(self.value_cells);
        if inflight + u64::from(self.sendme_inc_cells()) * u64::from(full_gap) >= cwnd {
            self.full = true;
        } else if PERCENT * inflight < u64::from(full_min_pct) * cwnd {
            self.full = false;
        }
    }
}
