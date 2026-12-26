use super::params::{Algorithm, CircuitParams, VegasParams};
use super::rtt::{ClockStall, Rtt};
use super::window::{Cwnd, narrow};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Signals {
    pub channel_blocked: bool,
    pub channel_outbound_cells: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Vegas {
    params: VegasParams,
    cwnd: Cwnd,
    in_slow_start: bool,
    bdp_cells: u32,
    cells_until_sendme: u32,
    sendmes_until_cwnd_update: u32,
    sendmes_per_cwnd: u32,
    inflight_cells: u32,
    blocked_on_channel: bool,
}

impl Vegas {
    pub fn new(params: &CircuitParams) -> Option<Self> {
        let Algorithm::Vegas(vegas) = params.algorithm() else {
            return None;
        };
        let cwnd = Cwnd::new(params);
        Some(Self {
            params: vegas,
            cwnd,
            in_slow_start: true,
            bdp_cells: 0,
            cells_until_sendme: cwnd.sendme_inc_cells(),
            sendmes_until_cwnd_update: cwnd.update_rate(true),
            sendmes_per_cwnd: 0,
            inflight_cells: 0,
            blocked_on_channel: false,
        })
    }

    pub fn cwnd(&self) -> &Cwnd {
        &self.cwnd
    }

    pub fn in_slow_start(&self) -> bool {
        self.in_slow_start
    }

    pub fn inflight_cells(&self) -> u32 {
        self.inflight_cells
    }

    pub fn blocked_on_channel(&self) -> bool {
        self.blocked_on_channel
    }

    pub fn set_inflight_cells(&mut self, inflight_cells: u32) {
        self.inflight_cells = inflight_cells;
    }

    pub fn set_blocked_on_channel(&mut self, blocked: bool) {
        self.blocked_on_channel = blocked;
    }

    pub(crate) fn can_send(&self) -> bool {
        self.inflight_cells < self.cwnd.get() || sim_canary!("client-ignores-cwnd")
    }

    pub(crate) fn is_next_cell_sendme(&self) -> bool {
        self.inflight_cells
            .is_multiple_of(self.cwnd.sendme_inc_cells())
    }

    pub(crate) fn data_sent(&mut self) {
        self.inflight_cells = self.inflight_cells.saturating_add(1);
    }

    pub(crate) fn data_received(&mut self) -> bool {
        assert!(self.cells_until_sendme > 0);
        self.cells_until_sendme -= 1;
        if self.cells_until_sendme > 0 {
            return false;
        }
        self.cells_until_sendme = self.cwnd.sendme_inc_cells();
        true
    }

    fn update_bdp(&mut self, rtt: &Rtt, signals: Signals) {
        let cwnd = self.cwnd.get();
        self.bdp_cells = if rtt.clock_stalled() {
            if signals.channel_blocked {
                cwnd.saturating_sub(signals.channel_outbound_cells)
                    .max(self.cwnd.cells_min())
            } else {
                cwnd
            }
        } else {
            let us_min = rtt.us_min().and_then(|v| u32::try_from(v).ok());
            let ewma_us = rtt.us_ewma().and_then(|v| u32::try_from(v).ok());
            cwnd.saturating_mul(us_min.unwrap_or(u32::MAX))
                .saturating_div(ewma_us.unwrap_or(u32::MAX).max(1))
        };
    }

    fn note_channel(&mut self, rtt: &Rtt, signals: Signals) {
        if rtt.is_ready() && signals.channel_blocked != self.blocked_on_channel {
            self.sendmes_until_cwnd_update = 0;
        }
        self.blocked_on_channel = signals.channel_blocked;
    }

    fn release_acked(&mut self) {
        self.inflight_cells = self
            .inflight_cells
            .saturating_sub(self.cwnd.sendme_inc_cells());
    }

    pub fn sendme_received(&mut self, rtt: &Rtt, signals: Signals, stall: ClockStall) {
        self.sendmes_until_cwnd_update = self.sendmes_until_cwnd_update.saturating_sub(1);
        self.sendmes_per_cwnd = self.sendmes_per_cwnd.saturating_sub(1);
        if stall == ClockStall::Detected {
            self.release_acked();
            return;
        }
        self.update_bdp(rtt, signals);
        self.note_channel(rtt, signals);
        if !rtt.is_ready() && !self.blocked_on_channel {
            assert!(self.inflight_cells >= self.cwnd.sendme_inc_cells());
            self.release_acked();
            return;
        }
        let queue_use_cells = self.cwnd.get().saturating_sub(self.bdp_cells);
        self.cwnd.eval_fullness(
            self.inflight_cells,
            self.params.full_gap,
            self.params.full_pct_min,
        );
        if self.in_slow_start {
            self.slow_start_step(queue_use_cells);
        } else if self.sendmes_until_cwnd_update == 0 {
            self.steady_step(queue_use_cells);
        }
        self.reset_counters();
        self.release_acked();
    }

    fn slow_start_step(&mut self, queue_use_cells: u32) {
        if queue_use_cells < self.params.gamma_cells && !self.blocked_on_channel {
            if self.cwnd.is_full() {
                let inc = self.cwnd.rfc3742_ss_inc(self.params.ss_cap_cells);
                let ss_growth = u64::from(inc) * u64::from(self.cwnd.sendme_per_cwnd());
                let steady_growth =
                    u64::from(self.cwnd.inc_cells()) * u64::from(self.cwnd.inc_rate());
                if ss_growth <= steady_growth {
                    self.in_slow_start = false;
                }
            }
        } else {
            self.cwnd
                .set(self.bdp_cells.saturating_add(self.params.gamma_cells));
            self.in_slow_start = false;
        }
        if self.cwnd.get() >= self.params.ss_cwnd_cells_max {
            self.cwnd.set(self.params.ss_cwnd_cells_max);
            self.in_slow_start = false;
        }
    }

    fn steady_step(&mut self, queue_use_cells: u32) {
        if queue_use_cells > self.params.delta_cells {
            let target = u64::from(self.bdp_cells) + u64::from(self.params.delta_cells);
            let target = target.checked_sub(u64::from(self.cwnd.inc_cells()));
            self.cwnd.set(target.map_or(self.cwnd.cells_min(), narrow));
        } else if queue_use_cells > self.params.beta_cells || self.blocked_on_channel {
            self.cwnd.decrease();
        } else if self.cwnd.is_full() && queue_use_cells < self.params.alpha_cells {
            self.cwnd.increase();
        }
    }

    fn reset_counters(&mut self) {
        if self.sendmes_until_cwnd_update == 0 {
            self.sendmes_until_cwnd_update = self.cwnd.update_rate(self.in_slow_start);
        }
        if self.sendmes_per_cwnd == 0 {
            self.sendmes_per_cwnd = self.cwnd.sendme_per_cwnd();
        }
        let reset = if self.params.full_per_cwnd != 0 {
            period_ended(self.sendmes_per_cwnd, self.cwnd.sendme_per_cwnd())
        } else {
            period_ended(
                self.sendmes_until_cwnd_update,
                self.cwnd.update_rate(self.in_slow_start),
            )
        };
        if reset {
            self.cwnd.reset_full();
        }
    }
}

fn period_ended(counter: u32, period: u32) -> bool {
    counter == period
}
