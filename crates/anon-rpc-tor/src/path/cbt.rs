use alloc::collections::{BTreeMap, VecDeque};

use crate::path::fixed::{self, RESULT_FRACTION_BITS};
use crate::path::params::{CbtParams, NetParams};

pub const TIME_HISTORY_LEN: usize = 1_000;
pub(crate) const BUCKET_WIDTH_MS: u32 = 10;
pub const SIGNIFICANT_HOP: u8 = 2;
pub(crate) const FALLBACK_MS: u64 = 60_000;
pub const FALLBACK_MS_MAX: u64 = 7_200_000;
const SUCCESS_HISTORY_MAX: usize = 1_000;
const ACTION_LEN_MAX: u8 = 64;
const ONE_WAY_LEN_MAX: u8 = 128;
const PERCENT: u64 = 100;
const XM_MODES_MAX: usize = 20;

const _: () = assert!(FALLBACK_MS <= FALLBACK_MS_MAX);
const _: () = assert!(TIME_HISTORY_LEN <= u16::MAX as usize);
const _: () = assert!(SIGNIFICANT_HOP < ACTION_LEN_MAX);
const _: () = assert!(ACTION_LEN_MAX <= ONE_WAY_LEN_MAX);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    BuildCircuit { length: u8 },
    ExtendCircuit { initial: u8, last: u8 },
    RoundTrip { length: u8 },
    OneWay { length: u8 },
}

fn build_scale(length: u8) -> u64 {
    let length = u64::from(length);
    length * (length + 1) / 2
}

impl Action {
    pub fn timeout_scale(self) -> u64 {
        match self {
            Self::BuildCircuit { length } => build_scale(length.clamp(3, ACTION_LEN_MAX)) * 2,
            Self::ExtendCircuit { initial, last } => {
                let initial = initial.min(ACTION_LEN_MAX);
                let last = last.clamp(initial, ACTION_LEN_MAX);
                (build_scale(last) - build_scale(initial)) * 2
            }
            Self::RoundTrip { length } => u64::from(length.min(ACTION_LEN_MAX)) * 2,
            Self::OneWay { length } => u64::from(length.min(ONE_WAY_LEN_MAX)),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Timeouts {
    pub close_ms: u64,
    pub abandon_ms: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cbt {
    times: VecDeque<u32>,
    histogram: BTreeMap<u32, u16>,
    successes: VecDeque<bool>,
    success_len: usize,
    cached: Option<(u128, u128)>,
    fallback_q32: (u128, u128),
    quantile_ln_ratios: (u128, u128),
    params: CbtParams,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CbtError {
    TooManyTimes,
}

fn bucket_center(time_ms: u32) -> u32 {
    (time_ms / BUCKET_WIDTH_MS) * BUCKET_WIDTH_MS + BUCKET_WIDTH_MS / 2
}

fn q32(ms: u64) -> u128 {
    u128::from(ms) << RESULT_FRACTION_BITS
}

fn saturate_ms(ms: u64) -> u32 {
    u32::try_from(ms).unwrap_or(u32::MAX)
}

impl Default for Cbt {
    fn default() -> Self {
        let params = NetParams::default().cbt;
        Self {
            times: VecDeque::new(),
            histogram: BTreeMap::new(),
            successes: VecDeque::new(),
            success_len: usize::try_from(params.success_count).unwrap_or(0),
            cached: None,
            fallback_q32: (q32(FALLBACK_MS), q32(FALLBACK_MS)),
            quantile_ln_ratios: quantile_ln_ratios(&params),
            params,
        }
    }
}

impl Cbt {
    pub fn from_times(times: &[u32]) -> Result<Self, CbtError> {
        if times.len() > TIME_HISTORY_LEN {
            return Err(CbtError::TooManyTimes);
        }
        let mut cbt = Self::default();
        for &time_ms in times {
            cbt.add_time(time_ms);
        }
        Ok(cbt)
    }

    pub fn times(&self) -> impl Iterator<Item = u32> + '_ {
        self.times.iter().copied()
    }

    pub fn update_params(&mut self, params: &CbtParams) {
        self.params = *params;
        self.quantile_ln_ratios = quantile_ln_ratios(params);
        self.success_len = usize::try_from(params.success_count)
            .unwrap_or(SUCCESS_HISTORY_MAX)
            .min(SUCCESS_HISTORY_MAX);
        // Bound: runs at most SUCCESS_HISTORY_MAX times; each pass removes one entry.
        while self.successes.len() > self.success_len {
            self.successes.pop_front();
        }
    }

    fn add_time(&mut self, time_ms: u32) {
        if self.times.len() >= TIME_HISTORY_LEN
            && let Some(removed) = self.times.pop_front()
        {
            let center = bucket_center(removed);
            if let Some(count) = self.histogram.get_mut(&center) {
                *count -= 1;
                if *count == 0 {
                    self.histogram.remove(&center);
                }
            }
        }
        self.times.push_back(time_ms);
        *self.histogram.entry(bucket_center(time_ms)).or_insert(0) += 1;
        assert!(self.times.len() <= TIME_HISTORY_LEN);
    }

    fn add_success(&mut self, succeeded: bool) {
        if self.success_len == 0 {
            return;
        }
        if self.successes.len() >= self.success_len {
            self.successes.pop_front();
        }
        self.successes.push_back(succeeded);
    }

    pub fn note_hop_completed(&mut self, hop: u8, delay_ms: u64, is_last: bool) {
        if hop == SIGNIFICANT_HOP {
            self.add_time(saturate_ms(delay_ms));
            self.cached = None;
        }
        if is_last {
            self.add_success(true);
        }
    }

    pub fn note_circ_timeout(
        &mut self,
        hop: u8,
        delay_ms: u64,
        since_incoming_ms: Option<u64>,
    ) -> bool {
        let recent_activity = since_incoming_ms.is_none_or(|since_ms| since_ms < delay_ms);
        if hop == 0 || !recent_activity {
            return false;
        }
        self.add_success(false);
        let recent_timeouts = self.successes.iter().filter(|ok| !**ok).count();
        let mut timeouts_max = usize::try_from(self.params.timeouts_max).unwrap_or(usize::MAX);
        if sim_canary!("client-cbt-resets-early") {
            timeouts_max /= 2;
        }
        if recent_timeouts <= timeouts_max || sim_canary!("client-cbt-never-resets") {
            return false;
        }
        let base = self.base_q32();
        self.times.clear();
        self.histogram.clear();
        self.successes.clear();
        self.cached = None;
        if base.0 >= self.fallback_q32.0 {
            let cap = q32(FALLBACK_MS_MAX);
            self.fallback_q32.0 = self.fallback_q32.0.saturating_mul(2).min(cap);
            self.fallback_q32.1 = self.fallback_q32.1.saturating_mul(2).min(cap);
        }
        true
    }

    pub fn learning(&self) -> bool {
        !self.params.learning_disabled && self.times.len() < self.observations_min()
    }

    fn observations_min(&self) -> usize {
        usize::try_from(self.params.circs_min).unwrap_or(usize::MAX)
    }

    pub fn timeouts(&mut self, action: Action) -> Timeouts {
        if self.params.learning_disabled {
            let timeout_ms = u64::from(self.params.timeout_ms_initial);
            return Timeouts {
                close_ms: timeout_ms,
                abandon_ms: timeout_ms,
            };
        }
        let (close, abandon) = self.base_q32();
        let reference = Action::BuildCircuit {
            length: SIGNIFICANT_HOP + 1,
        }
        .timeout_scale();
        let scale = action.timeout_scale();
        Timeouts {
            close_ms: scaled_ms(close, scale, reference),
            abandon_ms: scaled_ms(abandon, scale, reference),
        }
    }

    pub fn timeout_ms_current(&mut self) -> u32 {
        saturate_ms(scaled_ms(self.base_q32().0, 1, 1))
    }

    fn base_q32(&mut self) -> (u128, u128) {
        if let Some(cached) = self.cached {
            return cached;
        }
        if self.times.len() < self.observations_min() {
            return self.fallback_q32;
        }
        let Some((xm, inv_alpha_log2)) = self.pareto_estimate() else {
            return self.fallback_q32;
        };
        let close = quantile(xm, inv_alpha_log2, self.quantile_ln_ratios.0);
        let abandon = quantile(xm, inv_alpha_log2, self.quantile_ln_ratios.1).max(close);
        let floor = q32(u64::from(self.params.timeout_ms_min));
        let base = (close.max(floor), abandon.max(floor));
        self.cached = Some(base);
        base
    }

    fn estimate_xm(&self) -> Option<u64> {
        let modes = usize::try_from(self.params.xm_modes)
            .unwrap_or(0)
            .min(XM_MODES_MAX);
        let mut top = [(0u16, 0u32); XM_MODES_MAX];
        let mut filled = 0usize;
        for (&center, &count) in &self.histogram {
            let ranked = top.get(..filled).unwrap_or(&[]);
            let position = ranked
                .iter()
                .position(|(n, _)| *n < count)
                .unwrap_or(filled);
            if position >= modes {
                continue;
            }
            top.copy_within(position..modes - 1, position + 1);
            if let Some(slot) = top.get_mut(position) {
                *slot = (count, center);
            }
            filled = (filled + 1).min(modes);
        }
        let top = top.get(..filled).unwrap_or(&[]);
        let observations: u64 = top.iter().map(|(n, _)| u64::from(*n)).sum();
        let weighted: u64 = top.iter().map(|(n, c)| u64::from(*n) * u64::from(*c)).sum();
        weighted.checked_div(observations)
    }

    fn pareto_estimate(&self) -> Option<(u64, u128)> {
        let xm = self.estimate_xm()?;
        let n = u128::try_from(self.times.len()).ok()?;
        let floor_ms = u32::try_from(xm).ok()?;
        let (front, back) = self.times.as_slices();
        let log_product = fixed::log2_product(
            floored_pairs(front, floor_ms).chain(floored_pairs(back, floor_ms)),
        );
        let sum = log_product.saturating_sub(n * fixed::log2(xm));
        Some((xm, sum.checked_div(n)?))
    }
}

fn floored_pairs(times_ms: &[u32], floor_ms: u32) -> impl Iterator<Item = u64> + '_ {
    times_ms.chunks(2).map(move |pair| {
        pair.iter()
            .map(|t| u64::from((*t).max(floor_ms)))
            .product::<u64>()
    })
}

fn quantile_ln_ratio(pct: u32) -> u128 {
    let pct = u64::from(pct.min(99));
    fixed::ln_ratio(PERCENT, PERCENT - pct)
}

fn quantile_ln_ratios(params: &CbtParams) -> (u128, u128) {
    (
        quantile_ln_ratio(params.timeout_quantile_pct),
        quantile_ln_ratio(params.abandon_quantile_pct),
    )
}

fn quantile(xm: u64, inv_alpha_log2: u128, ln_ratio: u128) -> u128 {
    let exponent = fixed::mul(inv_alpha_log2, ln_ratio);
    exponent.map_or(u128::MAX, |exponent| fixed::exp2_scaled(xm, exponent))
}

fn scaled_ms(value_q32: u128, scale: u64, reference: u64) -> u64 {
    assert!(reference > 0);
    let mask = (1u128 << RESULT_FRACTION_BITS) - 1;
    let whole = (value_q32 >> RESULT_FRACTION_BITS).saturating_mul(u128::from(scale));
    let fraction = ((value_q32 & mask) * u128::from(scale)) >> RESULT_FRACTION_BITS;
    let ms = whole.saturating_add(fraction) / u128::from(reference);
    u64::try_from(ms).unwrap_or(u64::MAX)
}
