use std::collections::{BTreeMap, VecDeque};
use std::time::Duration;

use anon_rpc_tor::path::params::CbtParams;

const TIME_HISTORY_LEN: usize = 1000;
const BUCKET_WIDTH_MSEC: u32 = 10;
const MAX_FALLBACK_TIMEOUT: Duration = Duration::from_secs(7200);

pub struct Params {
    use_estimates: bool,
    min_observations: u16,
    significant_hop: u8,
    timeout_quantile: f64,
    abandon_quantile: f64,
    default_thresholds: (Duration, Duration),
    n_modes_for_xm: usize,
    success_history_len: usize,
    reset_after_timeouts: usize,
    min_timeout: Duration,
}

impl Params {
    pub fn from_ours(p: &CbtParams) -> Self {
        let timeout = Duration::from_millis(u64::from(p.initial_timeout_ms));
        #[expect(
            clippy::cast_possible_truncation,
            reason = "Arti truncates cbtmincircs to u16 the same way"
        )]
        let min_observations = p.circs_min as u16;
        Params {
            use_estimates: !p.learning_disabled,
            min_observations,
            significant_hop: 2,
            timeout_quantile: f64::from(p.timeout_quantile_pct) / 100.0,
            abandon_quantile: f64::from(p.abandon_quantile_pct) / 100.0,
            default_thresholds: (timeout, timeout),
            n_modes_for_xm: p.xm_modes as usize,
            success_history_len: p.success_count as usize,
            reset_after_timeouts: p.timeouts_max as usize,
            min_timeout: Duration::from_millis(u64::from(p.timeout_ms_min)),
        }
    }
}

struct Bounded<T> {
    inner: VecDeque<T>,
    limit: usize,
}

impl<T> Bounded<T> {
    fn push_back(&mut self, item: T) -> Option<T> {
        if self.limit == 0 {
            return None;
        }
        let removed = if self.inner.len() == self.limit {
            self.inner.pop_front()
        } else {
            None
        };
        self.inner.push_back(item);
        removed
    }

    fn set_max_len(&mut self, new_limit: usize) {
        if new_limit < self.limit {
            let n = self.inner.len().saturating_sub(new_limit);
            self.inner.drain(0..n);
        }
        self.limit = new_limit;
    }
}

pub struct Oracle {
    times: Bounded<u32>,
    histogram: BTreeMap<u32, u16>,
    successes: Bounded<bool>,
    timeouts: Option<(Duration, Duration)>,
    fallback: (Duration, Duration),
    p: Params,
}

pub enum Base {
    Ok((Duration, Duration)),
    OutOfRange,
}

fn bucket_center(time: u32) -> u32 {
    (time / BUCKET_WIDTH_MSEC) * BUCKET_WIDTH_MSEC + BUCKET_WIDTH_MSEC / 2
}

impl Oracle {
    pub fn new(p: &CbtParams) -> Self {
        let defaults = Params::from_ours(&anon_rpc_tor::path::params::NetParams::default().cbt);
        let mut oracle = Oracle {
            times: Bounded {
                inner: VecDeque::new(),
                limit: TIME_HISTORY_LEN,
            },
            histogram: BTreeMap::new(),
            successes: Bounded {
                inner: VecDeque::new(),
                limit: 20,
            },
            timeouts: None,
            fallback: defaults.default_thresholds,
            p: defaults,
        };
        oracle.update_params(p);
        oracle
    }

    pub fn update_params(&mut self, p: &CbtParams) {
        self.p = Params::from_ours(p);
        self.successes.set_max_len(self.p.success_history_len);
    }

    fn add_time(&mut self, time: u32) {
        if let Some(removed) = self.times.push_back(time) {
            let center = bucket_center(removed);
            match self.histogram.get(&center).copied() {
                None => {}
                Some(n) if n <= 1 => {
                    self.histogram.remove(&center);
                }
                Some(_) => *self.histogram.get_mut(&center).expect("present") -= 1,
            }
        }
        *self.histogram.entry(bucket_center(time)).or_insert(0) += 1;
    }

    pub fn note_hop_completed(&mut self, hop: u8, delay: Duration, is_last: bool) {
        if hop == self.p.significant_hop {
            let time = u32::try_from(delay.as_millis()).unwrap_or(u32::MAX);
            self.add_time(time);
            self.timeouts.take();
        }
        if is_last {
            self.successes.push_back(true);
        }
    }

    pub fn note_circ_timeout(
        &mut self,
        hop: u8,
        delay: Duration,
        last_traffic: Option<Duration>,
    ) -> bool {
        let recent = last_traffic.is_none_or(|t| t < delay);
        if hop > 0 && recent {
            self.successes.push_back(false);
            let n_timeouts = self.successes.inner.iter().filter(|x| !**x).count();
            if n_timeouts > self.p.reset_after_timeouts {
                let Base::Ok(base) = self.base_timeouts() else {
                    return false;
                };
                self.times.inner.clear();
                self.histogram.clear();
                self.successes.inner.clear();
                self.timeouts.take();
                if base.0 >= self.fallback.0 {
                    self.fallback.0 = (self.fallback.0 * 2).min(MAX_FALLBACK_TIMEOUT);
                    self.fallback.1 = (self.fallback.1 * 2).min(MAX_FALLBACK_TIMEOUT);
                }
            }
        }
        true
    }

    fn estimate_xm(&self) -> Option<u32> {
        let mut bins: Vec<(std::cmp::Reverse<u16>, u32)> = self
            .histogram
            .iter()
            .map(|(c, n)| (std::cmp::Reverse(*n), *c))
            .collect();
        bins.sort();
        bins.truncate(self.p.n_modes_for_xm);
        let n_observations: u16 = bins.iter().map(|(n, _)| n.0).sum();
        let total: u64 = bins
            .iter()
            .map(|(n, d)| u64::from(d * u32::from(n.0)))
            .sum();
        if n_observations == 0 {
            None
        } else {
            u32::try_from(total / u64::from(n_observations)).ok()
        }
    }

    pub fn pareto(&self) -> Option<(f64, f64)> {
        let xm = self.estimate_xm()?;
        let n = f64::from(u32::try_from(self.times.inner.len()).ok()?);
        let sum_log: f64 = self
            .times
            .inner
            .iter()
            .map(|m| f64::from((*m).max(xm)).ln())
            .sum();
        let sum_log_xm = n * f64::from(xm).ln();
        let inv_alpha = (sum_log - sum_log_xm) / n;
        Some((f64::from(xm), inv_alpha))
    }

    pub fn quantiles_ms(&self) -> Option<(f64, f64)> {
        let (x_m, inv_alpha) = self.pareto()?;
        let quantile = |q: f64| x_m / ((1.0 - q.clamp(0.0, 1.0)).powf(inv_alpha));
        let close = quantile(self.p.timeout_quantile);
        Some((close, quantile(self.p.abandon_quantile).max(close)))
    }

    pub fn base_timeouts(&mut self) -> Base {
        if let Some(x) = self.timeouts {
            return Base::Ok(x);
        }
        if self.times.inner.len() < usize::from(self.p.min_observations) {
            return Base::Ok(self.fallback);
        }
        let Some((close, abandon)) = self.quantiles_ms() else {
            return Base::Ok(self.fallback);
        };
        let (Ok(close), Ok(abandon)) = (
            Duration::try_from_secs_f64(close / 1000.0),
            Duration::try_from_secs_f64(abandon / 1000.0),
        ) else {
            return Base::OutOfRange;
        };
        let timeouts = (
            close.max(self.p.min_timeout),
            abandon.max(self.p.min_timeout),
        );
        self.timeouts = Some(timeouts);
        Base::Ok(timeouts)
    }

    pub fn timeouts(&mut self, scale: u64) -> Option<(Duration, Duration)> {
        if !self.p.use_estimates {
            return Some(self.p.default_thresholds);
        }
        let Base::Ok((t, a)) = self.base_timeouts() else {
            return None;
        };
        let multiplier = f64::from(u32::try_from(scale).ok()?) / 12.0;
        Some((mul(t, multiplier), mul(a, multiplier)))
    }

    pub fn learning(&self) -> bool {
        self.p.use_estimates && self.times.inner.len() < usize::from(self.p.min_observations)
    }
}

fn mul(d: Duration, mul: f64) -> Duration {
    let secs = d.as_secs_f64() * mul;
    match Duration::try_from_secs_f64(secs) {
        Ok(product) => product,
        Err(_) if secs > 0.0 => Duration::MAX,
        Err(_) => Duration::ZERO,
    }
}
