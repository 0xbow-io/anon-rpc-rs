use crate::path::relay::{Flags, Relay};

pub(crate) const WEIGHT_PAIRS_MAX: usize = 64;
const WEIGHT_DEFAULT: i32 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WeightRole {
    Guard,
    Middle,
    Exit,
    BeginDir,
    HsIntro,
    HsRend,
    Unweighted,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BandwidthFn {
    Uniform,
    IncludeUnmeasured,
    MeasuredOnly,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct KindWeights {
    guard: u32,
    middle: u32,
    exit: u32,
    dir: u32,
}

impl KindWeights {
    fn scaled(self, factor: u32, scale: u32) -> Self {
        let scale = scale.max(1);
        Self {
            guard: self.guard.wrapping_mul(factor) / scale,
            middle: self.middle.wrapping_mul(factor) / scale,
            exit: self.exit.wrapping_mul(factor) / scale,
            dir: self.dir.wrapping_mul(factor) / scale,
        }
    }

    fn max(self) -> u32 {
        self.guard.max(self.middle).max(self.exit).max(self.dir)
    }

    fn for_role(self, role: WeightRole) -> u32 {
        match role {
            WeightRole::Guard => self.guard,
            WeightRole::Middle | WeightRole::HsIntro | WeightRole::HsRend => self.middle,
            WeightRole::Exit => self.exit,
            WeightRole::BeginDir => self.dir,
            WeightRole::Unweighted => 1,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WeightsError {
    TooManyPairs,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Weights {
    bandwidth_fn: BandwidthFn,
    shift: u32,
    kinds: [KindWeights; 8],
}

fn lookup(pairs: &[(&str, i32)], name: &str) -> u32 {
    if name == "---" {
        return 0;
    }
    let value = pairs
        .iter()
        .rev()
        .find(|(key, _)| *key == name)
        .map_or(WEIGHT_DEFAULT, |(_, value)| *value);
    u32::try_from(value).unwrap_or(0)
}

fn kind(pairs: &[(&str, i32)], names: [&str; 4]) -> KindWeights {
    let [guard, middle, exit, dir] = names;
    KindWeights {
        guard: lookup(pairs, guard),
        middle: lookup(pairs, middle),
        exit: lookup(pairs, exit),
        dir: lookup(pairs, dir),
    }
}

fn bits_upper(value: u64) -> u32 {
    64 - value.leading_zeros()
}

impl Weights {
    pub fn new(
        relays: &[Relay],
        bandwidth_weights: &[(&str, i32)],
        bw_weight_scale: u32,
    ) -> Result<Self, WeightsError> {
        if bandwidth_weights.len() > WEIGHT_PAIRS_MAX {
            return Err(WeightsError::TooManyPairs);
        }
        let bandwidth_fn = pick_bandwidth_fn(relays);
        let total: u64 = relays
            .iter()
            .map(|relay| u64::from(apply(bandwidth_fn, relay)))
            .sum();
        let pairs = bandwidth_weights;
        let none = kind(pairs, ["Wgm", "Wmm", "Wem", "Wbm"]);
        let guard = kind(pairs, ["Wgg", "Wmg", "Weg", "Wbg"]);
        let exit = kind(pairs, ["---", "Wme", "Wee", "Wbe"]);
        let both = kind(pairs, ["Wgd", "Wmd", "Wed", "Wbd"]);
        let kinds = [
            none,
            guard,
            exit,
            both,
            none.scaled(lookup(pairs, "Wmb"), bw_weight_scale),
            guard.scaled(lookup(pairs, "Wgb"), bw_weight_scale),
            exit.scaled(lookup(pairs, "Web"), bw_weight_scale),
            both.scaled(lookup(pairs, "Wdb"), bw_weight_scale),
        ];
        let weight_max = kinds.iter().map(|k| k.max()).max().unwrap_or(0);
        let shift = (bits_upper(total) + bits_upper(u64::from(weight_max))).saturating_sub(64);
        let weights = Self {
            bandwidth_fn,
            shift,
            kinds,
        };
        weights.assert_total_fits(relays);
        Ok(weights)
    }

    fn assert_total_fits(&self, relays: &[Relay]) {
        for role in [
            WeightRole::Guard,
            WeightRole::Middle,
            WeightRole::Exit,
            WeightRole::BeginDir,
            WeightRole::Unweighted,
        ] {
            let total = relays
                .iter()
                .try_fold(0u64, |sum, relay| sum.checked_add(self.weight(relay, role)));
            assert!(total.is_some());
        }
    }

    pub fn weight(&self, relay: &Relay, role: WeightRole) -> u64 {
        let index = usize::from(relay.flags.has(Flags::GUARD))
            | usize::from(relay.flags.has(Flags::EXIT)) << 1
            | usize::from(relay.flags.has(Flags::V2DIR)) << 2;
        let kind = self.kinds.get(index).copied().unwrap_or(KindWeights {
            guard: 0,
            middle: 0,
            exit: 0,
            dir: 0,
        });
        let product = u64::from(apply(self.bandwidth_fn, relay)) * u64::from(kind.for_role(role));
        product >> self.shift
    }
}

fn pick_bandwidth_fn(relays: &[Relay]) -> BandwidthFn {
    let has_measured = relays.iter().any(|r| r.bandwidth.measured);
    let has_nonzero = relays.iter().any(|r| r.bandwidth.value != 0);
    let has_nonzero_measured = relays
        .iter()
        .any(|r| r.bandwidth.measured && r.bandwidth.value != 0);
    if !has_nonzero {
        BandwidthFn::Uniform
    } else if !has_measured {
        BandwidthFn::IncludeUnmeasured
    } else if has_nonzero_measured {
        BandwidthFn::MeasuredOnly
    } else {
        BandwidthFn::Uniform
    }
}

fn apply(bandwidth_fn: BandwidthFn, relay: &Relay) -> u32 {
    match bandwidth_fn {
        BandwidthFn::Uniform => 1,
        BandwidthFn::IncludeUnmeasured => relay.bandwidth.value,
        BandwidthFn::MeasuredOnly if relay.bandwidth.measured => relay.bandwidth.value,
        BandwidthFn::MeasuredOnly => 0,
    }
}

const FRACTION_BITS: u32 = 32;
const PERCENT: u128 = 100;

#[derive(Clone, Copy, Default)]
struct RoleTotals {
    total_weight: u128,
    have_weight: u128,
    total_count: u128,
    have_count: u128,
}

impl RoleTotals {
    fn add(&mut self, weight: u64, have: bool) {
        self.total_weight += u128::from(weight);
        self.total_count += 1;
        if have {
            self.have_weight += u128::from(weight);
            self.have_count += 1;
        }
    }

    fn fraction(self) -> u128 {
        let (have, total) = if self.total_weight > 0 {
            (self.have_weight, self.total_weight)
        } else {
            (self.have_count, self.total_count)
        };
        if total == 0 {
            return 0;
        }
        (have << FRACTION_BITS) / total
    }
}

pub(crate) fn has_enough_paths(relays: &[Relay], weights: &Weights, paths_pct_min: u32) -> bool {
    let mut guard = RoleTotals::default();
    let mut middle = RoleTotals::default();
    let mut exit = RoleTotals::default();
    for relay in relays {
        let have = relay.usable().is_some();
        if relay.is_suitable_as_guard() {
            guard.add(weights.weight(relay, WeightRole::Guard), have);
        }
        middle.add(weights.weight(relay, WeightRole::Middle), have);
        if relay.flags.has(Flags::EXIT) {
            exit.add(weights.weight(relay, WeightRole::Exit), have);
        }
    }
    let exit_fraction = if exit.total_count > 0 {
        exit.fraction()
    } else {
        middle.fraction()
    };
    let product = guard.fraction() * middle.fraction() * exit_fraction;
    product * PERCENT >= u128::from(paths_pct_min) << (3 * FRACTION_BITS)
}
