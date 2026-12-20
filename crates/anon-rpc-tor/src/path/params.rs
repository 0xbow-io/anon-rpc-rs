pub(crate) const SAMPLE_MAX: u32 = 256;
pub(crate) const PRIMARY_MAX: u32 = 32;
pub(crate) const L2_POOL_MAX: u32 = 64;
pub(crate) const SECONDS_PER_DAY: u64 = 86_400;

const _: () = assert!(PRIMARY_MAX <= SAMPLE_MAX);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CbtParams {
    pub learning_disabled: bool,
    pub xm_modes: u32,
    pub success_count: u32,
    pub timeouts_max: u32,
    pub circs_min: u32,
    pub timeout_quantile_pct: u32,
    pub abandon_quantile_pct: u32,
    pub timeout_ms_min: u32,
    pub initial_timeout_ms: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuardParams {
    pub(crate) lifetime_unconfirmed_s: u64,
    pub(crate) lifetime_confirmed_s: u64,
    pub(crate) lifetime_unlisted_s: u64,
    pub(crate) sample_size_max: u32,
    pub(crate) sample_threshold_pct: u32,
    pub(crate) filtered_sample_size_min: u32,
    pub(crate) primary_count: u32,
    pub(crate) data_parallelism: u32,
    pub(crate) dir_parallelism: u32,
    pub(crate) nonprimary_connect_timeout_s: u64,
    pub(crate) nonprimary_idle_timeout_s: u64,
    pub(crate) internet_down_s: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VanguardParams {
    pub l2_count: u32,
    pub l2_lifetime_min_s: u64,
    pub l2_lifetime_max_s: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NetParams {
    pub(crate) bw_weight_scale: u32,
    pub use_family_ids: bool,
    pub(crate) min_paths_pct: u32,
    pub cbt: CbtParams,
    pub guard: GuardParams,
    pub vanguard: VanguardParams,
}

#[derive(Clone, Copy)]
enum Key {
    BwWeightScale,
    UseFamilyIds,
    MinPathsPct,
    CbtDisabled,
    CbtModes,
    CbtRecentCount,
    CbtMaxTimeouts,
    CbtMinCircs,
    CbtQuantile,
    CbtCloseQuantile,
    CbtMinTimeout,
    CbtInitialTimeout,
    GuardLifetimeDays,
    GuardConfirmedDays,
    GuardInternetDown,
    GuardSampleMax,
    GuardSampleThreshold,
    GuardFilteredMin,
    GuardPrimary,
    GuardUse,
    GuardDirUse,
    GuardConnectTimeout,
    GuardIdleTimeout,
    GuardUnlistedDays,
    L2Number,
    L2LifetimeMin,
    L2LifetimeMax,
}

const I32_MAX: i32 = i32::MAX;

const KEYS: [(&str, Key, i32, i32); 27] = [
    ("bwweightscale", Key::BwWeightScale, 1, I32_MAX),
    ("use-family-ids", Key::UseFamilyIds, 0, 1),
    ("min_paths_for_circs_pct", Key::MinPathsPct, 25, 95),
    ("cbtdisabled", Key::CbtDisabled, 0, 1),
    ("cbtnummodes", Key::CbtModes, 1, 20),
    ("cbtrecentcount", Key::CbtRecentCount, 3, 1_000),
    ("cbtmaxtimeouts", Key::CbtMaxTimeouts, 3, 10_000),
    ("cbtmincircs", Key::CbtMinCircs, 1, 10_000),
    ("cbtquantile", Key::CbtQuantile, 10, 99),
    ("cbtclosequantile", Key::CbtCloseQuantile, 10, 99),
    ("cbtmintimeout", Key::CbtMinTimeout, 10, I32_MAX),
    ("cbtinitialtimeout", Key::CbtInitialTimeout, 10, I32_MAX),
    ("guard-lifetime-days", Key::GuardLifetimeDays, 1, 3_650),
    (
        "guard-confirmed-min-lifetime-days",
        Key::GuardConfirmedDays,
        1,
        3_650,
    ),
    (
        "guard-internet-likely-down-interval",
        Key::GuardInternetDown,
        1,
        I32_MAX,
    ),
    ("guard-max-sample-size", Key::GuardSampleMax, 1, I32_MAX),
    (
        "guard-max-sample-threshold",
        Key::GuardSampleThreshold,
        1,
        100,
    ),
    (
        "guard-min-filtered-sample-size",
        Key::GuardFilteredMin,
        1,
        I32_MAX,
    ),
    ("guard-n-primary-guards", Key::GuardPrimary, 1, I32_MAX),
    ("guard-n-primary-guards-to-use", Key::GuardUse, 1, I32_MAX),
    (
        "guard-n-primary-dir-guards-to-use",
        Key::GuardDirUse,
        1,
        I32_MAX,
    ),
    (
        "guard-nonprimary-guard-connect-timeout",
        Key::GuardConnectTimeout,
        1,
        I32_MAX,
    ),
    (
        "guard-nonprimary-guard-idle-timeout",
        Key::GuardIdleTimeout,
        1,
        I32_MAX,
    ),
    (
        "guard-remove-unlisted-guards-after-days",
        Key::GuardUnlistedDays,
        1,
        3_650,
    ),
    ("guard-hs-l2-number", Key::L2Number, 1, I32_MAX),
    ("guard-hs-l2-lifetime-min", Key::L2LifetimeMin, 1, I32_MAX),
    ("guard-hs-l2-lifetime-max", Key::L2LifetimeMax, 1, I32_MAX),
];

pub(crate) const PARAMS_MAX: usize = 1_024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamsError {
    TooMany,
}

impl Default for NetParams {
    fn default() -> Self {
        Self {
            bw_weight_scale: 10_000,
            use_family_ids: true,
            min_paths_pct: 60,
            cbt: CbtParams {
                learning_disabled: false,
                xm_modes: 10,
                success_count: 20,
                timeouts_max: 18,
                circs_min: 100,
                timeout_quantile_pct: 80,
                abandon_quantile_pct: 99,
                timeout_ms_min: 10,
                initial_timeout_ms: 60_000,
            },
            guard: GuardParams {
                lifetime_unconfirmed_s: 120 * SECONDS_PER_DAY,
                lifetime_confirmed_s: 60 * SECONDS_PER_DAY,
                lifetime_unlisted_s: 20 * SECONDS_PER_DAY,
                sample_size_max: 60,
                sample_threshold_pct: 20,
                filtered_sample_size_min: 20,
                primary_count: 3,
                data_parallelism: 1,
                dir_parallelism: 3,
                nonprimary_connect_timeout_s: 15,
                nonprimary_idle_timeout_s: 600,
                internet_down_s: 600,
            },
            vanguard: VanguardParams {
                l2_count: 4,
                l2_lifetime_min_s: SECONDS_PER_DAY,
                l2_lifetime_max_s: 12 * SECONDS_PER_DAY,
            },
        }
    }
}

impl NetParams {
    pub fn from_pairs(pairs: &[(&str, i32)]) -> Result<Self, ParamsError> {
        if pairs.len() > PARAMS_MAX {
            return Err(ParamsError::TooMany);
        }
        let mut params = Self::default();
        let mut l2_lifetime = (SECONDS_PER_DAY, 12 * SECONDS_PER_DAY);
        for &(name, value) in pairs {
            let Some(&(_, key, low, high)) = KEYS.iter().find(|(known, ..)| *known == name) else {
                continue;
            };
            let clamped = u32::try_from(value.clamp(low, high)).unwrap_or(0);
            params.set(key, clamped, &mut l2_lifetime);
        }
        let (min_s, max_s) = l2_lifetime;
        let defaults = Self::default().vanguard;
        (
            params.vanguard.l2_lifetime_min_s,
            params.vanguard.l2_lifetime_max_s,
        ) = if min_s <= max_s {
            (min_s, max_s)
        } else {
            (defaults.l2_lifetime_min_s, defaults.l2_lifetime_max_s)
        };
        Ok(params)
    }

    fn set(&mut self, key: Key, value: u32, l2_lifetime: &mut (u64, u64)) {
        let days_s = u64::from(value) * SECONDS_PER_DAY;
        let seconds = u64::from(value);
        let cbt = &mut self.cbt;
        let guard = &mut self.guard;
        match key {
            Key::BwWeightScale => self.bw_weight_scale = value,
            Key::UseFamilyIds => self.use_family_ids = value != 0,
            Key::MinPathsPct => self.min_paths_pct = value,
            Key::CbtDisabled => cbt.learning_disabled = value != 0,
            Key::CbtModes => cbt.xm_modes = value,
            Key::CbtRecentCount => cbt.success_count = value,
            Key::CbtMaxTimeouts => cbt.timeouts_max = value,
            Key::CbtMinCircs => cbt.circs_min = value,
            Key::CbtQuantile => cbt.timeout_quantile_pct = value,
            Key::CbtCloseQuantile => cbt.abandon_quantile_pct = value,
            Key::CbtMinTimeout => cbt.timeout_ms_min = value,
            Key::CbtInitialTimeout => cbt.initial_timeout_ms = value,
            Key::GuardLifetimeDays => guard.lifetime_unconfirmed_s = days_s,
            Key::GuardConfirmedDays => guard.lifetime_confirmed_s = days_s,
            Key::GuardInternetDown => guard.internet_down_s = seconds,
            Key::GuardSampleMax => guard.sample_size_max = value.min(SAMPLE_MAX),
            Key::GuardSampleThreshold => guard.sample_threshold_pct = value,
            Key::GuardFilteredMin => guard.filtered_sample_size_min = value.min(SAMPLE_MAX),
            Key::GuardPrimary => guard.primary_count = value.min(PRIMARY_MAX),
            Key::GuardUse => guard.data_parallelism = value.min(PRIMARY_MAX),
            Key::GuardDirUse => guard.dir_parallelism = value.min(PRIMARY_MAX),
            Key::GuardConnectTimeout => guard.nonprimary_connect_timeout_s = seconds,
            Key::GuardIdleTimeout => guard.nonprimary_idle_timeout_s = seconds,
            Key::GuardUnlistedDays => guard.lifetime_unlisted_s = days_s,
            Key::L2Number => self.vanguard.l2_count = value.min(L2_POOL_MAX),
            Key::L2LifetimeMin => l2_lifetime.0 = seconds,
            Key::L2LifetimeMax => l2_lifetime.1 = seconds,
        }
    }
}
