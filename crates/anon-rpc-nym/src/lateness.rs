use crate::packet::FRAGMENT_ID_LEN;

const MILLI: u64 = 1_000_000;
const STAMP: u32 = 1 << 31;
const DELAY_UNIT: u64 = 2 * MILLI;
const GRACE_MIN: u64 = 1_500 * MILLI;
const GRACE_MARGIN: u64 = 750 * MILLI;
const SAMPLE_MAX: u64 = 15_000 * MILLI;
const HIGH: u64 = 1_000 * MILLI;
const MEAN_WEIGHT: u64 = 8;
const SPREAD_WEIGHT: u64 = 4;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Lateness {
    mean: u64,
    spread: u64,
}

fn clock(now: u64) -> u32 {
    let millis = (now / MILLI) % u64::from(STAMP);
    u32::try_from(millis).unwrap_or(0)
}

pub fn stamp(now: u64, delay: u64) -> [u8; FRAGMENT_ID_LEN] {
    let [a, b, c, d] = (STAMP | clock(now)).to_be_bytes();
    let delay = u8::try_from(delay / DELAY_UNIT).unwrap_or(u8::MAX);
    [a, b, c, d, delay]
}

pub fn since(id: [u8; FRAGMENT_ID_LEN], now: u64) -> Option<u64> {
    let [a, b, c, d, delay] = id;
    let sent = u32::from_be_bytes([a, b, c, d]);
    if sent & STAMP == 0 {
        return None;
    }
    let took = clock(now).wrapping_sub(sent & !STAMP) % STAMP;
    let took = u64::from(took) * MILLI;
    Some(took.saturating_sub(u64::from(delay) * DELAY_UNIT))
}

impl Lateness {
    pub fn observe(&mut self, late: u64) {
        let late = late.min(SAMPLE_MAX);
        let off = late.abs_diff(self.mean);
        self.mean = (self.mean * (MEAN_WEIGHT - 1) + late) / MEAN_WEIGHT;
        self.spread = (self.spread * (SPREAD_WEIGHT - 1) + off) / SPREAD_WEIGHT;
    }

    pub fn grace(&self) -> u64 {
        if sim_canary!("acks-never-late") {
            return GRACE_MIN;
        }
        (self.mean + 4 * self.spread + GRACE_MARGIN).max(GRACE_MIN)
    }

    pub fn round_trip(&self) -> u64 {
        self.mean + 4 * self.spread + GRACE_MARGIN
    }

    pub fn is_high(&self) -> bool {
        self.mean > HIGH && !sim_canary!("acks-never-late")
    }
}
