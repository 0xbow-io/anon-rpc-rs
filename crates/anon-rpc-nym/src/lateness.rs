use crate::packet::FRAGMENT_ID_LEN;

const MILLI: u64 = 1_000_000;
const STAMP: u32 = 1 << 31;
const DELAY_UNIT: u64 = 2 * MILLI;
const GRACE_MIN: u64 = 1_500 * MILLI;
const GRACE_MARGIN: u64 = 750 * MILLI;
const SAMPLE_MAX: u64 = 15_000 * MILLI;
const HIGH: u64 = 600 * MILLI;
const SILENCE: u64 = 1_000 * MILLI;
const RECENT: usize = 4;
const MEAN_WEIGHT: u64 = 8;
const SPREAD_WEIGHT: u64 = 4;
const FLOOR_SPAN: u64 = 60_000 * MILLI;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Lateness {
    mean: u64,
    spread: u64,
    floor: Option<u64>,
    next_floor: Option<u64>,
    floor_since: u64,
    recent: [u64; RECENT],
    heard_at: Option<u64>,
    resumed_at: u64,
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
    pub fn hear(&mut self, now: u64) -> Option<u64> {
        let heard_at = self.heard_at.replace(now)?;
        let silent = now.saturating_sub(heard_at);
        if silent < SILENCE || sim_canary!("pause-reads-as-a-queue") {
            return None;
        }
        self.resumed_at = now;
        Some(silent)
    }

    pub fn forget_silence(&mut self) {
        self.heard_at = None;
    }

    pub fn silent_from(&self) -> u64 {
        self.heard_at
            .filter(|_| !sim_canary!("pause-reads-as-a-queue"))
            .map_or(u64::MAX, |heard_at| heard_at + SILENCE)
    }

    pub fn observe(&mut self, late: u64, now: u64) {
        let late = late.min(SAMPLE_MAX);
        if now.saturating_sub(late) < self.resumed_at {
            return;
        }
        self.recent.rotate_left(1);
        if let Some(last) = self.recent.last_mut() {
            *last = late;
        }
        if now.saturating_sub(self.floor_since) >= FLOOR_SPAN {
            self.floor = self.next_floor.take();
            self.floor_since = now;
        }
        let least = |held: Option<u64>| Some(held.map_or(late, |held| held.min(late)));
        self.floor = least(self.floor);
        self.next_floor = least(self.next_floor);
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

    pub fn queue(&self) -> u64 {
        if sim_canary!("acks-never-late") {
            return 0;
        }
        let floor = self
            .floor
            .filter(|_| !sim_canary!("late-mixnet-reads-as-a-queue"));
        let least = self.recent.iter().min().copied().unwrap_or(0);
        least.saturating_sub(floor.unwrap_or(0))
    }

    pub fn mean(&self) -> u64 {
        self.mean
    }

    pub fn is_high(&self) -> bool {
        self.queue() > HIGH
    }

    pub fn is_raised(&self) -> bool {
        self.queue() > HIGH / 2
    }
}
