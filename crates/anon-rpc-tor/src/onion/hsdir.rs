use alloc::collections::BTreeSet;
use alloc::vec::Vec;

use keccak_kmac::x4::SpongeX4;
use keccak_kmac::{Domain, SHA3_256_RATE, Sha3_256};

use crate::onion::keys::{KEY_LEN, PeriodError, TimePeriod};
use crate::path::relay::Flags;
use crate::path::select::Directory;
use crate::rng::{Drbg, RetriesExhausted};

pub const VOTING_PERIODS_IN_OFFSET: u64 = 12;
pub const VOTING_PERIODS_IN_SRV_ROUND: u64 = 24;
pub const INTERVAL_MINUTES_DEFAULT: i32 = 1440;
pub const INTERVAL_MINUTES_MIN: i32 = 5;
pub const INTERVAL_MINUTES_MAX: i32 = 14_400;
pub const N_REPLICAS_DEFAULT: i32 = 2;
pub const N_REPLICAS_MIN: i32 = 1;
pub const N_REPLICAS_MAX: i32 = 16;
pub const SPREAD_FETCH_DEFAULT: i32 = 3;
pub const SPREAD_FETCH_MIN: i32 = 1;
pub const SPREAD_FETCH_MAX: i32 = 128;
pub const RELAYS_MAX: usize = 65_536;

const DISASTER: &[u8] = b"shared-random-disaster";
const NODE_INDEX: &[u8] = b"node-idx";
const STORE_INDEX: &[u8] = b"store-at-idx";
const U64_LEN: usize = 8;
const NODE_ID_START: usize = 8;
const NODE_INPUT_LEN: usize = NODE_ID_START + 2 * KEY_LEN + 2 * U64_LEN;
const LANES_X4: usize = 4;

const _: () = assert!(NODE_INDEX.len() == NODE_ID_START);
const _: () = assert!(NODE_INPUT_LEN < SHA3_256_RATE);

const _: () = assert!(INTERVAL_MINUTES_MIN > 0);
const _: () = assert!(INTERVAL_MINUTES_MIN <= INTERVAL_MINUTES_DEFAULT);
const _: () = assert!(INTERVAL_MINUTES_DEFAULT <= INTERVAL_MINUTES_MAX);
const _: () = assert!(N_REPLICAS_MIN > 0);
const _: () = assert!(N_REPLICAS_MAX <= u8::MAX as i32);
const _: () = assert!(SPREAD_FETCH_MIN > 0);
const _: () = assert!(SPREAD_FETCH_MAX <= u8::MAX as i32);
const _: () = assert!(RELAYS_MAX <= u32::MAX as usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HsDirError {
    Lifetime,
    Period(PeriodError),
    SharedRandomRange,
    TooManyRelays,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConsensusTimes {
    pub valid_after_s: u64,
    pub fresh_until_s: u64,
}

impl ConsensusTimes {
    pub fn voting_period_s(&self) -> Result<u64, HsDirError> {
        self.fresh_until_s
            .checked_sub(self.valid_after_s)
            .filter(|&period_s| period_s > 0)
            .ok_or(HsDirError::Lifetime)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SharedRandom {
    pub value: [u8; KEY_LEN],
    pub timestamp_s: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HsDirParams {
    pub period: TimePeriod,
    pub shared_random: [u8; KEY_LEN],
    pub srv_start_s: u64,
    pub srv_end_s: u64,
}

pub fn clamp_param(raw: Option<i32>, default: i32, min: i32, max: i32) -> i32 {
    assert!(min <= default && default <= max);
    raw.unwrap_or(default).clamp(min, max)
}

pub fn interval_minutes(raw: Option<i32>) -> u32 {
    let value = clamp_param(
        raw,
        INTERVAL_MINUTES_DEFAULT,
        INTERVAL_MINUTES_MIN,
        INTERVAL_MINUTES_MAX,
    );
    u32::try_from(value).unwrap_or(0)
}

pub fn n_replicas(raw: Option<i32>) -> u8 {
    let value = clamp_param(raw, N_REPLICAS_DEFAULT, N_REPLICAS_MIN, N_REPLICAS_MAX);
    u8::try_from(value).unwrap_or(0)
}

pub fn spread_fetch(raw: Option<i32>) -> u8 {
    let value = clamp_param(
        raw,
        SPREAD_FETCH_DEFAULT,
        SPREAD_FETCH_MIN,
        SPREAD_FETCH_MAX,
    );
    u8::try_from(value).unwrap_or(0)
}

pub fn params(
    times: &ConsensusTimes,
    interval_minutes: u32,
    current: Option<SharedRandom>,
    previous: Option<SharedRandom>,
) -> Result<HsDirParams, HsDirError> {
    let voting_s = times.voting_period_s()?;
    let offset_s = voting_s
        .checked_mul(VOTING_PERIODS_IN_OFFSET)
        .ok_or(HsDirError::Lifetime)?;
    let period = TimePeriod::at(times.valid_after_s, interval_minutes, offset_s)
        .map_err(HsDirError::Period)?;
    let start_s = period
        .start_s()
        .ok_or(HsDirError::Period(PeriodError::LengthInvalid))?;
    let rounds = srv_ranges(times, voting_s, current, previous)?;
    let found = rounds
        .into_iter()
        .flatten()
        .find(|(_, begin_s, end_s)| *begin_s <= start_s && start_s < *end_s);
    if let Some((value, srv_start_s, srv_end_s)) = found {
        return Ok(HsDirParams {
            period,
            shared_random: value,
            srv_start_s,
            srv_end_s,
        });
    }
    let end_s = period
        .end_s()
        .ok_or(HsDirError::Period(PeriodError::LengthInvalid))?;
    Ok(HsDirParams {
        period,
        shared_random: disaster_srv(&period),
        srv_start_s: start_s,
        srv_end_s: end_s,
    })
}

type SrvRange = ([u8; KEY_LEN], u64, u64);

fn srv_ranges(
    times: &ConsensusTimes,
    voting_s: u64,
    current: Option<SharedRandom>,
    previous: Option<SharedRandom>,
) -> Result<[Option<SrvRange>; 2], HsDirError> {
    let interval_s = srv_interval_s(voting_s, current, previous)?;
    let round_start_s = start_of_round_s(times.valid_after_s, voting_s);
    let current = match current {
        None => None,
        Some(srv) => {
            let begin_s = srv.timestamp_s.unwrap_or(round_start_s);
            let end_s = begin_s
                .checked_add(interval_s)
                .ok_or(HsDirError::SharedRandomRange)?;
            Some((srv.value, begin_s, end_s))
        }
    };
    let previous = match previous {
        None => None,
        Some(srv) => {
            let begin_s = match srv.timestamp_s {
                Some(timestamp_s) => timestamp_s,
                None => round_start_s
                    .checked_sub(interval_s)
                    .ok_or(HsDirError::SharedRandomRange)?,
            };
            let end_s = begin_s
                .checked_add(interval_s)
                .ok_or(HsDirError::SharedRandomRange)?;
            Some((srv.value, begin_s, end_s))
        }
    };
    Ok([current, previous])
}

fn srv_interval_s(
    voting_s: u64,
    current: Option<SharedRandom>,
    previous: Option<SharedRandom>,
) -> Result<u64, HsDirError> {
    let stamps = current
        .and_then(|srv| srv.timestamp_s)
        .zip(previous.and_then(|srv| srv.timestamp_s));
    if let Some((current_s, previous_s)) = stamps
        && let Some(interval_s) = current_s.checked_sub(previous_s)
    {
        return Ok(interval_s);
    }
    voting_s
        .checked_mul(VOTING_PERIODS_IN_SRV_ROUND)
        .ok_or(HsDirError::Lifetime)
}

fn start_of_round_s(valid_after_s: u64, voting_s: u64) -> u64 {
    assert!(voting_s > 0);
    let slot = (valid_after_s / voting_s) % VOTING_PERIODS_IN_SRV_ROUND;
    valid_after_s - slot * voting_s
}

pub fn ring_members(dir: &Directory<'_>) -> Vec<[u8; KEY_LEN]> {
    dir.usable()
        .filter(|(_, relay)| relay.flags.has(Flags::HSDIR))
        .filter_map(|(_, relay)| relay.usable().map(|md| md.ed25519_id))
        .collect()
}

pub fn disaster_srv(period: &TimePeriod) -> [u8; KEY_LEN] {
    let mut hash = Sha3_256::new();
    hash.update(DISASTER);
    hash.update(&u64::from(period.length_minutes).to_be_bytes());
    hash.update(&period.interval_num.to_be_bytes());
    hash.finalize()
}

pub fn relay_index(ed_identity: &[u8; KEY_LEN], params: &HsDirParams) -> [u8; KEY_LEN] {
    let mut hash = Sha3_256::new();
    hash.update(NODE_INDEX);
    hash.update(ed_identity);
    hash.update(&params.shared_random);
    hash.update(&params.period.interval_num.to_be_bytes());
    hash.update(&u64::from(params.period.length_minutes).to_be_bytes());
    hash.finalize()
}

pub fn service_index(blinded: &[u8; KEY_LEN], replica: u8, params: &HsDirParams) -> [u8; KEY_LEN] {
    let mut hash = Sha3_256::new();
    hash.update(STORE_INDEX);
    hash.update(blinded);
    hash.update(&u64::from(replica).to_be_bytes());
    hash.update(&u64::from(params.period.length_minutes).to_be_bytes());
    hash.update(&params.period.interval_num.to_be_bytes());
    hash.finalize()
}

fn node_template(params: &HsDirParams) -> [u8; NODE_INPUT_LEN] {
    let mut input = [0u8; NODE_INPUT_LEN];
    let (prefix, rest) = input.split_at_mut(NODE_ID_START);
    prefix.copy_from_slice(NODE_INDEX);
    let (_, rest) = rest.split_at_mut(KEY_LEN);
    let (shared_random, rest) = rest.split_at_mut(KEY_LEN);
    shared_random.copy_from_slice(&params.shared_random);
    let (interval, length) = rest.split_at_mut(U64_LEN);
    interval.copy_from_slice(&params.period.interval_num.to_be_bytes());
    length.copy_from_slice(&u64::from(params.period.length_minutes).to_be_bytes());
    input
}

fn relay_indexes_x4(
    template: &[u8; NODE_INPUT_LEN],
    ed_identities: &[[u8; KEY_LEN]; LANES_X4],
) -> [[u8; KEY_LEN]; LANES_X4] {
    let inputs = ed_identities.map(|ed_identity| {
        let mut input = *template;
        if let Some(slot) = input.get_mut(NODE_ID_START..NODE_ID_START + KEY_LEN) {
            slot.copy_from_slice(&ed_identity);
        }
        input
    });
    let [a, b, c, d] = &inputs;
    let mut sponge = SpongeX4::<SHA3_256_RATE>::absorb_final([a, b, c, d], Domain::SHA3);
    let mut blocks = [[0u8; SHA3_256_RATE]; LANES_X4];
    sponge.squeeze_blocks(&mut blocks);
    blocks.map(|block| {
        let mut index = [0u8; KEY_LEN];
        if let Some(head) = block.get(..KEY_LEN) {
            index.copy_from_slice(head);
        }
        index
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HsDirRing {
    params: HsDirParams,
    ring: Vec<([u8; KEY_LEN], u32)>,
}

impl HsDirRing {
    pub fn new(params: HsDirParams, hsdirs: &[[u8; KEY_LEN]]) -> Result<Self, HsDirError> {
        if hsdirs.len() > RELAYS_MAX {
            return Err(HsDirError::TooManyRelays);
        }
        let template = node_template(&params);
        let mut ring = Vec::new();
        let mut position = 0u32;
        let (groups, rest) = hsdirs.as_chunks::<LANES_X4>();
        for group in groups {
            for index in relay_indexes_x4(&template, group) {
                ring.push((index, position));
                position += 1;
            }
        }
        for ed_identity in rest {
            ring.push((relay_index(ed_identity, &params), position));
            position += 1;
        }
        crate::order::sort_by_prefix(
            &mut ring,
            |(index, _)| crate::order::digest_prefix(index),
            |&entry| entry,
        );
        Ok(Self { params, ring })
    }

    pub fn params(&self) -> &HsDirParams {
        &self.params
    }

    pub fn fetch_order(&self, blinded: &[u8; KEY_LEN], n_replicas: u8, spread: u8) -> Vec<u32> {
        let mut selected = BTreeSet::new();
        let mut order = Vec::new();
        for replica in 1..=n_replicas {
            let target = service_index(blinded, replica, &self.params);
            let start = match self.ring.binary_search_by_key(&target, |(index, _)| *index) {
                Ok(position) | Err(position) => position,
            };
            let (before, after) = self.ring.split_at(start.min(self.ring.len()));
            let taken = after
                .iter()
                .chain(before)
                .filter(|(index, _)| selected.insert(*index))
                .take(usize::from(spread));
            order.extend(taken.map(|(_, position)| *position));
        }
        order
    }
}

pub fn shuffle<T>(items: &mut [T], rng: &mut Drbg) -> Result<(), RetriesExhausted> {
    for upper in (1..items.len()).rev() {
        let bound = u64::try_from(upper).unwrap_or(u64::MAX).saturating_add(1);
        let pick = usize::try_from(rng.below(bound)?).unwrap_or(0);
        items.swap(upper, pick.min(upper));
    }
    Ok(())
}
