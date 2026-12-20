use curve25519::{EdwardsPoint, scalar};
use keccak_kmac::Sha3_256;

pub const KEY_LEN: usize = 32;
pub const SECONDS_PER_MINUTE: u64 = 60;

const BLIND_STRING: &[u8] = b"Derive temporary signing key\0";
const ED25519_BASEPOINT: &[u8] = b"(15112221349535400772501151409588531511454012693041857206046113283949847762202, 46316835694926478169428394003475163141307993866256225615783033603165251855960)";
const KEY_BLIND: &[u8] = b"key-blind";
const CREDENTIAL: &[u8] = b"credential";
const SUBCREDENTIAL: &[u8] = b"subcredential";
const CLAMP_LOW: u8 = 0b1111_1000;
const CLAMP_HIGH: u8 = 0b0111_1111;
const SET_HIGH: u8 = 0b0100_0000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PeriodError {
    LengthInvalid,
    OffsetInvalid,
    BeforeEpoch,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlindError {
    BadIdentity,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TimePeriod {
    pub interval_num: u64,
    pub length_minutes: u32,
    pub offset_s: u32,
}

impl TimePeriod {
    pub fn at(when_s: u64, length_minutes: u32, offset_s: u64) -> Result<Self, PeriodError> {
        let length_s = length_minutes
            .checked_mul(60)
            .filter(|&length_s| length_s > 0)
            .ok_or(PeriodError::LengthInvalid)?;
        let offset_s = u32::try_from(offset_s).map_err(|_| PeriodError::OffsetInvalid)?;
        let since_s = when_s
            .checked_sub(u64::from(offset_s))
            .ok_or(PeriodError::BeforeEpoch)?;
        Ok(Self {
            interval_num: since_s / u64::from(length_s),
            length_minutes,
            offset_s,
        })
    }

    pub fn length_s(&self) -> u64 {
        u64::from(self.length_minutes) * SECONDS_PER_MINUTE
    }

    pub fn start_s(&self) -> Option<u64> {
        self.length_s()
            .checked_mul(self.interval_num)?
            .checked_add(u64::from(self.offset_s))
    }

    pub fn end_s(&self) -> Option<u64> {
        self.start_s()?.checked_add(self.length_s())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Blinded {
    pub key: [u8; KEY_LEN],
    pub subcredential: [u8; KEY_LEN],
}

pub fn blinding_factor(identity: &[u8; KEY_LEN], period: &TimePeriod) -> [u8; KEY_LEN] {
    let mut hash = Sha3_256::new();
    hash.update(BLIND_STRING);
    hash.update(identity);
    hash.update(ED25519_BASEPOINT);
    hash.update(KEY_BLIND);
    hash.update(&period.interval_num.to_be_bytes());
    hash.update(&u64::from(period.length_minutes).to_be_bytes());
    hash.finalize()
}

pub fn blind(identity: &[u8; KEY_LEN], period: &TimePeriod) -> Result<Blinded, BlindError> {
    let point = EdwardsPoint::decompress(identity, false).ok_or(BlindError::BadIdentity)?;
    let mut factor = blinding_factor(identity, period);
    if let Some(low) = factor.first_mut() {
        *low &= CLAMP_LOW;
    }
    if let Some(high) = factor.last_mut() {
        *high &= CLAMP_HIGH;
        *high |= SET_HIGH;
    }
    let reduced = scalar::to_bytes(&scalar::from_bytes_reduced(&factor));
    factor.fill(0);
    let key = point.mul(&reduced).compress();
    Ok(Blinded {
        key,
        subcredential: subcredential(identity, &key),
    })
}

pub fn subcredential(identity: &[u8; KEY_LEN], blinded: &[u8; KEY_LEN]) -> [u8; KEY_LEN] {
    let mut credential = Sha3_256::new();
    credential.update(CREDENTIAL);
    credential.update(identity);
    let credential = credential.finalize();
    let mut hash = Sha3_256::new();
    hash.update(SUBCREDENTIAL);
    hash.update(&credential);
    hash.update(blinded);
    hash.finalize()
}
