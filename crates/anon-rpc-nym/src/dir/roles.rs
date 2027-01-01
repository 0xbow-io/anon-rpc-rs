use alloc::vec::Vec;

use super::abci::ROLES;
use super::epoch::{EPOCH_LENGTH_MAX_S, EpochClock, rfc3339_utc_s};
use super::error::DirError;
use super::json::{Cursor, Malformed};

pub const ROLE_NODES_MAX: usize = 1024;

const VALUE_MEMBERS_MAX: usize = 16;

const METADATA_NAMES: [&[u8]; ROLES] = [
    b"entry_gateway_metadata",
    b"layer1_metadata",
    b"layer2_metadata",
    b"layer3_metadata",
    b"exit_gateway_metadata",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Metadata {
    pub epoch_id: u32,
    pub fully_assigned: bool,
    pub counts: [u64; ROLES],
}

fn malformed(_: Malformed) -> DirError {
    DirError::RewardedSetInconsistent
}

fn whole<T>(
    value: &[u8],
    read: impl FnOnce(&mut Cursor<'_>) -> Result<T, Malformed>,
) -> Result<T, DirError> {
    let mut cursor = Cursor::new(value);
    let out = read(&mut cursor).map_err(malformed)?;
    cursor.end().map_err(malformed)?;
    Ok(out)
}

pub fn bucket(value: &[u8]) -> Result<u8, DirError> {
    whole(value, |cursor| match cursor.string()?.plain()? {
        b"A" | b"a" => Ok(0),
        b"B" | b"b" => Ok(1),
        _ => Err(Malformed),
    })
}

fn epoch_u32(cursor: &mut Cursor<'_>) -> Result<u32, Malformed> {
    u32::try_from(cursor.u64()?).map_err(|_| Malformed)
}

fn role_count(cursor: &mut Cursor<'_>) -> Result<u64, Malformed> {
    let mut count = None;
    cursor.members(VALUE_MEMBERS_MAX, |key, cursor| {
        if key.plain()? == b"num_nodes" {
            count = Some(cursor.u64()?);
            Ok(())
        } else {
            cursor.skip()
        }
    })?;
    count.ok_or(Malformed)
}

pub fn metadata(value: &[u8]) -> Result<Metadata, DirError> {
    whole(value, |cursor| {
        let (mut epoch_id, mut fully_assigned) = (None, None);
        let mut counts = [None; ROLES];
        cursor.members(VALUE_MEMBERS_MAX, |key, cursor| {
            let name = key.plain()?;
            if name == b"epoch_id" {
                epoch_id = Some(epoch_u32(cursor)?);
            } else if name == b"fully_assigned" {
                fully_assigned = Some(cursor.bool()?);
            } else if let Some(at) = METADATA_NAMES.iter().position(|n| *n == name) {
                *counts.get_mut(at).ok_or(Malformed)? = Some(role_count(cursor)?);
            } else {
                cursor.skip()?;
            }
            Ok(())
        })?;
        let mut out = [0u64; ROLES];
        for (slot, count) in out.iter_mut().zip(counts) {
            *slot = count.ok_or(Malformed)?;
        }
        Ok(Metadata {
            epoch_id: epoch_id.ok_or(Malformed)?,
            fully_assigned: fully_assigned.ok_or(Malformed)?,
            counts: out,
        })
    })
}

pub fn role_nodes(value: &[u8]) -> Result<Vec<u32>, DirError> {
    whole(value, |cursor| {
        let mut nodes = Vec::new();
        cursor.elements(ROLE_NODES_MAX, |cursor| {
            nodes.push(u32::try_from(cursor.u64()?).map_err(|_| Malformed)?);
            Ok(())
        })?;
        Ok(nodes)
    })
}

pub fn key_rotation(value: &[u8]) -> Result<(u32, u32), DirError> {
    whole(value, |cursor| {
        let (mut validity, mut initial) = (None, None);
        cursor.members(VALUE_MEMBERS_MAX, |key, cursor| {
            match key.plain()? {
                b"validity_epochs" => validity = Some(epoch_u32(cursor)?),
                b"initial_epoch_id" => initial = Some(epoch_u32(cursor)?),
                _ => cursor.skip()?,
            }
            Ok(())
        })?;
        let validity = validity.filter(|&v| v > 0).ok_or(Malformed)?;
        Ok((validity, initial.ok_or(Malformed)?))
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Interval {
    pub epoch_id: u32,
    pub epoch_start_s: u64,
    pub epoch_length_s: u64,
}

fn duration_s(cursor: &mut Cursor<'_>) -> Result<u64, Malformed> {
    let mut secs = None;
    cursor.members(VALUE_MEMBERS_MAX, |key, cursor| {
        if key.plain()? == b"secs" {
            secs = Some(cursor.u64()?);
            Ok(())
        } else {
            cursor.skip()
        }
    })?;
    secs.filter(|&s| s > 0 && s <= EPOCH_LENGTH_MAX_S)
        .ok_or(Malformed)
}

pub fn interval(value: &[u8]) -> Result<Interval, DirError> {
    whole(value, |cursor| {
        let (mut epoch_id, mut start, mut length) = (None, None, None);
        cursor.members(VALUE_MEMBERS_MAX, |key, cursor| {
            match key.plain()? {
                b"total_elapsed_epochs" => epoch_id = Some(epoch_u32(cursor)?),
                b"current_epoch_start" => {
                    start = Some(rfc3339_utc_s(cursor.string()?.plain()?).ok_or(Malformed)?);
                }
                b"epoch_length" => length = Some(duration_s(cursor)?),
                _ => cursor.skip()?,
            }
            Ok(())
        })?;
        Ok(Interval {
            epoch_id: epoch_id.ok_or(Malformed)?,
            epoch_start_s: start.ok_or(Malformed)?,
            epoch_length_s: length.ok_or(Malformed)?,
        })
    })
}

pub fn clock(interval: Interval, rotation: (u32, u32)) -> EpochClock {
    EpochClock {
        epoch_id: interval.epoch_id,
        epoch_start_s: interval.epoch_start_s,
        epoch_length_s: interval.epoch_length_s,
        rotation_validity_epochs: rotation.0,
        rotation_initial_epoch: rotation.1,
    }
}
