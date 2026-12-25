use crate::rng::{Drbg, RetriesExhausted};

pub(crate) const REJECTIONS_MAX: u32 = 64;
pub(crate) const NANOS_PER_SEC: u64 = 1_000_000_000;
const BOUND_FACTORS_MAX: u32 = 32;

pub(crate) fn next_u32(drbg: &mut Drbg) -> u32 {
    u32::from_le_bytes(drbg.array())
}

pub(crate) fn next_u64(drbg: &mut Drbg) -> u64 {
    u64::from_le_bytes(drbg.array())
}

fn wmul32(a: u32, b: u32) -> (u32, u32) {
    let product = u64::from(a) * u64::from(b);
    let [high, low] = [product >> 32, product & u64::from(u32::MAX)];
    (narrow32(high), narrow32(low))
}

fn wmul64(a: u64, b: u64) -> (u64, u64) {
    let product = u128::from(a) * u128::from(b);
    let high = product >> 64;
    let low = product & u128::from(u64::MAX);
    (narrow64(high), narrow64(low))
}

fn narrow32(value: u64) -> u32 {
    u32::try_from(value).unwrap_or(u32::MAX)
}

fn narrow64(value: u128) -> u64 {
    u64::try_from(value).unwrap_or(u64::MAX)
}

pub(crate) fn u32_single_inclusive(drbg: &mut Drbg, low: u32, high: u32) -> u32 {
    assert!(low <= high);
    let range = high.wrapping_sub(low).wrapping_add(1);
    if range == 0 {
        return next_u32(drbg);
    }
    let (mut result, low_order) = wmul32(next_u32(drbg), range);
    if low_order > range.wrapping_neg() {
        let (high_order, _) = wmul32(next_u32(drbg), range);
        let overflow = low_order.checked_add(high_order).is_none();
        result += u32::from(overflow);
    }
    low.wrapping_add(result)
}

pub(crate) fn index_below(drbg: &mut Drbg, len: usize) -> usize {
    assert!(len > 0);
    let high = u32::try_from(len - 1).unwrap_or(u32::MAX);
    assert!(usize::try_from(high).is_ok_and(|high| high == len - 1));
    usize::try_from(u32_single_inclusive(drbg, 0, high)).unwrap_or(0)
}

fn u32_rejection_inclusive(drbg: &mut Drbg, low: u32, high: u32) -> Result<u32, RetriesExhausted> {
    assert!(low <= high);
    let range = high.wrapping_sub(low).wrapping_add(1);
    if range == 0 {
        return Ok(next_u32(drbg));
    }
    let thresh = range.wrapping_neg() % range;
    for _ in 0..REJECTIONS_MAX {
        let (high_order, low_order) = wmul32(next_u32(drbg), range);
        if low_order >= thresh {
            return Ok(low.wrapping_add(high_order));
        }
    }
    Err(RetriesExhausted)
}

pub(crate) fn u64_rejection_inclusive(
    drbg: &mut Drbg,
    low: u64,
    high: u64,
) -> Result<u64, RetriesExhausted> {
    assert!(low <= high);
    let range = high.wrapping_sub(low).wrapping_add(1);
    if range == 0 {
        return Ok(next_u64(drbg));
    }
    let thresh = range.wrapping_neg() % range;
    let mut drawn = Err(RetriesExhausted);
    for _ in 0..REJECTIONS_MAX {
        let (high_order, low_order) = wmul64(next_u64(drbg), range);
        if low_order >= thresh {
            drawn = Ok(low.wrapping_add(high_order));
            break;
        }
    }
    drawn
}

pub(crate) fn duration_ns_inclusive(
    drbg: &mut Drbg,
    low_s: u64,
    high_s: u64,
) -> Result<u64, RetriesExhausted> {
    assert!(low_s <= high_s);
    let top_ns = high_s.checked_mul(NANOS_PER_SEC);
    assert!(top_ns.is_some());
    if low_s == high_s {
        let nanos = u32_rejection_inclusive(drbg, 0, 0)?;
        return Ok(low_s * NANOS_PER_SEC + u64::from(nanos));
    }
    u64_rejection_inclusive(drbg, low_s * NANOS_PER_SEC, top_ns.unwrap_or(u64::MAX))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WeightError {
    Empty,
    AllZero,
    Overflow,
    RetriesExhausted,
}

pub(crate) fn weighted_index<I>(drbg: &mut Drbg, weights: I) -> Result<usize, WeightError>
where
    I: Iterator<Item = u64> + Clone,
{
    let (total, count) = weights_total(weights.clone())?;
    let Ok(chosen) = u64_rejection_inclusive(drbg, 0, total - 1) else {
        return Err(WeightError::RetriesExhausted);
    };
    Ok(draw_position(weights, chosen, count))
}

fn weights_total<I: Iterator<Item = u64>>(weights: I) -> Result<(u64, usize), WeightError> {
    let mut total = 0u64;
    let mut count = 0usize;
    let mut overflow = false;
    // Bound: each turn consumes one of the finite `weights`.
    for weight in weights {
        let Some(sum) = total.checked_add(weight) else {
            overflow = true;
            break;
        };
        total = sum;
        count += 1;
    }
    if overflow {
        Err(WeightError::Overflow)
    } else if count == 0 {
        Err(WeightError::Empty)
    } else if total == 0 {
        Err(WeightError::AllZero)
    } else {
        Ok((total, count))
    }
}

fn draw_position<I: Iterator<Item = u64>>(weights: I, chosen: u64, count: usize) -> usize {
    let mut cumulative = 0u64;
    let mut position = count - 1;
    // Bound: each turn consumes one of the finite `weights`.
    for (index, weight) in weights.enumerate() {
        cumulative += weight;
        if cumulative > chosen {
            position = index;
            break;
        }
    }
    position
}

fn bound_for(m: u32) -> (u32, u32) {
    assert!(m > 0);
    let mut product = m;
    let mut current = m + 1;
    for _ in 0..BOUND_FACTORS_MAX {
        match product.checked_mul(current) {
            Some(next) => {
                product = next;
                current += 1;
            }
            None => break,
        }
    }
    (product, current - m)
}

pub(crate) fn shuffle<T>(drbg: &mut Drbg, items: &mut [T]) {
    if items.len() <= 1 {
        return;
    }
    assert!(u32::try_from(items.len()).is_ok_and(|len| len < u32::MAX));
    let mut seen = 0u32;
    let mut chunk = 0u32;
    let mut chunk_remaining = 1u32;
    for i in 0..items.len() {
        let next_seen = seen + 1;
        let next_remaining = if let Some(left) = chunk_remaining.checked_sub(1) {
            left
        } else {
            let (bound, remaining) = bound_for(next_seen);
            chunk = u32_single_inclusive(drbg, 0, bound - 1);
            remaining - 1
        };
        let index = if next_remaining == 0 {
            chunk
        } else {
            let index = chunk % next_seen;
            chunk /= next_seen;
            index
        };
        chunk_remaining = next_remaining;
        seen = next_seen;
        items.swap(i, usize::try_from(index).unwrap_or(i));
    }
}
