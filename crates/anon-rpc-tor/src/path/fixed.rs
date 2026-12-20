const ONE: u128 = 1 << 64;
const LN2: u128 = 0xB172_17F7_D1CF_79AC;
const MANTISSA_BITS: u32 = 62;
const FRACTION_BITS: u32 = 64;
const EXP_TERMS_MAX: u32 = 40;
const LOW_MASK: u128 = (1 << 64) - 1;

pub(crate) fn mul(a: u128, b: u128) -> Option<u128> {
    let (a_high, a_low) = (a >> 64, a & LOW_MASK);
    let (b_high, b_low) = (b >> 64, b & LOW_MASK);
    let top = a_high.checked_mul(b_high)?.checked_mul(ONE)?;
    let middle = (a_high * b_low).checked_add(a_low * b_high)?;
    let bottom = (a_low * b_low) >> 64;
    top.checked_add(middle)?.checked_add(bottom)
}

pub(crate) fn log2(x: u64) -> u128 {
    assert!(x > 0);
    let integer = x.ilog2();
    let mut mantissa: u64 = if integer >= MANTISSA_BITS {
        x >> (integer - MANTISSA_BITS)
    } else {
        x << (MANTISSA_BITS - integer)
    };
    let mut fraction = 0u128;
    for bit in (0..FRACTION_BITS).rev() {
        let square = (u128::from(mantissa) * u128::from(mantissa)) >> MANTISSA_BITS;
        let carry = u32::from(square >= 2 << MANTISSA_BITS);
        mantissa = u64::try_from(square >> carry).unwrap_or(u64::MAX);
        fraction |= u128::from(carry) << bit;
    }
    (u128::from(integer) << 64) | fraction
}

pub(crate) fn log2_product(factors: impl Iterator<Item = u64>) -> u128 {
    let mut mantissa: u64 = 1 << 63;
    let mut exponent: u128 = 0;
    for factor in factors {
        assert!(factor > 0);
        let product = u128::from(mantissa) * u128::from(factor);
        let shift = u128::BITS / 2 - product.leading_zeros();
        mantissa = u64::try_from(product >> shift).unwrap_or(u64::MAX);
        exponent += u128::from(shift);
    }
    (log2(mantissa) + (exponent << 64)) - (63 << 64)
}

fn exp_fraction(fraction: u128) -> u128 {
    assert!(fraction < ONE);
    let exponent = (fraction * LN2) >> 64;
    let mut sum = ONE;
    let mut term = ONE;
    for k in 1..=EXP_TERMS_MAX {
        let product = u64::try_from((term * exponent) >> 64).unwrap_or(u64::MAX);
        term = u128::from(product / u64::from(k));
        if term == 0 {
            break;
        }
        sum += term;
    }
    sum
}

pub(crate) const RESULT_FRACTION_BITS: u32 = 32;

pub(crate) fn exp2_scaled(base: u64, exponent: u128) -> u128 {
    let whole = exponent >> 64;
    let scaled = u128::from(base) * exp_fraction(exponent & LOW_MASK);
    let Ok(shift) = u32::try_from(whole) else {
        return u128::MAX;
    };
    let drop = FRACTION_BITS - RESULT_FRACTION_BITS;
    if shift <= drop {
        return scaled >> (drop - shift);
    }
    let raise = shift - drop;
    if raise > scaled.leading_zeros() {
        return u128::MAX;
    }
    scaled << raise
}

pub(crate) fn ln_ratio(numerator: u64, denominator: u64) -> u128 {
    assert!(numerator >= denominator);
    let log_ratio = log2(numerator).saturating_sub(log2(denominator));
    mul(log_ratio, LN2).unwrap_or(u128::MAX)
}
