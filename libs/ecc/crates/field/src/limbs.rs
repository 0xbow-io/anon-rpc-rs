use ct_choice::hide;

#[inline]
#[expect(
    clippy::cast_possible_truncation,
    reason = "the low and high words of a u128 are its truncations"
)]
pub(crate) const fn split(x: u128) -> (u64, u64) {
    (x as u64, (x >> 64) as u64)
}

#[inline]
pub(crate) const fn adc(a: u64, b: u64, carry: u64) -> (u64, u64) {
    split(a as u128 + b as u128 + carry as u128)
}

#[inline]
pub(crate) const fn sbb(a: u64, b: u64, borrow: u64) -> (u64, u64) {
    let (d, b1) = a.overflowing_sub(b);
    let (d, b2) = d.overflowing_sub(borrow);
    (d, (b1 | b2) as u64)
}

#[cfg(not(target_arch = "wasm32"))]
#[inline]
pub(crate) const fn mac(a: u64, b: u64, c: u64, carry: u64) -> (u64, u64) {
    split(a as u128 + (b as u128) * (c as u128) + carry as u128)
}

#[cfg(target_arch = "wasm32")]
#[inline]
pub(crate) const fn mac(a: u64, b: u64, c: u64, carry: u64) -> (u64, u64) {
    const LOW: u64 = 0xffff_ffff;
    let (b0, b1, c0, c1) = (b & LOW, b >> 32, c & LOW, c >> 32);
    let (p00, p01, p10, p11) = (b0 * c0, b0 * c1, b1 * c0, b1 * c1);
    let middle = (p00 >> 32) + (p01 & LOW) + (p10 & LOW);
    let lo = (p00 & LOW) | (middle << 32);
    let hi = p11 + (p01 >> 32) + (p10 >> 32) + (middle >> 32);
    split(((hi as u128) << 64 | lo as u128) + a as u128 + carry as u128)
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `add_spec` proves every index in range"
)]
pub(crate) const fn add<const N: usize>(a: &[u64; N], b: &[u64; N]) -> ([u64; N], u64) {
    let mut out = [0u64; N];
    let mut carry = 0;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `N`.
    while i < N {
        (out[i], carry) = adc(a[i], b[i], carry);
        i += 1;
    }
    (out, carry)
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `sub_spec` proves every index in range"
)]
pub(crate) const fn sub<const N: usize>(a: &[u64; N], b: &[u64; N]) -> ([u64; N], u64) {
    let mut out = [0u64; N];
    let mut borrow = 0;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `N`.
    while i < N {
        (out[i], borrow) = sbb(a[i], b[i], borrow);
        i += 1;
    }
    (out, borrow)
}

#[inline]
pub(crate) const fn mask_of_bit(bit: u64) -> u64 {
    bit.wrapping_neg()
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `select_spec` proves every index in range"
)]
pub(crate) const fn select<const N: usize>(a: &[u64; N], b: &[u64; N], mask: u64) -> [u64; N] {
    let mut out = [0u64; N];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `N`.
    while i < N {
        out[i] = a[i] ^ (mask & (a[i] ^ b[i]));
        i += 1;
    }
    out
}

#[inline]
pub(crate) const fn is_zero_word(x: u64) -> u64 {
    let (_, borrow) = sbb(x, 1, 0);
    mask_of_bit(borrow)
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `is_zero_mask_spec` proves every index in range"
)]
pub(crate) fn is_zero_mask<const N: usize>(a: &[u64; N]) -> u64 {
    let mut any = 0;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `N`.
    while i < N {
        any |= hide(a[i]);
        i += 1;
    }
    is_zero_word(any)
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `eq_mask_spec` proves every index in range"
)]
pub(crate) fn eq_mask<const N: usize>(a: &[u64; N], b: &[u64; N]) -> u64 {
    let mut any = 0;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `N`.
    while i < N {
        any |= hide(a[i]) ^ hide(b[i]);
        i += 1;
    }
    is_zero_word(any)
}

#[inline]
pub(crate) const fn lt_mask<const N: usize>(a: &[u64; N], b: &[u64; N]) -> u64 {
    mask_of_bit(sub(a, b).1)
}
