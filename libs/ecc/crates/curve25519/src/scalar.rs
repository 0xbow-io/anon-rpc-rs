use ecc_field::{Choice, Fe, FieldParams, Modulus};

const LIMBS: usize = 4;

pub const SCALAR_BYTES: usize = 32;

pub const WIDE_BYTES: usize = 64;

const L: [u64; LIMBS] = [
    0x5812_631a_5cf5_d3ed,
    0x14de_f9de_a2f7_9cd6,
    0x0000_0000_0000_0000,
    0x1000_0000_0000_0000,
];

const C: [u64; 2] = [L[0], L[1]];

const L5: [u64; 5] = [L[0], L[1], L[2], L[3], 0];

const TOP_SHIFT: u32 = 60;

const HALF: u64 = 0xffff_ffff;

#[derive(Clone, Copy, Debug)]
pub struct Order;

impl FieldParams<LIMBS> for Order {
    const MODULUS: Modulus<LIMBS> = Modulus::new(L);
}

pub type Scalar = Fe<LIMBS, Order>;

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `le_limbs_spec` proves every index in range"
)]
const fn le_limbs<const B: usize, const AT: usize>(bytes: &[u8; B]) -> [u64; LIMBS] {
    assert!(AT + SCALAR_BYTES <= B, "a scalar's octets in the input");
    let mut out = [0u64; LIMBS];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `LIMBS`.
    while i < LIMBS {
        let mut word = [0u8; 8];
        let mut j = 0;
        // Bound: `j` rises by one each pass and stops at `8`.
        while j < 8 {
            word[j] = bytes[AT + 8 * i + j];
            j += 1;
        }
        out[i] = u64::from_le_bytes(word);
        i += 1;
    }
    out
}

#[cfg(not(target_arch = "wasm32"))]
#[expect(
    clippy::cast_possible_truncation,
    reason = "the low and high words of a sum"
)]
const fn mac(a: u64, b: u64, c: u64, carry: u64) -> (u64, u64) {
    let wide = a as u128 + (b as u128) * (c as u128) + carry as u128;
    (wide as u64, (wide >> 64) as u64)
}

#[cfg(target_arch = "wasm32")]
const fn mac(a: u64, b: u64, c: u64, carry: u64) -> (u64, u64) {
    let (b0, b1, c0, c1) = (b & HALF, b >> 32, c & HALF, c >> 32);
    let (p00, p01, p10, p11) = (b0 * c0, b0 * c1, b1 * c0, b1 * c1);
    let middle = (p00 >> 32) + (p01 & HALF) + (p10 & HALF);
    let (low, first) = ((p00 & HALF) | (middle << 32)).overflowing_add(a);
    let (low, second) = low.overflowing_add(carry);
    let high = p11 + (p01 >> 32) + (p10 >> 32) + (middle >> 32);
    (low, high + first as u64 + second as u64)
}

const fn mul_word(h: u64, c: u64, carry: u64) -> (u64, u64) {
    let low = h * (c & HALF);
    let high = h * (c >> 32) + (low >> 32);
    let (word, overflow) = ((low & HALF) | (high << 32)).overflowing_add(carry);
    (word, (high >> 32) + overflow as u64)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `mul_c_spec` proves every index in range"
)]
const fn mul_c<const M: usize, const K: usize>(b: &[u64; M]) -> [u64; K] {
    assert!(K == M + 2, "the product has two limbs more");
    let mut out = [0u64; K];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `M`.
    while i < M {
        let (low, carry) = mac(out[i], b[i], C[0], 0);
        let (middle, high) = mac(out[i + 1], b[i], C[1], carry);
        out[i] = low;
        out[i + 1] = middle;
        out[i + 2] = high;
        i += 1;
    }
    out
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `above_252_spec` proves every index in range"
)]
const fn above_252<const K: usize, const M: usize>(value: &[u64; K]) -> [u64; M] {
    assert!(M + 3 <= K, "the shifted limbs are in the value");
    let mut out = [0u64; M];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `M`.
    while i < M {
        let next = if 4 + i < K {
            value[4 + i] << (64 - TOP_SHIFT)
        } else {
            0
        };
        out[i] = (value[3 + i] >> TOP_SHIFT) | next;
        #[cfg(any(feature = "sim", feature = "fuzz"))]
        assert!(
            4 + i < K || (i + 1 == M && out[i] >> (64 - TOP_SHIFT) == 0),
            "only the top limb has no limb above it, and its upper bits are zero"
        );
        i += 1;
    }
    out
}

const fn below_252<const K: usize>(value: &[u64; K]) -> [u64; 5] {
    [
        value[0],
        value[1],
        value[2],
        value[3] & ((1 << TOP_SHIFT) - 1),
        0,
    ]
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `add_spec` proves every index in range"
)]
const fn add<const N: usize>(a: &[u64; N], b: &[u64; N]) -> [u64; N] {
    let mut out = [0u64; N];
    let mut carry = 0;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `N`.
    while i < N {
        let (sum, first) = a[i].overflowing_add(b[i]);
        let (sum, second) = sum.overflowing_add(carry);
        out[i] = sum;
        carry = (first | second) as u64;
        i += 1;
    }
    out
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `sub_spec` proves every index in range"
)]
const fn sub<const N: usize>(a: &[u64; N], b: &[u64; N]) -> ([u64; N], u64) {
    let mut out = [0u64; N];
    let mut borrow = 0;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `N`.
    while i < N {
        let (difference, first) = a[i].overflowing_sub(b[i]);
        let (difference, second) = difference.overflowing_sub(borrow);
        out[i] = difference;
        borrow = (first | second) as u64;
        i += 1;
    }
    (out, borrow)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `reduce_259_spec` proves every index in range"
)]
fn reduce_259(value: &[u64; 5]) -> [u64; LIMBS] {
    let h = (value[3] >> TOP_SHIFT) | (value[4] << (64 - TOP_SHIFT));
    let (product0, carry) = mul_word(h, C[0], 0);
    let (product1, product2) = mul_word(h, C[1], carry);
    let low = [
        value[0],
        value[1],
        value[2],
        value[3] & ((1 << TOP_SHIFT) - 1),
    ];
    #[cfg(any(feature = "sim", feature = "fuzz"))]
    {
        let sum = add(&low, &L);
        assert!(
            sub(&sum, &L).1 == 0,
            "low + L is below 2^252 + L, so it has no carry out"
        );
        assert!(
            sub(&sum, &[product0, product1, product2, 0]).1 == 0,
            "low + L is at least L, which is above h C, so the difference has no borrow"
        );
    }
    let (shifted, _) = sub(&add(&low, &L), &[product0, product1, product2, 0]);
    let (reduced, borrow) = sub(&shifted, &L);
    let keep = Choice::from_bit(borrow).mask();
    let mut out = [0u64; LIMBS];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `LIMBS`.
    while i < LIMBS {
        out[i] = reduced[i] ^ (keep & (reduced[i] ^ shifted[i]));
        i += 1;
    }
    out
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `times_16_spec` proves every index in range"
)]
const fn times_16<const K: usize>(value: &[u64; K]) -> [u64; K] {
    let mut out = [0u64; K];
    let mut carry = 0;
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `K`.
    while i < K {
        out[i] = (value[i] << 4) | carry;
        carry = value[i] >> 60;
        i += 1;
    }
    out
}

fn montgomery_form(x: &[u64; LIMBS]) -> Scalar {
    let product: [u64; 6] = times_16(&mul_c::<4, 6>(x));
    let folded: [u64; 5] = mul_c::<3, 5>(&above_252::<6, 3>(&product));
    let (sum, _) = sub(&add(&folded, &L5), &below_252(&product));
    Scalar::from_montgomery_form(&reduce_259(&sum)).0
}

fn to_scalar(x: &[u64; LIMBS]) -> Scalar {
    if cfg!(target_arch = "wasm32") {
        montgomery_form(x)
    } else {
        Scalar::from_canonical(x).0
    }
}

fn reduce_512(bytes: &[u8; WIDE_BYTES]) -> [u64; LIMBS] {
    let low = le_limbs::<WIDE_BYTES, 0>(bytes);
    let high = le_limbs::<WIDE_BYTES, SCALAR_BYTES>(bytes);
    let value = [
        low[0], low[1], low[2], low[3], high[0], high[1], high[2], high[3],
    ];
    let product: [u64; 7] = mul_c::<5, 7>(&above_252::<8, 5>(&value));
    let folded: [u64; 5] = mul_c::<3, 5>(&above_252::<7, 3>(&product));
    let (sum, _) = sub(
        &add(&add(&below_252(&value), &folded), &L5),
        &below_252(&product),
    );
    reduce_259(&sum)
}

#[must_use]
pub fn from_wide_bytes(bytes: &[u8; WIDE_BYTES]) -> Scalar {
    to_scalar(&reduce_512(bytes))
}

#[must_use]
pub fn reduce_wide_bytes(bytes: &[u8; WIDE_BYTES]) -> [u8; SCALAR_BYTES] {
    le_bytes(&reduce_512(bytes))
}

#[must_use]
pub fn from_bytes_reduced(bytes: &[u8; SCALAR_BYTES]) -> Scalar {
    let value = le_limbs::<SCALAR_BYTES, 0>(bytes);
    to_scalar(&reduce_259(&[value[0], value[1], value[2], value[3], 0]))
}

#[must_use]
pub fn from_canonical_bytes(bytes: &[u8; SCALAR_BYTES]) -> (Scalar, Choice) {
    Scalar::from_canonical(&le_limbs::<SCALAR_BYTES, 0>(bytes))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `le_bytes_spec` proves every index in range"
)]
const fn le_bytes(limbs: &[u64; LIMBS]) -> [u8; SCALAR_BYTES] {
    let mut out = [0u8; SCALAR_BYTES];
    let mut i = 0;
    // Bound: `i` rises by one each pass and stops at `SCALAR_BYTES`.
    while i < SCALAR_BYTES {
        out[i] = limbs[i / 8].to_le_bytes()[i % 8];
        i += 1;
    }
    out
}

#[must_use]
pub const fn to_bytes(value: &Scalar) -> [u8; SCALAR_BYTES] {
    le_bytes(&value.to_canonical())
}
