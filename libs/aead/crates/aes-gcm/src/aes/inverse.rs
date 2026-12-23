use super::bitsliced::{Slices, add_round_key, sub_bytes};

#[inline]
fn inv_affine(q: &mut Slices) {
    let [q0, q1, q2, q3, q4, q5, q6, q7] = *q;
    let (q0, q1, q5, q6) = (!q0, !q1, !q5, !q6);
    *q = [
        q2 ^ q5 ^ q7,
        q3 ^ q6 ^ q0,
        q4 ^ q7 ^ q1,
        q5 ^ q0 ^ q2,
        q6 ^ q1 ^ q3,
        q7 ^ q2 ^ q4,
        q0 ^ q3 ^ q5,
        q1 ^ q4 ^ q6,
    ];
}

#[inline]
pub(crate) fn inv_sub_bytes(q: &mut Slices) {
    inv_affine(q);
    sub_bytes(q);
    inv_affine(q);
}

#[inline]
#[expect(clippy::indexing_slicing, reason = "`i` is below 8, the length of `q`")]
pub(crate) fn inv_shift_rows(q: &mut Slices) {
    let mut i = 0;
    // Bound: eight iterations.
    while i < 8 {
        let x = q[i];
        q[i] = (x & 0x0000_0000_0000_ffff)
            | ((x & 0x0000_0000_0fff_0000) << 4)
            | ((x & 0x0000_0000_f000_0000) >> 12)
            | ((x & 0x0000_00ff_0000_0000) << 8)
            | ((x & 0x0000_ff00_0000_0000) >> 8)
            | ((x & 0x000f_0000_0000_0000) << 12)
            | ((x & 0xfff0_0000_0000_0000) >> 4);
        i += 1;
    }
}

#[inline]
pub(crate) fn inv_mix_columns(q: &mut Slices) {
    let [q0, q1, q2, q3, q4, q5, q6, q7] = *q;
    let [r0, r1, r2, r3, r4, r5, r6, r7] = [
        q0.rotate_right(16),
        q1.rotate_right(16),
        q2.rotate_right(16),
        q3.rotate_right(16),
        q4.rotate_right(16),
        q5.rotate_right(16),
        q6.rotate_right(16),
        q7.rotate_right(16),
    ];
    let r32 = |x: u64| x.rotate_right(32);
    *q = [
        q5 ^ q6 ^ q7 ^ r0 ^ r5 ^ r7 ^ r32(q0 ^ q5 ^ q6 ^ r0 ^ r5),
        q0 ^ q5 ^ r0 ^ r1 ^ r5 ^ r6 ^ r7 ^ r32(q1 ^ q5 ^ q7 ^ r1 ^ r5 ^ r6),
        q0 ^ q1 ^ q6 ^ r1 ^ r2 ^ r6 ^ r7 ^ r32(q0 ^ q2 ^ q6 ^ r2 ^ r6 ^ r7),
        q0 ^ q1
            ^ q2
            ^ q5
            ^ q6
            ^ r0
            ^ r2
            ^ r3
            ^ r5
            ^ r32(q0 ^ q1 ^ q3 ^ q5 ^ q6 ^ q7 ^ r0 ^ r3 ^ r5 ^ r7),
        q1 ^ q2
            ^ q3
            ^ q5
            ^ r1
            ^ r3
            ^ r4
            ^ r5
            ^ r6
            ^ r7
            ^ r32(q1 ^ q2 ^ q4 ^ q5 ^ q7 ^ r1 ^ r4 ^ r5 ^ r6),
        q2 ^ q3 ^ q4 ^ q6 ^ r2 ^ r4 ^ r5 ^ r6 ^ r7 ^ r32(q2 ^ q3 ^ q5 ^ q6 ^ r2 ^ r5 ^ r6 ^ r7),
        q3 ^ q4 ^ q5 ^ q7 ^ r3 ^ r5 ^ r6 ^ r7 ^ r32(q3 ^ q4 ^ q6 ^ q7 ^ r3 ^ r6 ^ r7),
        q4 ^ q5 ^ q6 ^ r4 ^ r6 ^ r7 ^ r32(q4 ^ q5 ^ q7 ^ r4 ^ r7),
    ];
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "`rounds` is 10, 12 or 14, asserted, and `keys` has 15 slots"
)]
pub(crate) fn decrypt(keys: &[Slices; 15], rounds: usize, q: &mut Slices) {
    assert!(
        rounds == 10 || rounds == 12 || rounds == 14,
        "AES has 10, 12 or 14 rounds"
    );
    add_round_key(q, &keys[rounds]);
    let mut round = rounds - 1;
    // Bound: `rounds - 1` middle rounds, and `rounds` is at most 14.
    while round > 0 {
        inv_shift_rows(q);
        inv_sub_bytes(q);
        add_round_key(q, &keys[round]);
        inv_mix_columns(q);
        round -= 1;
    }
    inv_shift_rows(q);
    inv_sub_bytes(q);
    add_round_key(q, &keys[0]);
}
