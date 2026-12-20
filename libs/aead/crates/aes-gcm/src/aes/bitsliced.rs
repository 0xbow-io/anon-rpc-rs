pub(crate) type Slices = [u64; 8];

#[inline]
fn spread(x: u32) -> u64 {
    let x = u64::from(x);
    let x = (x | (x << 16)) & 0x0000_ffff_0000_ffff;
    (x | (x << 8)) & 0x00ff_00ff_00ff_00ff
}

#[inline]
fn gather(x: u64) -> u32 {
    let x = x & 0x00ff_00ff_00ff_00ff;
    let x = (x | (x >> 8)) & 0x0000_ffff_0000_ffff;
    low32(x | (x >> 16))
}

#[inline]
#[expect(
    clippy::cast_possible_truncation,
    reason = "keeps the low 32 bits on purpose"
)]
fn low32(x: u64) -> u32 {
    x as u32
}

#[inline]
fn swap_move(a: &mut u64, b: &mut u64, mask: u64, shift: u32) {
    let t = ((*a >> shift) ^ *b) & mask;
    *b ^= t;
    *a ^= t << shift;
}

#[inline]
fn ortho(q: &mut Slices) {
    let [
        mut q0,
        mut q1,
        mut q2,
        mut q3,
        mut q4,
        mut q5,
        mut q6,
        mut q7,
    ] = *q;
    swap_move(&mut q0, &mut q1, 0x5555_5555_5555_5555, 1);
    swap_move(&mut q2, &mut q3, 0x5555_5555_5555_5555, 1);
    swap_move(&mut q4, &mut q5, 0x5555_5555_5555_5555, 1);
    swap_move(&mut q6, &mut q7, 0x5555_5555_5555_5555, 1);
    swap_move(&mut q0, &mut q2, 0x3333_3333_3333_3333, 2);
    swap_move(&mut q1, &mut q3, 0x3333_3333_3333_3333, 2);
    swap_move(&mut q4, &mut q6, 0x3333_3333_3333_3333, 2);
    swap_move(&mut q5, &mut q7, 0x3333_3333_3333_3333, 2);
    swap_move(&mut q0, &mut q4, 0x0f0f_0f0f_0f0f_0f0f, 4);
    swap_move(&mut q1, &mut q5, 0x0f0f_0f0f_0f0f_0f0f, 4);
    swap_move(&mut q2, &mut q6, 0x0f0f_0f0f_0f0f_0f0f, 4);
    swap_move(&mut q3, &mut q7, 0x0f0f_0f0f_0f0f_0f0f, 4);
    *q = [q0, q1, q2, q3, q4, q5, q6, q7];
}

#[expect(
    clippy::indexing_slicing,
    reason = "`Bitsliced.le32_spec` proves the range in bounds when `at + 4` octets are, as at every call"
)]
fn le32(bytes: &[u8; 16], at: usize) -> u32 {
    let mut word = [0u8; 4];
    word.copy_from_slice(&bytes[at..at + 4]);
    u32::from_le_bytes(word)
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "`Bitsliced.pack_spec` proves every index in bounds"
)]
pub(crate) fn pack(blocks: &[[u8; 16]; 4]) -> Slices {
    let mut q = [0u64; 8];
    let mut k = 0;
    // Bound: four iterations.
    while k < 4 {
        let b = &blocks[k];
        q[k] = spread(le32(b, 0)) | (spread(le32(b, 8)) << 8);
        q[4 + k] = spread(le32(b, 4)) | (spread(le32(b, 12)) << 8);
        k += 1;
    }
    ortho(&mut q);
    q
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "`Bitsliced.unpack_spec` proves every index in bounds"
)]
pub(crate) fn unpack(q: &Slices) -> [[u8; 16]; 4] {
    let mut q = *q;
    ortho(&mut q);
    let mut blocks = [[0u8; 16]; 4];
    let mut k = 0;
    // Bound: four iterations.
    while k < 4 {
        let columns = [
            gather(q[k]),
            gather(q[4 + k]),
            gather(q[k] >> 8),
            gather(q[4 + k] >> 8),
        ];
        let mut c = 0;
        // Bound: four columns.
        while c < 4 {
            let w = columns[c].to_le_bytes();
            blocks[k][4 * c] = w[0];
            blocks[k][4 * c + 1] = w[1];
            blocks[k][4 * c + 2] = w[2];
            blocks[k][4 * c + 3] = w[3];
            c += 1;
        }
        k += 1;
    }
    blocks
}

const SBOX_LINEAR: usize = 22;
const SBOX_INVERSE_IN: usize = 4;
const SBOX_INVERSE_OUT: usize = 9;
const SBOX_PRODUCTS: usize = 18;

#[inline]
pub(crate) fn sub_bytes(q: &mut Slices) {
    let linear = sbox_linear(q);
    let inverse = sbox_inverse(&sbox_inverse_in(&linear));
    *q = sbox_output(&sbox_products(&linear, &inverse));
}

#[inline]
fn sbox_linear(q: &Slices) -> [u64; SBOX_LINEAR] {
    let x0 = q[7];
    let x1 = q[6];
    let x2 = q[5];
    let x3 = q[4];
    let x4 = q[3];
    let x5 = q[2];
    let x6 = q[1];
    let x7 = q[0];
    let y14 = x3 ^ x5;
    let y13 = x0 ^ x6;
    let y9 = x0 ^ x3;
    let y8 = x0 ^ x5;
    let t0 = x1 ^ x2;
    let y1 = t0 ^ x7;
    let y4 = y1 ^ x3;
    let y12 = y13 ^ y14;
    let y2 = y1 ^ x0;
    let y5 = y1 ^ x6;
    let y3 = y5 ^ y8;
    let t1 = x4 ^ y12;
    let y15 = t1 ^ x5;
    let y20 = t1 ^ x1;
    let y6 = y15 ^ x7;
    let y10 = y15 ^ t0;
    let y11 = y20 ^ y9;
    let y7 = x7 ^ y11;
    let y17 = y10 ^ y11;
    let y19 = y10 ^ y8;
    let y16 = t0 ^ y11;
    let y21 = y13 ^ y16;
    let y18 = x0 ^ y16;
    [
        x7, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19,
        y20, y21,
    ]
}

#[inline]
fn sbox_inverse_in(linear: &[u64; SBOX_LINEAR]) -> [u64; SBOX_INVERSE_IN] {
    let x7 = linear[0];
    let y1 = linear[1];
    let y2 = linear[2];
    let y3 = linear[3];
    let y4 = linear[4];
    let y5 = linear[5];
    let y6 = linear[6];
    let y7 = linear[7];
    let y8 = linear[8];
    let y9 = linear[9];
    let y10 = linear[10];
    let y11 = linear[11];
    let y12 = linear[12];
    let y13 = linear[13];
    let y14 = linear[14];
    let y15 = linear[15];
    let y16 = linear[16];
    let y17 = linear[17];
    let y18 = linear[18];
    let y19 = linear[19];
    let y20 = linear[20];
    let y21 = linear[21];
    let t2 = y12 & y15;
    let t3 = y3 & y6;
    let t4 = t3 ^ t2;
    let t5 = y4 & x7;
    let t6 = t5 ^ t2;
    let t7 = y13 & y16;
    let t8 = y5 & y1;
    let t9 = t8 ^ t7;
    let t10 = y2 & y7;
    let t11 = t10 ^ t7;
    let t12 = y9 & y11;
    let t13 = y14 & y17;
    let t14 = t13 ^ t12;
    let t15 = y8 & y10;
    let t16 = t15 ^ t12;
    let t17 = t4 ^ t14;
    let t18 = t6 ^ t16;
    let t19 = t9 ^ t14;
    let t20 = t11 ^ t16;
    let t21 = t17 ^ y20;
    let t22 = t18 ^ y19;
    let t23 = t19 ^ y21;
    let t24 = t20 ^ y18;
    [t21, t22, t23, t24]
}

#[inline]
fn sbox_inverse(input: &[u64; SBOX_INVERSE_IN]) -> [u64; SBOX_INVERSE_OUT] {
    let t21 = input[0];
    let t22 = input[1];
    let t23 = input[2];
    let t24 = input[3];
    let t25 = t21 ^ t22;
    let t26 = t21 & t23;
    let t27 = t24 ^ t26;
    let t28 = t25 & t27;
    let t29 = t28 ^ t22;
    let t30 = t23 ^ t24;
    let t31 = t22 ^ t26;
    let t32 = t31 & t30;
    let t33 = t32 ^ t24;
    let t34 = t23 ^ t33;
    let t35 = t27 ^ t33;
    let t36 = t24 & t35;
    let t37 = t36 ^ t34;
    let t38 = t27 ^ t36;
    let t39 = t29 & t38;
    let t40 = t25 ^ t39;
    let t41 = t40 ^ t37;
    let t42 = t29 ^ t33;
    let t43 = t29 ^ t40;
    let t44 = t33 ^ t37;
    let t45 = t42 ^ t41;
    [t29, t33, t37, t40, t41, t42, t43, t44, t45]
}

#[inline]
fn sbox_products(
    linear: &[u64; SBOX_LINEAR],
    inverse: &[u64; SBOX_INVERSE_OUT],
) -> [u64; SBOX_PRODUCTS] {
    let x7 = linear[0];
    let y1 = linear[1];
    let y2 = linear[2];
    let y3 = linear[3];
    let y4 = linear[4];
    let y5 = linear[5];
    let y6 = linear[6];
    let y7 = linear[7];
    let y8 = linear[8];
    let y9 = linear[9];
    let y10 = linear[10];
    let y11 = linear[11];
    let y12 = linear[12];
    let y13 = linear[13];
    let y14 = linear[14];
    let y15 = linear[15];
    let y16 = linear[16];
    let y17 = linear[17];
    let t29 = inverse[0];
    let t33 = inverse[1];
    let t37 = inverse[2];
    let t40 = inverse[3];
    let t41 = inverse[4];
    let t42 = inverse[5];
    let t43 = inverse[6];
    let t44 = inverse[7];
    let t45 = inverse[8];
    let z0 = t44 & y15;
    let z1 = t37 & y6;
    let z2 = t33 & x7;
    let z3 = t43 & y16;
    let z4 = t40 & y1;
    let z5 = t29 & y7;
    let z6 = t42 & y11;
    let z7 = t45 & y17;
    let z8 = t41 & y10;
    let z9 = t44 & y12;
    let z10 = t37 & y3;
    let z11 = t33 & y4;
    let z12 = t43 & y13;
    let z13 = t40 & y5;
    let z14 = t29 & y2;
    let z15 = t42 & y9;
    let z16 = t45 & y14;
    let z17 = t41 & y8;
    [
        z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17,
    ]
}

#[inline]
fn sbox_output(z: &[u64; SBOX_PRODUCTS]) -> Slices {
    let z0 = z[0];
    let z1 = z[1];
    let z2 = z[2];
    let z3 = z[3];
    let z4 = z[4];
    let z5 = z[5];
    let z6 = z[6];
    let z7 = z[7];
    let z8 = z[8];
    let z9 = z[9];
    let z10 = z[10];
    let z11 = z[11];
    let z12 = z[12];
    let z13 = z[13];
    let z14 = z[14];
    let z15 = z[15];
    let z16 = z[16];
    let z17 = z[17];
    let t46 = z15 ^ z16;
    let t47 = z10 ^ z11;
    let t48 = z5 ^ z13;
    let t49 = z9 ^ z10;
    let t50 = z2 ^ z12;
    let t51 = z2 ^ z5;
    let t52 = z7 ^ z8;
    let t53 = z0 ^ z3;
    let t54 = z6 ^ z7;
    let t55 = z16 ^ z17;
    let t56 = z12 ^ t48;
    let t57 = t50 ^ t53;
    let t58 = z4 ^ t46;
    let t59 = z3 ^ t54;
    let t60 = t46 ^ t57;
    let t61 = z14 ^ t57;
    let t62 = t52 ^ t58;
    let t63 = t49 ^ t58;
    let t64 = z4 ^ t59;
    let t65 = t61 ^ t62;
    let t66 = z1 ^ t63;
    let s0 = t59 ^ t63;
    let s6 = t56 ^ !t62;
    let s7 = t48 ^ !t60;
    let t67 = t64 ^ t65;
    let s3 = t53 ^ t66;
    let s4 = t51 ^ t66;
    let s5 = t47 ^ t65;
    let s1 = t64 ^ !s3;
    let s2 = t55 ^ !t67;
    [s7, s6, s5, s4, s3, s2, s1, s0]
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "`Bitsliced.shift_rows_spec` proves every index in bounds"
)]
pub(crate) fn shift_rows(q: &mut Slices) {
    let mut i = 0;
    // Bound: eight iterations.
    while i < 8 {
        let x = q[i];
        q[i] = (x & 0x0000_0000_0000_ffff)
            | ((x & 0x0000_0000_fff0_0000) >> 4)
            | ((x & 0x0000_0000_000f_0000) << 12)
            | ((x & 0x0000_ff00_0000_0000) >> 8)
            | ((x & 0x0000_00ff_0000_0000) << 8)
            | ((x & 0xf000_0000_0000_0000) >> 12)
            | ((x & 0x0fff_0000_0000_0000) << 4);
        i += 1;
    }
}

#[inline]
pub(crate) fn mix_columns(q: &mut Slices) {
    let [q0, q1, q2, q3, q4, q5, q6, q7] = *q;
    let r = [
        q0.rotate_right(16),
        q1.rotate_right(16),
        q2.rotate_right(16),
        q3.rotate_right(16),
        q4.rotate_right(16),
        q5.rotate_right(16),
        q6.rotate_right(16),
        q7.rotate_right(16),
    ];
    let t = [
        q0 ^ r[0],
        q1 ^ r[1],
        q2 ^ r[2],
        q3 ^ r[3],
        q4 ^ r[4],
        q5 ^ r[5],
        q6 ^ r[6],
        q7 ^ r[7],
    ];
    *q = [
        t[7] ^ r[0] ^ t[0].rotate_right(32),
        t[0] ^ t[7] ^ r[1] ^ t[1].rotate_right(32),
        t[1] ^ r[2] ^ t[2].rotate_right(32),
        t[2] ^ t[7] ^ r[3] ^ t[3].rotate_right(32),
        t[3] ^ t[7] ^ r[4] ^ t[4].rotate_right(32),
        t[4] ^ r[5] ^ t[5].rotate_right(32),
        t[5] ^ r[6] ^ t[6].rotate_right(32),
        t[6] ^ r[7] ^ t[7].rotate_right(32),
    ];
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "`Bitsliced.add_round_key_spec` proves every index in bounds"
)]
pub(crate) fn add_round_key(q: &mut Slices, key: &Slices) {
    let mut i = 0;
    // Bound: eight iterations.
    while i < 8 {
        q[i] ^= key[i];
        i += 1;
    }
}

#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "`Bitsliced.encrypt_spec` proves every index in bounds"
)]
pub(crate) fn encrypt(keys: &[Slices; 15], rounds: usize, q: &mut Slices) {
    assert!(
        rounds == 10 || rounds == 12 || rounds == 14,
        "AES has 10, 12 or 14 rounds"
    );
    add_round_key(q, &keys[0]);
    let mut round = 1;
    // Bound: `rounds` is 10, 12 or 14, asserted above.
    while round < rounds {
        sub_bytes(q);
        shift_rows(q);
        mix_columns(q);
        add_round_key(q, &keys[round]);
        round += 1;
    }
    sub_bytes(q);
    shift_rows(q);
    add_round_key(q, &keys[rounds]);
}
