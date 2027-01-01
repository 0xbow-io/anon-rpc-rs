#![forbid(unsafe_code)]

pub(crate) const BLOCK_BYTES: usize = 128;

pub(crate) type State = [u64; 8];

pub(crate) const IV: State = [
    0x6a09_e667_f3bc_c908,
    0xbb67_ae85_84ca_a73b,
    0x3c6e_f372_fe94_f82b,
    0xa54f_f53a_5f1d_36f1,
    0x510e_527f_ade6_82d1,
    0x9b05_688c_2b3e_6c1f,
    0x1f83_d9ab_fb41_bd6b,
    0x5be0_cd19_137e_2179,
];

const ROUNDS: usize = 12;

const SIGMA: [[usize; 16]; ROUNDS] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
];

#[expect(
    clippy::indexing_slicing,
    reason = "this runs only at compile time, where an index out of range fails the build"
)]
const fn sigma_is_permutations() -> bool {
    let mut r = 0;
    // Bound: the 12 rounds.
    while r < ROUNDS {
        let mut seen = [false; 16];
        let mut i = 0;
        // Bound: the 16 message words.
        while i < 16 {
            if SIGMA[r][i] >= 16 || seen[SIGMA[r][i]] {
                return false;
            }
            seen[SIGMA[r][i]] = true;
            i += 1;
        }
        r += 1;
    }
    true
}

const _: () = assert!(
    sigma_is_permutations(),
    "each SIGMA row permutes the 16 message words"
);

macro_rules! g {
    ($v:ident, $a:literal, $b:literal, $c:literal, $d:literal, $x:expr, $y:expr) => {
        $v[$a] = $v[$a].wrapping_add($x).wrapping_add($v[$b]);
        $v[$d] = ($v[$d] ^ $v[$a]).rotate_right(32);
        $v[$c] = $v[$c].wrapping_add($v[$d]);
        $v[$b] = ($v[$b] ^ $v[$c]).rotate_right(24);
        $v[$a] = $v[$a].wrapping_add($y).wrapping_add($v[$b]);
        $v[$d] = ($v[$d] ^ $v[$a]).rotate_right(16);
        $v[$c] = $v[$c].wrapping_add($v[$d]);
        $v[$b] = ($v[$b] ^ $v[$c]).rotate_right(63);
    };
}

#[inline(always)]
#[expect(clippy::inline_always, reason = "the round is the compression's body")]
#[expect(
    clippy::indexing_slicing,
    reason = "every `s` entry is below 16, which the assertion on `SIGMA` checks"
)]
fn round(v: &mut [u64; 16], m: &[u64; 16], s: &[usize; 16]) {
    g!(v, 0, 4, 8, 12, m[s[0]], m[s[1]]);
    g!(v, 1, 5, 9, 13, m[s[2]], m[s[3]]);
    g!(v, 2, 6, 10, 14, m[s[4]], m[s[5]]);
    g!(v, 3, 7, 11, 15, m[s[6]], m[s[7]]);
    g!(v, 0, 5, 10, 15, m[s[8]], m[s[9]]);
    g!(v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
    g!(v, 2, 7, 8, 13, m[s[12]], m[s[13]]);
    g!(v, 3, 4, 9, 14, m[s[14]], m[s[15]]);
}

#[inline]
pub(crate) fn words(block: &[u8; BLOCK_BYTES]) -> [u64; 16] {
    let mut m = [0u64; 16];
    for (word, bytes) in m.iter_mut().zip(block.as_chunks::<8>().0) {
        *word = u64::from_le_bytes(*bytes);
    }
    m
}

#[inline]
#[expect(
    clippy::cast_possible_truncation,
    reason = "the counter's two 64-bit halves"
)]
pub(crate) fn compress(h: &mut State, block: &[u8; BLOCK_BYTES], counter: u128, last: bool) {
    let m = words(block);
    let iv = core::hint::black_box(&IV);
    let mut v = [
        h[0],
        h[1],
        h[2],
        h[3],
        h[4],
        h[5],
        h[6],
        h[7],
        iv[0],
        iv[1],
        iv[2],
        iv[3],
        iv[4] ^ counter as u64,
        iv[5] ^ (counter >> 64) as u64,
        if last { !iv[6] } else { iv[6] },
        iv[7],
    ];
    round(&mut v, &m, &SIGMA[0]);
    round(&mut v, &m, &SIGMA[1]);
    round(&mut v, &m, &SIGMA[2]);
    round(&mut v, &m, &SIGMA[3]);
    round(&mut v, &m, &SIGMA[4]);
    round(&mut v, &m, &SIGMA[5]);
    round(&mut v, &m, &SIGMA[6]);
    round(&mut v, &m, &SIGMA[7]);
    round(&mut v, &m, &SIGMA[8]);
    round(&mut v, &m, &SIGMA[9]);
    round(&mut v, &m, &SIGMA[10]);
    round(&mut v, &m, &SIGMA[11]);
    let (low, high) = v.split_at(8);
    for ((word, l), h) in h.iter_mut().zip(low).zip(high) {
        *word ^= l ^ h;
    }
}
