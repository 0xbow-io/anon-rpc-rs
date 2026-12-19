#![expect(
    clippy::cast_possible_truncation,
    reason = "each width compares the low bits of the input's 128-bit words"
)]

use core::mem::MaybeUninit;

use ct_choice::{Choice, CtEq, CtOrd, CtSelect};
use ct_wipe::{Secret, Wipe};
#[cfg(feature = "oracle")]
use subtle::ConditionallySelectable;
#[cfg(feature = "oracle")]
use zeroize::{Zeroize, Zeroizing};

use crate::harness::{
    ARRAY, CHOICE_ALGEBRA, Counts, EQ, ORDER, SECRET, SELECT, SLICE_EQ, WIPE_SLICES, WIPE_VALUES,
    WIPE_VEC_STRING, ZERO_TEST, agree, equal,
};
use crate::input::Input;

pub fn run(input: &Input, counts: &mut Counts) {
    eq(input, counts);
    order(input, counts);
    select(input, counts);
    choice_algebra(input, counts);
    zero_test(input, counts);
    slice_eq(input, counts);
    array(input, counts);
    wipe_values(input, counts);
    wipe_vec_string(input, counts);
    wipe_slices(input, counts);
    secret(input, counts);
}

pub fn ours(choice: Choice) -> u8 {
    u8::from(choice.to_bool())
}

#[cfg(feature = "oracle")]
pub fn theirs(choice: subtle::Choice) -> u8 {
    choice.unwrap_u8()
}

#[cfg(feature = "oracle")]
pub fn subtle_choice(bit: bool) -> subtle::Choice {
    subtle::Choice::from(u8::from(bit))
}

pub fn our_choice(bit: bool) -> Choice {
    Choice::from_bit(u64::from(bit))
}

macro_rules! each_width {
    ($m:ident, $input:expr, $counts:expr) => {
        $m!($input, $counts, u8, i8);
        $m!($input, $counts, u16, i16);
        $m!($input, $counts, u32, i32);
        $m!($input, $counts, u64, i64);
    };
}

fn eq(input: &Input, counts: &mut Counts) {
    macro_rules! width {
        ($input:expr, $counts:expr, $u:ty, $s:ty) => {{
            let (a, b) = ($input.a as $u, $input.b as $u);
            let (x, y) = (a.cast_signed(), b.cast_signed());
            let mine = [
                ours(a.ct_eq(&b)),
                ours(a.ct_ne(&b)),
                ours(x.ct_eq(&y)),
                ours(x.ct_ne(&y)),
            ];
            let oracle = oracle_or!(
                [
                    theirs(subtle::ConstantTimeEq::ct_eq(&a, &b)),
                    theirs(subtle::ConstantTimeEq::ct_ne(&a, &b)),
                    theirs(subtle::ConstantTimeEq::ct_eq(&x, &y)),
                    theirs(subtle::ConstantTimeEq::ct_ne(&x, &y)),
                ],
                mine
            );
            let native = [a == b, a != b, x == y, x != y].map(u8::from);
            agree($counts, EQ, "subtle", &mine, &oracle);
            agree($counts, EQ, "==", &mine, &native);
        }};
    }
    counts.evaluated(EQ);
    each_width!(width, input, counts);
    let (a, b) = (input.a, input.b);
    let mine = [ours(a.ct_eq(&b)), ours(a.ct_ne(&b))];
    let oracle = oracle_or!(
        [
            theirs(subtle::ConstantTimeEq::ct_eq(&a, &b)),
            theirs(subtle::ConstantTimeEq::ct_ne(&a, &b)),
        ],
        mine
    );
    agree(counts, EQ, "subtle", &mine, &oracle);
    agree(
        counts,
        EQ,
        "==",
        &mine,
        &[u8::from(a == b), u8::from(a != b)],
    );
}

fn order(input: &Input, counts: &mut Counts) {
    macro_rules! width {
        ($input:expr, $counts:expr, $u:ty, $s:ty) => {{
            let (a, b) = ($input.a as $u, $input.b as $u);
            let mine = [
                ours(a.ct_lt(&b)),
                ours(a.ct_gt(&b)),
                ours(a.ct_le(&b)),
                ours(a.ct_ge(&b)),
            ];
            let oracle = oracle_or!(
                [
                    theirs(subtle::ConstantTimeLess::ct_lt(&a, &b)),
                    theirs(subtle::ConstantTimeGreater::ct_gt(&a, &b)),
                    1 - theirs(subtle::ConstantTimeGreater::ct_gt(&a, &b)),
                    1 - theirs(subtle::ConstantTimeLess::ct_lt(&a, &b)),
                ],
                mine
            );
            let native = [a < b, a > b, a <= b, a >= b].map(u8::from);
            agree($counts, ORDER, "subtle", &mine, &oracle);
            agree($counts, ORDER, "<", &mine, &native);
        }};
    }
    counts.evaluated(ORDER);
    each_width!(width, input, counts);
    let (a, b) = (input.a as usize, input.b as usize);
    let mine = [ours(a.ct_lt(&b)), ours(a.ct_ge(&b))];
    equal(ORDER, "<", &mine, &[u8::from(a < b), u8::from(a >= b)]);
}

#[cfg(feature = "oracle")]
macro_rules! subtle_selects {
    ($a:expr, $b:expr, $c:expr, $u:ty, $s:ty) => {{
        let (a, b, c) = ($a, $b, subtle_choice($c));
        let (mut ta, mut tb) = (a, b);
        <$u>::conditional_swap(&mut ta, &mut tb, c);
        let mut tassign = a;
        tassign.conditional_assign(&b, c);
        let tsigned = <$s>::conditional_select(&a.cast_signed(), &b.cast_signed(), c);
        [
            <$u>::conditional_select(&a, &b, c),
            ta,
            tb,
            tassign,
            tsigned.cast_unsigned(),
        ]
    }};
}

fn select(input: &Input, counts: &mut Counts) {
    macro_rules! width {
        ($input:expr, $counts:expr, $u:ty, $s:ty) => {{
            let c = $input.choice;
            {
                let (a, b) = ($input.a as $u, $input.b as $u);
                let (mut ma, mut mb) = (a, b);
                <$u>::ct_swap(&mut ma, &mut mb, our_choice(c));
                let mut massign = a;
                massign.ct_assign(&b, our_choice(c));
                let signed = <$s>::ct_select(&a.cast_signed(), &b.cast_signed(), our_choice(c));
                let mine = [
                    <$u>::ct_select(&a, &b, our_choice(c)),
                    ma,
                    mb,
                    massign,
                    signed.cast_unsigned(),
                ];
                let oracle = oracle_or!(subtle_selects!(a, b, c, $u, $s), mine);
                let picked = if c { b } else { a };
                let other = if c { a } else { b };
                let native = [picked, picked, other, picked, picked];
                let bytes =
                    |v: [$u; 5]| -> Vec<u8> { v.iter().flat_map(|w| w.to_le_bytes()).collect() };
                agree($counts, SELECT, "subtle", &bytes(mine), &bytes(oracle));
                agree($counts, SELECT, "if", &bytes(mine), &bytes(native));
            }
        }};
    }
    counts.evaluated(SELECT);
    each_width!(width, input, counts);
    let chosen = input.choice;
    let (a, b) = (input.a, input.b);
    let mine = u128::ct_select(&a, &b, our_choice(chosen));
    let oracle = oracle_or!(
        u128::conditional_select(&a, &b, subtle_choice(chosen)),
        mine
    );
    agree(
        counts,
        SELECT,
        "subtle",
        &mine.to_le_bytes(),
        &oracle.to_le_bytes(),
    );
    let (first, second) = (input.a as usize, input.b as usize);
    let mine = usize::ct_select(&first, &second, our_choice(chosen));
    equal(
        SELECT,
        "if",
        &mine.to_le_bytes(),
        &(if chosen { second } else { first }).to_le_bytes(),
    );
    let mine = our_choice(chosen).select(a as u64, b as u64);
    agree(
        counts,
        SELECT,
        "if",
        &mine.to_le_bytes(),
        &(if chosen { b as u64 } else { a as u64 }).to_le_bytes(),
    );
}

fn choice_algebra(input: &Input, counts: &mut Counts) {
    counts.evaluated(CHOICE_ALGEBRA);
    let (left, right) = (input.choice, input.a & 1 == 1);
    let (x, y) = (our_choice(left), our_choice(right));
    let mine = [
        ours(x & y),
        ours(x | y),
        ours(x ^ y),
        ours(!x),
        ours(x.ct_eq(&y)),
        ours(Choice::ct_select(&x, &y, our_choice(input.b & 1 == 1))),
        ours(Choice::from_mask(x.mask())),
        ours(Choice::from_eq(input.a as u64, input.b as u64)),
        ours(Choice::from_lt(input.a as u64, input.b as u64)),
    ];
    let oracle = oracle_or!(
        {
            let (s, t) = (subtle_choice(left), subtle_choice(right));
            [
                theirs(s & t),
                theirs(s | t),
                theirs(s ^ t),
                theirs(!s),
                theirs(subtle::ConstantTimeEq::ct_eq(&s, &t)),
                theirs(subtle::Choice::conditional_select(
                    &s,
                    &t,
                    subtle_choice(input.b & 1 == 1),
                )),
                theirs(s),
                theirs(subtle::ConstantTimeEq::ct_eq(
                    &(input.a as u64),
                    &(input.b as u64),
                )),
                theirs(subtle::ConstantTimeLess::ct_lt(
                    &(input.a as u64),
                    &(input.b as u64),
                )),
            ]
        },
        mine
    );
    agree(counts, CHOICE_ALGEBRA, "subtle", &mine, &oracle);
    let masks = [x.mask(), (!x).mask()];
    let native = [
        if left { u64::MAX } else { 0 },
        if left { 0 } else { u64::MAX },
    ];
    agree(
        counts,
        CHOICE_ALGEBRA,
        "mask",
        &masks.map(u64::to_le_bytes).concat(),
        &native.map(u64::to_le_bytes).concat(),
    );
}

fn zero_test(input: &Input, counts: &mut Counts) {
    counts.evaluated(ZERO_TEST);
    for word in [
        input.a as u64,
        input.b as u64,
        input.a as u64 ^ input.b as u64,
    ] {
        let mine = [
            ours(Choice::from_zero(word)),
            ours(Choice::from_nonzero(word)),
        ];
        let oracle = oracle_or!(
            [
                theirs(subtle::ConstantTimeEq::ct_eq(&word, &0)),
                theirs(subtle::ConstantTimeEq::ct_ne(&word, &0)),
            ],
            mine
        );
        agree(counts, ZERO_TEST, "subtle", &mine, &oracle);
    }
}

fn slice_eq(input: &Input, counts: &mut Counts) {
    counts.evaluated(SLICE_EQ);
    let (a, b) = (input.first.as_slice(), input.second.as_slice());
    let mine = [
        ours(a.ct_eq(b)),
        ours(a.ct_ne(b)),
        u8::from(a.ct_difference(b) == 0),
    ];
    let oracle = oracle_or!(
        [
            theirs(subtle::ConstantTimeEq::ct_eq(a, b)),
            theirs(subtle::ConstantTimeEq::ct_ne(a, b)),
            u8::from(a == b),
        ],
        mine
    );
    agree(counts, SLICE_EQ, "subtle", &mine, &oracle);
    agree(counts, SLICE_EQ, "==", &mine[..1], &[u8::from(a == b)]);
}

fn array(input: &Input, counts: &mut Counts) {
    counts.evaluated(ARRAY);
    let a = [input.a as u64, (input.a >> 64) as u64, 7, input.b as u64];
    let b = [input.b as u64, (input.b >> 64) as u64, 7, input.b as u64];
    let c = input.choice;
    let picked = <[u64; 4]>::ct_select(&a, &b, our_choice(c));
    let oracle = oracle_or!(
        <[u64; 4]>::conditional_select(&a, &b, subtle_choice(c)),
        picked
    );
    let bytes = |v: [u64; 4]| v.map(u64::to_le_bytes).concat();
    agree(counts, ARRAY, "subtle", &bytes(picked), &bytes(oracle));
    let mine = [ours(a.ct_eq(&b)), ours(a.ct_ne(&b))];
    let oracle = oracle_or!(
        [
            theirs(subtle::ConstantTimeEq::ct_eq(&a[..], &b[..])),
            theirs(subtle::ConstantTimeEq::ct_ne(&a[..], &b[..])),
        ],
        mine
    );
    agree(counts, ARRAY, "subtle", &mine, &oracle);
}

fn padded<const N: usize>(octets: &[u8]) -> [u8; N] {
    let mut out = [0x5a; N];
    let n = octets.len().min(N);
    out[..n].copy_from_slice(&octets[..n]);
    out
}

type Values = ([u8; 37], [u32; 5], [u64; 3], u128, Option<[u8; 8]>);

fn wipe_values(input: &Input, counts: &mut Counts) {
    counts.evaluated(WIPE_VALUES);
    let octets: [u8; 37] = padded(&input.first);
    let words: [u32; 5] = core::array::from_fn(|i| u32::from_le_bytes(padded(&octets[4 * i..])));
    let doubles = [input.a as u64, input.b as u64, !(input.a as u64)];
    let mut mine = (
        octets,
        words,
        doubles,
        input.a,
        Some(padded::<8>(&input.second)),
    );
    #[cfg(feature = "oracle")]
    let mut oracle = mine;
    mine.0.wipe();
    mine.1.wipe();
    mine.2.wipe();
    mine.3.wipe();
    mine.4.wipe();
    #[cfg(feature = "oracle")]
    {
        oracle.0.zeroize();
        oracle.1.zeroize();
        oracle.2.zeroize();
        oracle.3.zeroize();
        oracle.4.zeroize();
    }
    let bytes = |v: &Values| -> Vec<u8> {
        [
            v.0.to_vec(),
            v.1.iter().flat_map(|w| w.to_le_bytes()).collect(),
            v.2.iter().flat_map(|w| w.to_le_bytes()).collect(),
            v.3.to_le_bytes().to_vec(),
            v.4.map_or_else(|| vec![0xee], |o| o.to_vec()),
        ]
        .concat()
    };
    agree(
        counts,
        WIPE_VALUES,
        "zeroize",
        &bytes(&mine),
        &bytes(oracle_or!(&oracle, &mine)),
    );
    let mut pair = (input.a as u8, input.b as u64);
    pair.wipe();
    agree(counts, WIPE_VALUES, "zero", &[pair.0], &[0]);
    agree(counts, WIPE_VALUES, "zero", &pair.1.to_le_bytes(), &[0; 8]);
    let ascii: String = input
        .first
        .iter()
        .map(|&b| char::from(b'a' + b % 26))
        .collect();
    let mut ms = ascii.clone();
    ms.as_mut_str().wipe();
    let ts = oracle_or!(
        {
            let mut ts = ascii;
            ts.as_mut_str().zeroize();
            ts
        },
        ms.clone()
    );
    agree(counts, WIPE_VALUES, "zeroize", ms.as_bytes(), ts.as_bytes());
}

fn lengths(lengths: &[usize]) -> Vec<u8> {
    lengths
        .iter()
        .flat_map(|&length| (length as u64).to_le_bytes())
        .collect()
}

fn allocation<T: Copy>(v: &mut Vec<T>, to_bytes: impl Fn(T) -> Vec<u8>) -> Vec<u8> {
    let mut out = lengths(&[v.len(), v.capacity()]);
    for &x in v.iter() {
        out.extend(to_bytes(x));
    }
    for slot in v.spare_capacity_mut() {
        #[expect(unsafe_code, reason = "reading the spare capacity both wipes zeroed")]
        // SAFETY: both crates write zeros to every octet of the spare capacity, and every bit
        // pattern is a valid `u8`, `u32` or `u64`.
        let x = unsafe { MaybeUninit::assume_init(*slot) };
        out.extend(to_bytes(x));
    }
    out
}

#[expect(
    clippy::disallowed_methods,
    reason = "the wipe must clear spare capacity, and the fuzz input bounds it"
)]
fn wipe_vec_string(input: &Input, counts: &mut Counts) {
    counts.evaluated(WIPE_VEC_STRING);
    let mut mine: Vec<u8> = Vec::with_capacity(input.first.len() + input.spare);
    mine.extend_from_slice(&input.first);
    #[cfg(feature = "oracle")]
    let capacity = mine.capacity();
    mine.wipe();
    let octet = |b: u8| vec![b];
    let wiped = allocation(&mut mine, octet);
    let oracle = oracle_or!(
        {
            let mut oracle = Vec::with_capacity(capacity);
            oracle.extend_from_slice(&input.first);
            oracle.zeroize();
            allocation(&mut oracle, octet)
        },
        wiped.clone()
    );
    agree(counts, WIPE_VEC_STRING, "zeroize", &wiped, &oracle);

    let words: Vec<u32> = input
        .second
        .iter()
        .map(|&b| u32::from(b) << 24 | 1)
        .collect();
    let mut mine = Vec::with_capacity(words.len() + input.spare / 4);
    mine.extend_from_slice(&words);
    #[cfg(feature = "oracle")]
    let capacity = mine.capacity();
    mine.wipe();
    let word = |w: u32| w.to_le_bytes().to_vec();
    let wiped = allocation(&mut mine, word);
    let oracle = oracle_or!(
        {
            let mut oracle = Vec::with_capacity(capacity);
            oracle.extend_from_slice(&words);
            oracle.zeroize();
            allocation(&mut oracle, word)
        },
        wiped.clone()
    );
    agree(counts, WIPE_VEC_STRING, "zeroize", &wiped, &oracle);

    let text: String = input
        .first
        .iter()
        .map(|&b| char::from(b'A' + b % 26))
        .collect();
    let mut ms = text.clone();
    ms.wipe();
    let wiped = lengths(&[ms.len(), ms.capacity()]);
    let oracle = oracle_or!(
        {
            let mut ts = text.clone();
            ts.zeroize();
            lengths(&[ts.len(), ts.capacity()])
        },
        wiped.clone()
    );
    agree(counts, WIPE_VEC_STRING, "zeroize", &wiped, &oracle);

    let mut secret = Secret::new(input.first.clone());
    secret.wipe();
    let wiped = lengths(&[secret.len(), secret.capacity()]);
    let oracle = oracle_or!(
        {
            let mut wrapped = Zeroizing::new(input.first.clone());
            wrapped.zeroize();
            lengths(&[wrapped.len(), wrapped.capacity()])
        },
        wiped.clone()
    );
    agree(counts, WIPE_VEC_STRING, "zeroize", &wiped, &oracle);
}

macro_rules! wiped_slices {
    ($input:expr, $counts:expr, $($item:expr),* $(,)?) => {$({
        let mut mine: Vec<_> = $input.first.iter().map($item).collect();
        #[cfg(feature = "oracle")]
        let mut oracle = mine.clone();
        mine.as_mut_slice().wipe();
        #[cfg(feature = "oracle")]
        oracle.as_mut_slice().zeroize();
        agree(
            $counts,
            WIPE_SLICES,
            "zeroize",
            format!("{mine:?}").as_bytes(),
            format!("{:?}", oracle_or!(&oracle, &mine)).as_bytes(),
        );
    })*};
}

fn wipe_slices(input: &Input, counts: &mut Counts) {
    counts.evaluated(WIPE_SLICES);
    let word = input.a;
    wiped_slices!(
        input,
        counts,
        |&b| b | 0x80,
        |&b| u16::from(b) | 0x8000,
        |&b| u32::from(b) ^ word as u32,
        |&b| u64::from(b) ^ word as u64,
        |&b| u128::from(b) ^ word,
        |&b| usize::from(b) | 0x100,
        |&b| b.cast_signed(),
        |&b| i16::from(b) - 0x100,
        |&b| i32::from(b) - 0x100,
        |&b| i64::from(b) - 0x100,
        |&b| i128::from(b) - 0x100,
        |&b| isize::from(b) - 0x100,
        |&b| b & 1 == 0,
        |&b| char::from(b),
    );
    let mut rows: Vec<[[u8; 11]; 2]> = input.first.iter().map(|&b| [[b; 11]; 2]).collect();
    rows.as_mut_slice().wipe();
    agree(
        counts,
        WIPE_SLICES,
        "default",
        rows.as_flattened().as_flattened(),
        &vec![0; 22 * input.first.len()],
    );
    let mut triple = (word as u8, [word as u64; 2], char::from(word as u8));
    triple.wipe();
    agree(
        counts,
        WIPE_SLICES,
        "default",
        format!("{triple:?}").as_bytes(),
        format!("{:?}", (0u8, [0u64; 2], '\0')).as_bytes(),
    );
    let mut nested = vec![input.first.clone(), input.second.clone()];
    nested.wipe();
    agree(
        counts,
        WIPE_SLICES,
        "default",
        &lengths(&[nested.len()]),
        &lengths(&[0]),
    );
}

fn secret(input: &Input, counts: &mut Counts) {
    counts.evaluated(SECRET);
    let (first, second) = (&input.first, &input.second);
    let mut mine = Secret::new(first.clone());
    agree(counts, SECRET, "value", mine.as_ref(), first);
    let copy = mine.clone();
    agree(counts, SECRET, "value", &copy, first);
    agree(
        counts,
        SECRET,
        "==",
        &[
            u8::from(copy == mine),
            u8::from(copy == Secret::new(second.clone())),
        ],
        &[1, u8::from(first == second)],
    );
    mine.clone_from(&Secret::from(second.clone()));
    mine.push(0x5a);
    agree(
        counts,
        SECRET,
        "value",
        &mine,
        &[second.as_slice(), &[0x5a]].concat(),
    );
    agree(
        counts,
        SECRET,
        "redacted",
        format!("{mine:?}").as_bytes(),
        b"Secret { .. }",
    );
    agree(
        counts,
        SECRET,
        "default",
        &Secret::<[u8; 4]>::default()[..],
        &[0; 4],
    );
}
