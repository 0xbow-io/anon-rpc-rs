use core::hint::black_box;

use ct_choice::{Choice, CtEq, CtOrd, CtSelect};

macro_rules! probes {
    ($($word:ty => $eq:ident, $ne:ident, $select:ident, $swap:ident;)*) => {$(
        #[inline(never)]
        fn $eq(a: $word, b: $word) -> Choice {
            a.ct_eq(&b)
        }

        #[inline(never)]
        fn $ne(a: $word, b: $word) -> Choice {
            a.ct_ne(&b)
        }

        #[inline(never)]
        fn $select(a: $word, b: $word, choice: Choice) -> $word {
            <$word>::ct_select(&a, &b, choice)
        }

        #[inline(never)]
        fn $swap(a: &mut $word, b: &mut $word, choice: Choice) {
            <$word>::ct_swap(a, b, choice);
        }
    )*};
}

probes! {
    u8 => probe_eq_u8, probe_ne_u8, probe_select_u8, probe_swap_u8;
    u16 => probe_eq_u16, probe_ne_u16, probe_select_u16, probe_swap_u16;
    u32 => probe_eq_u32, probe_ne_u32, probe_select_u32, probe_swap_u32;
    u64 => probe_eq_u64, probe_ne_u64, probe_select_u64, probe_swap_u64;
    u128 => probe_eq_u128, probe_ne_u128, probe_select_u128, probe_swap_u128;
    usize => probe_eq_usize, probe_ne_usize, probe_select_usize, probe_swap_usize;
    i8 => probe_eq_i8, probe_ne_i8, probe_select_i8, probe_swap_i8;
    i16 => probe_eq_i16, probe_ne_i16, probe_select_i16, probe_swap_i16;
    i32 => probe_eq_i32, probe_ne_i32, probe_select_i32, probe_swap_i32;
    i64 => probe_eq_i64, probe_ne_i64, probe_select_i64, probe_swap_i64;
    Choice => probe_eq_choice, probe_ne_choice, probe_select_choice, probe_swap_choice;
    [u64; 4] => probe_eq_u64x4, probe_ne_u64x4, probe_select_u64x4, probe_swap_u64x4;
    [u8; 32] => probe_eq_u8x32, probe_ne_u8x32, probe_select_u8x32, probe_swap_u8x32;
}

macro_rules! order_probes {
    ($($word:ty => $lt:ident, $gt:ident, $le:ident, $ge:ident;)*) => {$(
        #[inline(never)]
        fn $lt(a: $word, b: $word) -> Choice {
            a.ct_lt(&b)
        }

        #[inline(never)]
        fn $gt(a: $word, b: $word) -> Choice {
            a.ct_gt(&b)
        }

        #[inline(never)]
        fn $le(a: $word, b: $word) -> Choice {
            a.ct_le(&b)
        }

        #[inline(never)]
        fn $ge(a: $word, b: $word) -> Choice {
            a.ct_ge(&b)
        }
    )*};
}

order_probes! {
    u8 => probe_lt_u8, probe_gt_u8, probe_le_u8, probe_ge_u8;
    u16 => probe_lt_u16, probe_gt_u16, probe_le_u16, probe_ge_u16;
    u32 => probe_lt_u32, probe_gt_u32, probe_le_u32, probe_ge_u32;
    u64 => probe_lt_u64, probe_gt_u64, probe_le_u64, probe_ge_u64;
    usize => probe_lt_usize, probe_gt_usize, probe_le_usize, probe_ge_usize;
}

#[inline(never)]
fn probe_eq_slice(a: &[u8], b: &[u8]) -> Choice {
    a.ct_eq(b)
}

#[inline(never)]
fn probe_assign_u64x4(a: &mut [u64; 4], b: &[u64; 4], choice: Choice) {
    a.ct_assign(b, choice);
}

#[inline(never)]
fn probe_from_bit(bit: u64) -> Choice {
    Choice::from_bit(bit)
}

#[inline(never)]
fn probe_from_bool(value: bool) -> Choice {
    Choice::from_bool(value)
}

#[inline(never)]
fn probe_from_mask(mask: u64) -> Choice {
    Choice::from_mask(mask)
}

#[inline(never)]
fn probe_from_nonzero(word: u64) -> Choice {
    Choice::from_nonzero(word)
}

#[inline(never)]
fn probe_from_zero(word: u64) -> Choice {
    Choice::from_zero(word)
}

#[inline(never)]
fn probe_from_eq(a: u64, b: u64) -> Choice {
    Choice::from_eq(a, b)
}

#[inline(never)]
fn probe_from_lt(a: u64, b: u64) -> Choice {
    Choice::from_lt(a, b)
}

#[inline(never)]
fn probe_choice_select(choice: Choice, if_false: u64, if_true: u64) -> u64 {
    choice.select(if_false, if_true)
}

#[inline(never)]
fn probe_choice_algebra(a: Choice, b: Choice, c: Choice) -> u64 {
    let mut d = (a & b) | (!c ^ a);
    d &= b.or(c);
    d |= a.and(c.complement());
    d ^= b.xor(c);
    d.mask()
}

#[inline(never)]
fn probe_to_bool(choice: Choice) -> bool {
    choice.to_bool()
}

#[inline(never)]
fn probe_into_bool(choice: Choice) -> bool {
    bool::from(choice)
}

#[expect(clippy::cast_possible_truncation, reason = "test values of each width")]
#[expect(clippy::cast_possible_wrap, reason = "test values of each width")]
fn main() {
    let a = black_box(0x0123_4567_89ab_cdefu64);
    let b = black_box(0xfedc_ba98_7654_3210u64);
    let c = black_box(Choice::from_bit(a & 1));
    macro_rules! run {
        ($($word:ty => $eq:ident, $ne:ident, $select:ident, $swap:ident, $value:expr;)*) => {$(
            let (mut x, mut y): ($word, $word) = (black_box($value(a)), black_box($value(b)));
            black_box($eq(x, y));
            black_box($ne(x, y));
            black_box($select(x, y, c));
            $swap(&mut x, &mut y, c);
            black_box((x, y));
        )*};
    }
    {
        run! {
            u8 => probe_eq_u8, probe_ne_u8, probe_select_u8, probe_swap_u8, |w: u64| w as u8;
            u16 => probe_eq_u16, probe_ne_u16, probe_select_u16, probe_swap_u16, |w: u64| w as u16;
            u32 => probe_eq_u32, probe_ne_u32, probe_select_u32, probe_swap_u32, |w: u64| w as u32;
            u64 => probe_eq_u64, probe_ne_u64, probe_select_u64, probe_swap_u64, |w: u64| w;
            u128 => probe_eq_u128, probe_ne_u128, probe_select_u128, probe_swap_u128,
                |w: u64| u128::from(w) << 3;
            usize => probe_eq_usize, probe_ne_usize, probe_select_usize, probe_swap_usize,
                |w: u64| w as usize;
            i8 => probe_eq_i8, probe_ne_i8, probe_select_i8, probe_swap_i8, |w: u64| w as i8;
            i16 => probe_eq_i16, probe_ne_i16, probe_select_i16, probe_swap_i16, |w: u64| w as i16;
            i32 => probe_eq_i32, probe_ne_i32, probe_select_i32, probe_swap_i32, |w: u64| w as i32;
            i64 => probe_eq_i64, probe_ne_i64, probe_select_i64, probe_swap_i64, |w: u64| w as i64;
            Choice => probe_eq_choice, probe_ne_choice, probe_select_choice, probe_swap_choice,
                |w: u64| Choice::from_bit(w >> 63);
            [u64; 4] => probe_eq_u64x4, probe_ne_u64x4, probe_select_u64x4, probe_swap_u64x4,
                |w: u64| [w; 4];
            [u8; 32] => probe_eq_u8x32, probe_ne_u8x32, probe_select_u8x32, probe_swap_u8x32,
                |w: u64| [w as u8; 32];
        }
    }
    macro_rules! order {
        ($($word:ty => $lt:ident, $gt:ident, $le:ident, $ge:ident, $value:expr;)*) => {$(
            let (x, y): ($word, $word) = (black_box($value(a)), black_box($value(b)));
            black_box(($lt(x, y), $gt(x, y), $le(x, y), $ge(x, y)));
        )*};
    }
    order! {
        u8 => probe_lt_u8, probe_gt_u8, probe_le_u8, probe_ge_u8, |w: u64| w as u8;
        u16 => probe_lt_u16, probe_gt_u16, probe_le_u16, probe_ge_u16, |w: u64| w as u16;
        u32 => probe_lt_u32, probe_gt_u32, probe_le_u32, probe_ge_u32, |w: u64| w as u32;
        u64 => probe_lt_u64, probe_gt_u64, probe_le_u64, probe_ge_u64, |w: u64| w;
        usize => probe_lt_usize, probe_gt_usize, probe_le_usize, probe_ge_usize, |w: u64| w as usize;
    }
    let octets = black_box([0x5au8; 48]);
    black_box(probe_eq_slice(&octets[..black_box(40)], &octets[8..]));
    let mut words = black_box([a; 4]);
    probe_assign_u64x4(&mut words, &black_box([b; 4]), c);
    black_box(words);
    black_box(probe_from_bit(black_box(a & 1)));
    black_box(probe_from_bool(black_box(a & 1 == 1)));
    black_box(probe_from_mask(black_box((a & 1).wrapping_neg())));
    black_box(probe_from_nonzero(a));
    black_box(probe_from_zero(a));
    black_box(probe_from_eq(a, b));
    black_box(probe_from_lt(a, b));
    black_box(probe_choice_select(c, a, b));
    black_box(probe_choice_algebra(c, !c, c));
    black_box(probe_to_bool(c));
    black_box(probe_into_bool(c));
}
