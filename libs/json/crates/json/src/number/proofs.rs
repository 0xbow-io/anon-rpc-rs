use super::{MANTISSA_BITS, PLAIN_LEAST, SHORT_DIGITS_BOUND, long_decimal, nearest_reading_back};
use crate::scan::DECIMAL_MAX;

fn off(digits: u64, scaled: u128, shift: u32) -> Option<u128> {
    let at = u128::from(digits).checked_shl(shift)?;
    (at >> shift == u128::from(digits)).then(|| at.abs_diff(scaled))
}

#[kani::proof]
fn the_nearest_decimal_reads_back() {
    let scaled = kani::any_where(|&scaled: &u128| scaled < 1 << 127);
    let shift = kani::any_where(|&shift: &u32| shift < 128);
    let five = kani::any_where(|&five: &u128| five < 1 << 127);
    let odd: bool = kani::any();
    let reads_back = |digits: u64| {
        off(digits, scaled, shift).is_some_and(|off| off < five || (off == five && !odd))
    };
    let nearer = |other: Option<u64>, than: Option<u128>| {
        other.is_some_and(|other| {
            off(other, scaled, shift)
                .zip(than)
                .is_some_and(|(near, than)| near < than || (near == than && other % 2 == 0))
        })
    };
    match nearest_reading_back(scaled, shift, five, odd) {
        Some(digits) => {
            assert!(reads_back(digits), "the decimal reads back");
            let near = off(digits, scaled, shift);
            assert!(
                !nearer(digits.checked_sub(1), near) && !nearer(digits.checked_add(1), near),
                "the nearest decimal, the even one of two"
            );
            kani::cover!(digits % 2 == 1, "an odd decimal");
        }
        None => {
            let below = u64::try_from(scaled >> shift)
                .ok()
                .filter(|&below| below < u64::MAX);
            if let Some(below) = below {
                assert!(
                    !reads_back(below) && !reads_back(below + 1),
                    "no decimal reads back"
                );
            }
            kani::cover!(below.is_some(), "no decimal reads back");
        }
    }
}

fn twos(bits: u64) -> i32 {
    i32::try_from(bits >> MANTISSA_BITS).unwrap_or_default() - 1023
}

fn any_passed(places: u32) -> u64 {
    let bits = kani::any_where(|&bits: &u64| {
        (PLAIN_LEAST.to_bits()..SHORT_DIGITS_BOUND.to_bits()).contains(&bits)
    });
    let most = 14 - ((twos(bits) * 1233) >> 12);
    let places = i32::try_from(places).unwrap_or_default();
    kani::assume(places >= most && places <= most + 2);
    bits
}

fn the_slow_path_at(places: u32) {
    assert!(places as usize <= DECIMAL_MAX);
    let bits = any_passed(places);
    let fraction = bits & ((1 << MANTISSA_BITS) - 1);
    let answer = long_decimal(f64::from_bits(bits), places as usize);
    if fraction == 0 {
        assert_eq!(answer, None, "a power of two goes the slow way");
    }
    if let Some((_, at)) = answer {
        assert_eq!(at, places as usize, "a decimal of those places");
    }
    kani::cover!(answer.is_some(), "a decimal that reads back");
    kani::cover!(
        fraction != 0 && answer.is_none(),
        "no decimal of those places reads back"
    );
}

#[kani::proof]
fn long_decimal_past_20_places_is_the_slow_path() {
    let places = kani::any_where(|&places: &u32| places > 20 && places <= 22);
    let bits = any_passed(places);
    assert_eq!(long_decimal(f64::from_bits(bits), places as usize), None);
}

macro_rules! slow_path_at {
    ($($name:ident: $places:expr;)*) => {
        $(
            #[kani::proof]
            fn $name() {
                the_slow_path_at($places);
            }
        )*
    };
}

slow_path_at! {
    long_decimal_at_0_places_is_the_slow_path: 0;
    long_decimal_at_1_place_is_the_slow_path: 1;
    long_decimal_at_2_places_is_the_slow_path: 2;
    long_decimal_at_3_places_is_the_slow_path: 3;
    long_decimal_at_4_places_is_the_slow_path: 4;
    long_decimal_at_5_places_is_the_slow_path: 5;
    long_decimal_at_6_places_is_the_slow_path: 6;
    long_decimal_at_7_places_is_the_slow_path: 7;
    long_decimal_at_8_places_is_the_slow_path: 8;
    long_decimal_at_9_places_is_the_slow_path: 9;
    long_decimal_at_10_places_is_the_slow_path: 10;
    long_decimal_at_11_places_is_the_slow_path: 11;
    long_decimal_at_12_places_is_the_slow_path: 12;
    long_decimal_at_13_places_is_the_slow_path: 13;
    long_decimal_at_14_places_is_the_slow_path: 14;
    long_decimal_at_15_places_is_the_slow_path: 15;
    long_decimal_at_16_places_is_the_slow_path: 16;
    long_decimal_at_17_places_is_the_slow_path: 17;
    long_decimal_at_18_places_is_the_slow_path: 18;
    long_decimal_at_19_places_is_the_slow_path: 19;
    long_decimal_at_20_places_is_the_slow_path: 20;
}
