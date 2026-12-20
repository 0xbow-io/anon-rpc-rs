#![expect(
    clippy::cast_possible_truncation,
    reason = "each canary takes the low bits of the input's 128-bit words"
)]

use ct_base64::Encoding as _;
use ct_choice::{CtEq, CtOrd, CtSelect};
#[cfg(feature = "oracle")]
use subtle::ConditionallySelectable;

use crate::checks::{our_choice, ours};
#[cfg(feature = "oracle")]
use crate::checks::{subtle_choice, theirs};
use crate::harness::{CANARIES, Counts};
use crate::input::Input;

const SELECT_INVERTED: usize = 0;
const EQ_LOW_OCTET_ONLY: usize = 1;
const LT_SIGNED: usize = 2;
const SLICE_EQ_COMMON_PREFIX: usize = 3;
const WIPE_SKIPS_LAST: usize = 4;
const HEX_LOWER_ACCEPTS_UPPER: usize = 5;
const B64_PADDING_OPTIONAL: usize = 6;
const B64_OPTIONAL_ALWAYS_PADDED: usize = 7;
const B64_VARTIME_WRONG_TABLE: usize = 8;

const _: () = assert!(CANARIES.len() == 9, "every canary has an index above");

pub fn run(input: &Input, counts: &mut Counts) {
    select_inverted(input, counts);
    eq_low_octet_only(input, counts);
    lt_signed(input, counts);
    slice_eq_common_prefix(input, counts);
    wipe_skips_last(input, counts);
    hex_lower_accepts_upper(input, counts);
    b64_padding_optional(input, counts);
    b64_optional_always_padded(input, counts);
    b64_vartime_wrong_table(input, counts);
}

fn select_inverted(input: &Input, counts: &mut Counts) {
    let (a, b) = (input.a as u64, input.b as u64);
    let c = input.choice;
    let planted = u64::ct_select(&a, &b, !our_choice(c));
    let right = oracle_or!(
        u64::conditional_select(&a, &b, subtle_choice(c)),
        u64::ct_select(&a, &b, our_choice(c))
    );
    counts.canary(
        SELECT_INVERTED,
        a != b,
        &planted.to_le_bytes(),
        &right.to_le_bytes(),
    );
}

fn eq_low_octet_only(input: &Input, counts: &mut Counts) {
    let (a, b) = (input.a as u64, input.b as u64);
    let planted = ours((a as u8).ct_eq(&(b as u8)));
    let right = oracle_or!(
        theirs(subtle::ConstantTimeEq::ct_eq(&a, &b)),
        ours(a.ct_eq(&b))
    );
    counts.canary(
        EQ_LOW_OCTET_ONLY,
        a as u8 == b as u8 && a != b,
        &[planted],
        &[right],
    );
}

fn lt_signed(input: &Input, counts: &mut Counts) {
    let (a, b) = (input.a as u64, input.b as u64);
    let (x, y) = (a.cast_signed(), b.cast_signed());
    let planted = ours((x.cast_unsigned() ^ (1 << 63)).ct_lt(&(y.cast_unsigned() ^ (1 << 63))));
    let right = oracle_or!(
        theirs(subtle::ConstantTimeLess::ct_lt(&a, &b)),
        ours(a.ct_lt(&b))
    );
    counts.canary(LT_SIGNED, (a < b) != (x < y), &[planted], &[right]);
}

fn slice_eq_common_prefix(input: &Input, counts: &mut Counts) {
    let (a, b) = (input.first.as_slice(), input.second.as_slice());
    let n = a.len().min(b.len());
    let planted = ours(a[..n].ct_eq(&b[..n]));
    let right = oracle_or!(
        theirs(subtle::ConstantTimeEq::ct_eq(a, b)),
        ours(a.ct_eq(b))
    );
    counts.canary(
        SLICE_EQ_COMMON_PREFIX,
        a.len() != b.len() && a[..n] == b[..n],
        &[planted],
        &[right],
    );
}

fn wipe_skips_last(input: &Input, counts: &mut Counts) {
    let mut planted = input.first.clone();
    let n = planted.len().saturating_sub(1);
    ct_wipe::Wipe::wipe(&mut planted[..n]);
    let right = vec![0; input.first.len()];
    counts.canary(
        WIPE_SKIPS_LAST,
        input.first.last().is_some_and(|&b| b != 0),
        &planted,
        &right,
    );
}

fn hex_lower_accepts_upper(input: &Input, counts: &mut Counts) {
    let [_, mapped, _] = crate::hex::digit_strings(input);
    let planted = crate::hex::verdict(&ct_hex::decode(&mapped, ct_hex::Alphabet::Either));
    let right = crate::hex::verdict(&ct_hex::decode(&mapped, ct_hex::Alphabet::Lower));
    counts.canary(
        HEX_LOWER_ACCEPTS_UPPER,
        mapped.len() % 2 == 0 && mapped.iter().any(u8::is_ascii_uppercase),
        &planted,
        &right,
    );
}

fn b64_padding_optional(input: &Input, counts: &mut Counts) {
    let encoded = ct_base64::Base64::encode_string(&input.first);
    let stripped = encoded.trim_end_matches('=');
    let planted = crate::base64::verdict(&ct_base64::Base64::decode_vec(&encoded));
    let right = crate::base64::verdict(&ct_base64::Base64::decode_vec(stripped));
    counts.canary(
        B64_PADDING_OPTIONAL,
        stripped.len() < encoded.len(),
        &planted,
        &right,
    );
}

fn b64_optional_always_padded(input: &Input, counts: &mut Counts) {
    let unpadded = ct_base64::Base64Unpadded::encode_string(&input.first);
    let planted = crate::base64::verdict(&ct_base64::Base64::decode_vec(&unpadded));
    let right = crate::base64::verdict(&ct_base64::decode_padding_optional(unpadded.as_bytes()));
    counts.canary(
        B64_OPTIONAL_ALWAYS_PADDED,
        !unpadded.len().is_multiple_of(4),
        &planted,
        &right,
    );
}

fn b64_vartime_wrong_table(input: &Input, counts: &mut Counts) {
    let unpadded = ct_base64::Base64Unpadded::encode_string(&input.first);
    let planted = crate::base64::verdict(&ct_base64::vartime_decode_in_place(
        unpadded.clone().into_bytes(),
        ct_base64::Alphabet::UrlUnpadded,
    ));
    let right = crate::base64::verdict(&ct_base64::decode(
        unpadded.as_bytes(),
        ct_base64::Alphabet::StandardUnpadded,
    ));
    counts.canary(
        B64_VARTIME_WRONG_TABLE,
        unpadded
            .bytes()
            .any(|symbol| symbol == b'+' || symbol == b'/'),
        &planted,
        &right,
    );
}
