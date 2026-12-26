use crate::counts::Counts;
use crate::{Outcome, agree};

const MAX_NUMBERS: usize = 10;

pub fn check(data: &[u8], counts: &mut Counts) {
    for bytes in data.as_chunks::<8>().0.iter().take(MAX_NUMBERS) {
        let bits = u64::from_le_bytes(*bytes);
        let bits = if bits & 1 == 0 {
            bits
        } else {
            bits >> (bits >> 58)
        };
        integers(bits, counts);
        floats(bits, counts);
    }
    let text = String::from_utf8_lossy(data);
    let codec = json::encode_string(text.as_ref());
    assert_eq!(codec, serde_json::to_string(&text).expect("a string"));
    if codec.contains('\\') {
        counts.reach("string-escaped");
    }
    counts.absorb(&codec);
}

fn same<T: json::Encode>(value: &T, serde: serde_json::Result<String>) -> String {
    let codec = json::encode_string(value);
    assert_eq!(codec, serde.expect("serde writes a number"));
    bridged(&codec);
    codec
}

fn bridged(text: &str) {
    let theirs = serde_json::from_str::<serde_json::Number>(text)
        .map(|number| serde_json::to_string(&number).expect("serde writes its number"));
    if theirs.as_deref().ok() != Some(text) {
        return;
    }
    let ours = serde_json::from_str::<json::Number>(text)
        .map(|number| serde_json::to_string(&number).expect("serde writes the codec's number"));
    assert_eq!(
        ours.as_deref().ok(),
        Some(text),
        "a number serde_json reads back reads back through the serde bridge"
    );
}

fn integers(bits: u64, counts: &mut Counts) {
    let signed = bits.cast_signed();
    counts.absorb(&same(&bits, serde_json::to_string(&bits)));
    counts.absorb(&same(&signed, serde_json::to_string(&signed)));
    assert_eq!(json::from_str::<u64>(&bits.to_string()).ok(), Some(bits));
    assert_eq!(
        json::from_str::<i64>(&signed.to_string()).ok(),
        Some(signed)
    );
    counts.reach("integer-written");
}

#[expect(
    clippy::cast_precision_loss,
    clippy::cast_possible_truncation,
    reason = "any float will do"
)]
fn floats(bits: u64, counts: &mut Counts) {
    for value in [f64::from_bits(bits), bits as f64, bits as f64 / 1e6] {
        let written = same(&value, serde_json::to_string(&value));
        if written.contains('e') {
            counts.reach("f64-scientific");
        } else if value.is_finite() {
            counts.reach("f64-plain");
        }
        let digits = value.is_finite() && written.len() > 4;
        let dropped = digits.then(|| {
            let last = written.rfind(|byte: char| byte.is_ascii_digit());
            let mut dropped = written.clone();
            dropped.remove(last.unwrap_or_default());
            agree(&Outcome::Read(dropped), &Outcome::Read(written.clone()))
        });
        counts.canary("float-digit-dropped", dropped);
        counts.absorb(&written);
    }
    tie(bits, counts);
    let narrow = f32::from_bits(bits as u32);
    counts.absorb(&same(&narrow, serde_json::to_string(&narrow)));
    counts.reach("f32-written");
}

#[expect(clippy::cast_precision_loss, reason = "a sum of 48 bits is exact")]
fn tie(bits: u64, counts: &mut Counts) {
    let value = ((1_u64 << 43) + (bits >> 22)) as f64 + (2 * (bits & 7) + 1) as f64 / 16.0;
    let written = same(&value, serde_json::to_string(&value));
    let greater = value.to_string();
    let rounded_up = (greater != written)
        .then(|| agree(&Outcome::Read(greater), &Outcome::Read(written.clone())));
    counts.canary("tie-rounded-up", rounded_up);
    counts.reach("f64-tie");
    counts.absorb(&written);
}
