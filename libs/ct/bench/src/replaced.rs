use std::hint::black_box;

use base64_0_22::Engine as _;
use base64_0_23::Engine as _;
use base64ct::Encoding as _;
use ct_base64::Alphabet;

const MAX_LEN: usize = 1 << 21;
const GROUP_CHARS: usize = 4;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Imp {
    Ours,
    Base64ct,
    Base64_0_22,
    Base64_0_23,
}

#[derive(Clone, Copy)]
enum Form {
    TorArg,
    TorObject,
    Standard,
    StandardUnpadded,
    UrlUnpadded,
}

impl Form {
    const fn alphabet(self) -> Alphabet {
        match self {
            Self::TorObject | Self::Standard => Alphabet::Standard,
            Self::TorArg | Self::StandardUnpadded => Alphabet::StandardUnpadded,
            Self::UrlUnpadded => Alphabet::UrlUnpadded,
        }
    }
}

#[inline(never)]
fn case_ours_decode(form: Form, text: &[u8]) -> usize {
    let decoded = match form {
        Form::TorArg => ct_base64::decode_padding_optional(text),
        _ => ct_base64::decode(text, form.alphabet()),
    };
    decoded.map_or(0, |bytes| bytes.len())
}

#[inline(never)]
fn case_base64ct_decode(form: Form, text: &[u8]) -> usize {
    let text = std::str::from_utf8(text).expect("Base64 text is ASCII");
    let decoded = match form {
        Form::TorArg if text.len().is_multiple_of(GROUP_CHARS) => {
            base64ct::Base64::decode_vec(text)
        }
        Form::TorArg | Form::StandardUnpadded => base64ct::Base64Unpadded::decode_vec(text),
        Form::TorObject | Form::Standard => base64ct::Base64::decode_vec(text),
        Form::UrlUnpadded => base64ct::Base64UrlUnpadded::decode_vec(text),
    };
    decoded.map_or(0, |bytes| bytes.len())
}

#[inline(never)]
fn case_base64_0_23_decode(form: Form, text: &[u8]) -> usize {
    use base64_0_23::engine::general_purpose::{STANDARD, STANDARD_NO_PAD, URL_SAFE_NO_PAD};
    let decoded = match form {
        Form::TorObject | Form::Standard => STANDARD.decode(text),
        Form::TorArg | Form::StandardUnpadded => STANDARD_NO_PAD.decode(text),
        Form::UrlUnpadded => URL_SAFE_NO_PAD.decode(text),
    };
    decoded.map_or(0, |bytes| bytes.len())
}

#[inline(never)]
fn case_base64_0_22_decode(form: Form, text: &[u8]) -> usize {
    use base64_0_22::engine::general_purpose::{STANDARD, STANDARD_NO_PAD, URL_SAFE_NO_PAD};
    let decoded = match form {
        Form::TorObject | Form::Standard => STANDARD.decode(text),
        Form::TorArg | Form::StandardUnpadded => STANDARD_NO_PAD.decode(text),
        Form::UrlUnpadded => URL_SAFE_NO_PAD.decode(text),
    };
    decoded.map_or(0, |bytes| bytes.len())
}

#[inline(never)]
fn case_ours_encode(form: Form, bytes: &[u8]) -> usize {
    ct_base64::encode(bytes, form.alphabet()).len()
}

#[inline(never)]
fn case_base64ct_encode(form: Form, bytes: &[u8]) -> usize {
    match form.alphabet() {
        Alphabet::Standard => base64ct::Base64::encode_string(bytes).len(),
        Alphabet::StandardUnpadded => base64ct::Base64Unpadded::encode_string(bytes).len(),
        Alphabet::UrlUnpadded => base64ct::Base64UrlUnpadded::encode_string(bytes).len(),
    }
}

#[inline(never)]
fn case_base64_0_23_encode(form: Form, bytes: &[u8]) -> usize {
    use base64_0_23::engine::general_purpose::{STANDARD, STANDARD_NO_PAD, URL_SAFE_NO_PAD};
    match form.alphabet() {
        Alphabet::Standard => STANDARD.encode(bytes).len(),
        Alphabet::StandardUnpadded => STANDARD_NO_PAD.encode(bytes).len(),
        Alphabet::UrlUnpadded => URL_SAFE_NO_PAD.encode(bytes).len(),
    }
}

#[inline(never)]
fn case_base64_0_22_encode(form: Form, bytes: &[u8]) -> usize {
    use base64_0_22::engine::general_purpose::{STANDARD, STANDARD_NO_PAD, URL_SAFE_NO_PAD};
    match form.alphabet() {
        Alphabet::Standard => STANDARD.encode(bytes).len(),
        Alphabet::StandardUnpadded => STANDARD_NO_PAD.encode(bytes).len(),
        Alphabet::UrlUnpadded => URL_SAFE_NO_PAD.encode(bytes).len(),
    }
}

type Case = fn(Form, &[u8]) -> usize;

fn form(name: &str) -> Option<Form> {
    Some(match name {
        "tor-arg" => Form::TorArg,
        "tor-object" => Form::TorObject,
        "std" => Form::Standard,
        "std-nopad" => Form::StandardUnpadded,
        "url-nopad" => Form::UrlUnpadded,
        _ => return None,
    })
}

fn case(imp: Imp, decode: bool) -> Case {
    match (imp, decode) {
        (Imp::Ours, true) => case_ours_decode,
        (Imp::Base64ct, true) => case_base64ct_decode,
        (Imp::Base64_0_22, true) => case_base64_0_22_decode,
        (Imp::Base64_0_23, true) => case_base64_0_23_decode,
        (Imp::Ours, false) => case_ours_encode,
        (Imp::Base64ct, false) => case_base64ct_encode,
        (Imp::Base64_0_22, false) => case_base64_0_22_encode,
        (Imp::Base64_0_23, false) => case_base64_0_23_encode,
    }
}

pub(crate) fn run(imp: Imp, op: &str, iterations: u64) -> Option<()> {
    let (kind, len) = op.strip_prefix("r64-")?.rsplit_once('-')?;
    let len: usize = len.parse().ok().filter(|&len| len <= MAX_LEN)?;
    let (name, decode) = if let Some(name) = kind.strip_suffix("-decode") {
        (name, true)
    } else {
        (kind.strip_suffix("-encode")?, false)
    };
    let form = form(name)?;
    let bytes: Vec<u8> = (0..len)
        .map(|i| u8::try_from(crate::word(i, 13) >> 56).expect("the top octet"))
        .collect();
    let input = if decode {
        ct_base64::encode(&bytes, form.alphabet()).into_bytes()
    } else {
        bytes.clone()
    };
    let f = case(imp, decode);
    let expected = if decode { len } else { input.len().max(1) };
    assert!(
        !decode || f(form, &input) == expected,
        "the decoder restores the bytes"
    );
    for _ in 0..iterations {
        black_box(f(form, black_box(&input)));
    }
    Some(())
}
