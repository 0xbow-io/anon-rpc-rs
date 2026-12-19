#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidBase64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Padding {
    Required,
    Forbidden,
}

const PAD: u8 = b'=';
const NEWLINE: u8 = b'\n';
const GROUP_CHARS: usize = 4;

pub(crate) fn decode(
    text: &str,
    padding: Padding,
    skip_newlines: bool,
    out: &mut [u8],
) -> Result<usize, InvalidBase64> {
    let significant = |byte: &u8| !(skip_newlines && *byte == NEWLINE);
    let chars = text.bytes().filter(significant).count();
    let pads = trailing_pads(text, padding, skip_newlines, chars)?;
    let body_chars = chars - pads;
    if body_chars % GROUP_CHARS == 1 {
        return Err(InvalidBase64);
    }
    let mut bits: u32 = 0;
    let mut held: u32 = 0;
    let mut written: usize = 0;
    for byte in text.bytes().filter(significant).take(body_chars) {
        bits = (bits << 6) | u32::from(sextet(byte).ok_or(InvalidBase64)?);
        held += 6;
        if held >= 8 {
            held -= 8;
            let [.., octet] = (bits >> held).to_be_bytes();
            if let Some(slot) = out.get_mut(written) {
                *slot = octet;
            }
            written += 1;
            bits &= (1 << held) - 1;
        }
    }
    if bits != 0 {
        return Err(InvalidBase64);
    }
    Ok(written)
}

fn trailing_pads(
    text: &str,
    padding: Padding,
    skip_newlines: bool,
    chars: usize,
) -> Result<usize, InvalidBase64> {
    let mut tail = text
        .bytes()
        .rev()
        .filter(|byte| !(skip_newlines && *byte == NEWLINE));
    let last = tail.next();
    let before_last = tail.next();
    match padding {
        Padding::Forbidden => Ok(0),
        Padding::Required if !chars.is_multiple_of(GROUP_CHARS) => Err(InvalidBase64),
        Padding::Required => match (before_last, last) {
            (Some(PAD), Some(PAD)) => Ok(2),
            (Some(PAD), _) => Err(InvalidBase64),
            (_, Some(PAD)) => Ok(1),
            _ => Ok(0),
        },
    }
}

fn sextet(byte: u8) -> Option<u8> {
    match byte {
        b'A'..=b'Z' => Some(byte - b'A'),
        b'a'..=b'z' => Some(byte - b'a' + 26),
        b'0'..=b'9' => Some(byte - b'0' + 52),
        b'+' => Some(62),
        b'/' => Some(63),
        _ => None,
    }
}
