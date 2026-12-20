const UPPER_DIGITS: &[u8; 16] = b"0123456789ABCDEF";
const ESCAPED_BYTES: usize = 3;

fn is_plain(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || matches!(byte, b'*' | b'-' | b'.' | b'_')
}

fn push_component(out: &mut Vec<u8>, text: &str) {
    for &byte in text.as_bytes() {
        if is_plain(byte) {
            out.push(byte);
        } else if byte == b' ' {
            out.push(b'+');
        } else {
            let digit = |nibble: u8| {
                UPPER_DIGITS
                    .get(usize::from(nibble))
                    .copied()
                    .unwrap_or(b'0')
            };
            let (high, low) = (digit(byte >> 4), digit(byte & 0x0f));
            out.extend_from_slice(&[b'%', high, low]);
        }
    }
}

pub fn encoded_len(pairs: &[(&str, &str)]) -> usize {
    let escaped = |text: &str| {
        text.bytes()
            .map(|byte| {
                if is_plain(byte) || byte == b' ' {
                    1
                } else {
                    ESCAPED_BYTES
                }
            })
            .sum::<usize>()
    };
    let separators = 2 * pairs.len();
    let text: usize = pairs
        .iter()
        .map(|(key, value)| escaped(key) + escaped(value))
        .sum();
    text + separators.saturating_sub(1)
}

pub fn encode(pairs: &[(&str, &str)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(encoded_len(pairs));
    for (index, (key, value)) in pairs.iter().enumerate() {
        if index > 0 {
            out.push(b'&');
        }
        push_component(&mut out, key);
        out.push(b'=');
        push_component(&mut out, value);
    }
    assert_eq!(
        out.len(),
        encoded_len(pairs),
        "the length counts every byte"
    );
    out
}
