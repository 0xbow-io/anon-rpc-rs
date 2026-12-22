const STRING_CHARS_MAX: usize = 1 << 24;

pub(crate) fn is_index(text: &str) -> bool {
    int_digits(text)
        .is_some_and(|(value, suffix)| suffix.is_empty() && value <= u128::from(u32::MAX))
}

pub(crate) fn int_digits(text: &str) -> Option<(u128, &str)> {
    let (base, mut rest) = match text.as_bytes() {
        [b'0', b'x', ..] => (16, text.get(2..)?),
        [b'0', b'o', ..] => (8, text.get(2..)?),
        [b'0', b'b', ..] => (2, text.get(2..)?),
        [b'0'..=b'9', ..] => (10, text),
        _ => return None,
    };
    let mut value = 0u128;
    let mut has_digit = false;
    // Bound: each pass consumes one byte of `rest`.
    while let Some(&byte) = rest.as_bytes().first() {
        let digit = match byte {
            b'0'..=b'9' => byte - b'0',
            b'a'..=b'f' if base > 10 => byte - b'a' + 10,
            b'A'..=b'F' if base > 10 => byte - b'A' + 10,
            b'_' => {
                rest = rest.get(1..)?;
                continue;
            }
            b'.' | b'e' | b'E' if base == 10 => return None,
            _ => break,
        };
        if u32::from(digit) >= base {
            return None;
        }
        has_digit = true;
        value = value
            .checked_mul(u128::from(base))?
            .checked_add(u128::from(digit))?;
        rest = rest.get(1..)?;
    }
    let suffix_ok = rest.is_empty()
        || rest
            .as_bytes()
            .first()
            .is_some_and(|byte| byte.is_ascii_alphabetic() || *byte == b'_')
            && rest
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
            && rest != "_";
    (has_digit && suffix_ok).then_some((value, rest))
}

pub(crate) fn str_value(text: &str) -> Option<String> {
    if let Some(raw) = text.strip_prefix('r') {
        let hashes = raw.bytes().take_while(|&byte| byte == b'#').count();
        let body = raw.get(hashes + 1..)?;
        let close = body.rfind('"')?;
        return body.get(..close).map(str::to_owned);
    }
    let mut rest = text.strip_prefix('"')?;
    let mut value = String::new();
    // Bound: each pass consumes at least one byte of `rest`, at most STRING_CHARS_MAX.
    loop {
        if value.len() > STRING_CHARS_MAX {
            return None;
        }
        let character = rest.chars().next()?;
        match character {
            '"' => return Some(value),
            '\\' => {
                let (decoded, after) = unescape(rest)?;
                value.extend(decoded);
                rest = after;
            }
            '\r' => {
                rest = rest.strip_prefix("\r\n")?;
                value.push('\n');
            }
            other => {
                value.push(other);
                rest = rest.get(other.len_utf8()..)?;
            }
        }
    }
}

fn unescape(rest: &str) -> Option<(Option<char>, &str)> {
    let kind = rest.as_bytes().get(1)?;
    let after = rest.get(2..)?;
    let simple = match kind {
        b'n' => '\n',
        b'r' => '\r',
        b't' => '\t',
        b'\\' => '\\',
        b'0' => '\0',
        b'\'' => '\'',
        b'"' => '"',
        b'x' => {
            let byte = u8::from_str_radix(after.get(..2)?, 16).ok()?;
            return (byte <= 0x7f).then(|| (Some(char::from(byte)), after.get(2..).unwrap_or("")));
        }
        b'u' => {
            let inner = after.strip_prefix('{')?;
            let close = inner.find('}')?;
            let digits = inner.get(..close)?.replace('_', "");
            let character = char::from_u32(u32::from_str_radix(&digits, 16).ok()?)?;
            return Some((Some(character), inner.get(close + 1..)?));
        }
        b'\n' | b'\r' => {
            let trimmed = after.trim_start_matches([' ', '\t', '\n', '\r']);
            return Some((None, trimmed));
        }
        _ => return None,
    };
    Some((Some(simple), after))
}
