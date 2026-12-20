use super::{Cursor, Span, Stop, is_token_byte, is_value_byte};

const STATUS_LINE_BYTES: usize = 16;
const HEADER_BYTES: usize = 10;

fn any_prefix<const N: usize>(bytes: &[u8; N]) -> &[u8] {
    let len: usize = kani::any();
    kani::assume(len <= N);
    &bytes[..len]
}

fn all_digits(bytes: &[u8]) -> bool {
    for byte in bytes {
        if !byte.is_ascii_digit() {
            return false;
        }
    }
    true
}

fn reason_bytes(bytes: &[u8]) -> bool {
    for byte in bytes {
        if !(*byte == b'\t' || (b' '..=0x7e).contains(byte) || *byte >= 0x80) {
            return false;
        }
    }
    true
}

fn line_end(line: &[u8]) -> Option<usize> {
    if line.ends_with(b"\r\n") {
        Some(line.len() - 2)
    } else if line.ends_with(b"\n") {
        Some(line.len() - 1)
    } else {
        None
    }
}

fn grammatical(line: &[u8]) -> bool {
    let Some(end) = line_end(line) else {
        return false;
    };
    end >= 12
        && line.starts_with(b"HTTP/1.")
        && matches!(line[7], b'0' | b'1')
        && line[8] == b' '
        && all_digits(&line[9..12])
        && (end == 12 || (line[12] == b' ' && reason_bytes(&line[13..end])))
}

#[kani::proof]
#[kani::unwind(18)]
fn status_line_reads_the_status_line_grammar() {
    let bytes: [u8; STATUS_LINE_BYTES] = kani::any();
    let input = any_prefix(&bytes);
    kani::assume(
        input
            .first()
            .is_some_and(|byte| *byte != b'\r' && *byte != b'\n'),
    );
    let mut cursor = Cursor {
        bytes: input,
        at: 0,
    };
    let first_lf = input.iter().position(|byte| *byte == b'\n');
    match cursor.status_line() {
        Ok((minor, code)) => {
            let line = &input[..cursor.at];
            assert!(grammatical(line));
            assert_eq!(Some(cursor.at - 1), first_lf);
            assert_eq!(minor, line[7] - b'0');
            let digits = &line[9..12];
            let status = u16::from(digits[0] - b'0') * 100
                + u16::from(digits[1] - b'0') * 10
                + u16::from(digits[2] - b'0');
            assert_eq!(code, status);
        }
        Err(Stop::Partial) => {
            assert!(first_lf.is_none());
        }
        Err(Stop::Invalid(_)) => {
            if let Some(lf) = first_lf {
                assert!(!grammatical(&input[..=lf]));
            }
        }
    }
}

#[kani::proof]
#[kani::unwind(18)]
fn a_status_line_is_decided_by_its_own_bytes() {
    let bytes: [u8; STATUS_LINE_BYTES] = kani::any();
    let cut: usize = kani::any();
    kani::assume(cut <= STATUS_LINE_BYTES);
    let mut whole = Cursor {
        bytes: &bytes,
        at: 0,
    };
    let mut part = Cursor {
        bytes: &bytes[..cut],
        at: 0,
    };
    let read_whole = whole.status_line();
    let read_part = part.status_line();
    match read_part {
        Err(Stop::Partial) => {}
        Err(error) => assert_eq!(read_whole, Err(error)),
        Ok(_) => {
            assert_eq!(read_whole, read_part);
            assert_eq!(whole.at, part.at);
        }
    }
    if read_whole.is_ok() && cut >= whole.at {
        assert_eq!(read_part, read_whole);
    }
}

type Line = (Result<(Span, Span), Stop>, usize);

fn header_line(bytes: &[u8]) -> Line {
    let mut cursor = Cursor { bytes, at: 0 };
    let read = cursor.header(0);
    (read, cursor.at)
}

#[kani::proof]
#[kani::unwind(12)]
fn a_header_line_is_decided_by_its_own_bytes() {
    let bytes: [u8; HEADER_BYTES] = kani::any();
    kani::assume(is_token_byte(bytes[0]));
    let cut: usize = kani::any();
    kani::assume(cut <= HEADER_BYTES);
    let whole = header_line(&bytes);
    let part = header_line(&bytes[..cut]);
    match &part.0 {
        Err(Stop::Partial) => {}
        Err(error) => assert_eq!(whole.0, Err(*error)),
        Ok(_) => assert_eq!(whole, part),
    }
    if let Ok((name, value)) = whole.0.clone() {
        let name = &bytes[name];
        let value = &bytes[value];
        assert!(bytes[whole.1 - 1] == b'\n');
        assert!(!name.is_empty());
        assert!(name.iter().all(|byte| is_token_byte(*byte)));
        assert!(value.iter().all(|byte| is_value_byte(*byte)));
        let edges = [value.first(), value.last()];
        assert!(
            !edges
                .iter()
                .flatten()
                .any(|byte| matches!(byte, b' ' | b'\t'))
        );
        if cut >= whole.1 {
            assert_eq!(part, whole);
        }
    }
}
