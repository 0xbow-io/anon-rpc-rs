use alloc::string::String;

use crate::encode::{EncodeSet, push_encoded};

const LONGEST_DOT_SEGMENT: usize = "%2e%2e".len();

enum Dots {
    None,
    Single,
    Double,
}

fn dots(segment: &str) -> Dots {
    if segment.len() > LONGEST_DOT_SEGMENT || !segment.starts_with(['.', '%']) {
        return Dots::None;
    }
    if segment == "." || segment.eq_ignore_ascii_case("%2e") {
        return Dots::Single;
    }
    if segment == ".."
        || segment.eq_ignore_ascii_case("%2e%2e")
        || segment.eq_ignore_ascii_case("%2e.")
        || segment.eq_ignore_ascii_case(".%2e")
    {
        return Dots::Double;
    }
    Dots::None
}

pub(crate) fn is_slash(byte: u8) -> bool {
    byte == b'/' || byte == b'\\'
}

pub(crate) fn push_path(serialization: &mut String, path_start: usize, input: &str) {
    let mut rest = input;
    for _ in 0..=input.len() {
        let slash = rest.bytes().position(is_slash);
        let (segment, next) = match slash {
            Some(slash) => (rest.get(..slash), rest.get(slash + 1..)),
            None => (Some(rest), None),
        };
        assert!(segment.is_some());
        let segment = segment.unwrap_or_default();
        assert!(serialization.len() > path_start);
        assert!(serialization.ends_with('/'));
        match dots(segment) {
            Dots::Double => {
                if can_remove_last_slash(serialization, path_start) {
                    serialization.pop();
                }
                pop_last_segment(serialization, path_start);
                if slash.is_some() && !serialization.ends_with('/') {
                    serialization.push('/');
                }
            }
            Dots::Single => {}
            Dots::None => {
                push_encoded(serialization, segment, EncodeSet::Path);
                if slash.is_some() {
                    serialization.push('/');
                }
            }
        }
        match next {
            Some(next) => rest = next,
            None => return,
        }
    }
}

pub(crate) fn pop_last_segment(serialization: &mut String, path_start: usize) {
    let slash = serialization
        .get(path_start..)
        .and_then(|path| path.rfind('/'));
    if let Some(slash) = slash {
        serialization.truncate(path_start + slash + 1);
    }
}

fn can_remove_last_slash(serialization: &str, path_start: usize) -> bool {
    let last_slash = serialization.len() - 1;
    if last_slash <= path_start {
        return false;
    }
    let previous = serialization
        .get(path_start..last_slash)
        .and_then(|path| path.rfind('/'));
    match previous {
        Some(slash) => !starts_with_slash_and_drive_letter(
            serialization.get(path_start + slash..).unwrap_or(""),
        ),
        None => false,
    }
}

fn starts_with_slash_and_drive_letter(text: &str) -> bool {
    let bytes = text.as_bytes();
    let delimiter = |byte: Option<&u8>| matches!(byte, Some(b'/' | b'\\' | b'?' | b'#'));
    delimiter(bytes.first())
        && bytes.get(1).is_some_and(u8::is_ascii_alphabetic)
        && matches!(bytes.get(2), Some(b':' | b'|'))
        && (bytes.len() == 3 || delimiter(bytes.get(3)))
}
