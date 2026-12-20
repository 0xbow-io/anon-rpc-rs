use alloc::string::String;

use crate::encode::{EncodeSet, push_encoded};

fn is_single_dot(segment: &str) -> bool {
    segment == "." || segment.eq_ignore_ascii_case("%2e")
}

fn is_double_dot(segment: &str) -> bool {
    segment == ".."
        || segment.eq_ignore_ascii_case("%2e%2e")
        || segment.eq_ignore_ascii_case("%2e.")
        || segment.eq_ignore_ascii_case(".%2e")
}

fn is_slash(c: char) -> bool {
    c == '/' || c == '\\'
}

pub(crate) fn push_path(serialization: &mut String, path_start: usize, input: &str) {
    for piece in input.split_inclusive(is_slash) {
        let (segment, ends_with_slash) = match piece.strip_suffix(is_slash) {
            Some(segment) => (segment, true),
            None => (piece, false),
        };
        let segment_start = serialization.len();
        assert!(segment_start > path_start && serialization.ends_with('/'));
        if is_double_dot(segment) {
            if can_remove_last_slash(serialization, path_start) {
                serialization.pop();
            }
            pop_last_segment(serialization, path_start);
            if ends_with_slash && !serialization.ends_with('/') {
                serialization.push('/');
            }
        } else if !is_single_dot(segment) {
            push_encoded(serialization, segment, EncodeSet::Path);
            if ends_with_slash {
                serialization.push('/');
            }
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
