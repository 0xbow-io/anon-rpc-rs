use alloc::string::String;

const HEX_UPPER: &[u8; 16] = b"0123456789ABCDEF";
const ALL_BYTES: usize = 256;

const FRAGMENT: u8 = 1;
const SPECIAL_QUERY: u8 = 2;
const PATH: u8 = 4;
const USERINFO: u8 = 8;

const SETS: [u8; ALL_BYTES] = sets();

#[derive(Clone, Copy)]
pub(crate) enum EncodeSet {
    Userinfo,
    Path,
    SpecialQuery,
    Fragment,
}

impl EncodeSet {
    fn mask(self) -> u8 {
        match self {
            Self::Userinfo => USERINFO,
            Self::Path => PATH,
            Self::SpecialQuery => SPECIAL_QUERY,
            Self::Fragment => FRAGMENT,
        }
    }

    pub(crate) fn contains(self, byte: u8) -> bool {
        SETS.get(usize::from(byte)).copied().unwrap_or(u8::MAX) & self.mask() != 0
    }
}

const fn sets_of(byte: u8) -> u8 {
    if byte < 0x20 || byte >= 0x7F {
        return FRAGMENT | SPECIAL_QUERY | PATH | USERINFO;
    }
    let query = matches!(byte, b' ' | b'"' | b'#' | b'<' | b'>');
    let path = query || matches!(byte, b'?' | b'^' | b'`' | b'{' | b'}');
    let userinfo = path
        || matches!(
            byte,
            b'/' | b':' | b';' | b'=' | b'@' | b'[' | b'\\' | b']' | b'|'
        );
    let fragment = matches!(byte, b' ' | b'"' | b'<' | b'>' | b'`');
    let special_query = query || byte == b'\'';
    let mut sets = 0;
    if fragment {
        sets |= FRAGMENT;
    }
    if special_query {
        sets |= SPECIAL_QUERY;
    }
    if path {
        sets |= PATH;
    }
    if userinfo {
        sets |= USERINFO;
    }
    sets
}

#[expect(
    clippy::indexing_slicing,
    reason = "a byte indexes a 256-entry table in a const fn, where `get_mut` is unavailable"
)]
const fn sets() -> [u8; ALL_BYTES] {
    let mut table = [0_u8; ALL_BYTES];
    let mut byte: u8 = 0;
    // Bound: `byte` counts up through the 256 byte values once.
    loop {
        table[byte as usize] = sets_of(byte);
        if byte == u8::MAX {
            return table;
        }
        byte += 1;
    }
}

pub(crate) fn push_encoded(serialization: &mut String, text: &str, set: EncodeSet) {
    let mut run_start: usize = 0;
    for (index, &byte) in text.as_bytes().iter().enumerate() {
        if !set.contains(byte) {
            continue;
        }
        if index > run_start {
            push_run(serialization, text, run_start, index);
        }
        serialization.push('%');
        serialization.push(hex_digit(byte >> 4));
        serialization.push(hex_digit(byte & 0x0F));
        run_start = index + 1;
    }
    if text.len() > run_start {
        push_run(serialization, text, run_start, text.len());
    }
}

fn push_run(serialization: &mut String, text: &str, start: usize, end: usize) {
    let run = text.get(start..end);
    assert!(run.is_some());
    serialization.push_str(run.unwrap_or_default());
}

fn hex_digit(nibble: u8) -> char {
    HEX_UPPER
        .get(usize::from(nibble))
        .map_or('0', |&digit| char::from(digit))
}
