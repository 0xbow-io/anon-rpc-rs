use alloc::string::String;

const HEX_UPPER: &[u8; 16] = b"0123456789ABCDEF";

#[derive(Clone, Copy)]
pub(crate) enum EncodeSet {
    Userinfo,
    Path,
    SpecialQuery,
    Fragment,
}

impl EncodeSet {
    fn contains(self, byte: u8) -> bool {
        if !(0x20..0x7F).contains(&byte) {
            return true;
        }
        let query = matches!(byte, b' ' | b'"' | b'#' | b'<' | b'>');
        let path = query || matches!(byte, b'?' | b'^' | b'`' | b'{' | b'}');
        match self {
            Self::Fragment => matches!(byte, b' ' | b'"' | b'<' | b'>' | b'`'),
            Self::SpecialQuery => query || byte == b'\'',
            Self::Path => path,
            Self::Userinfo => {
                path || matches!(
                    byte,
                    b'/' | b':' | b';' | b'=' | b'@' | b'[' | b'\\' | b']' | b'|'
                )
            }
        }
    }
}

pub(crate) fn push_encoded(serialization: &mut String, text: &str, set: EncodeSet) {
    for byte in text.bytes() {
        if set.contains(byte) {
            serialization.push('%');
            serialization.push(hex_digit(byte >> 4));
            serialization.push(hex_digit(byte & 0x0F));
        } else {
            serialization.push(char::from(byte));
        }
    }
}

fn hex_digit(nibble: u8) -> char {
    HEX_UPPER
        .get(usize::from(nibble))
        .map_or('0', |&digit| char::from(digit))
}
