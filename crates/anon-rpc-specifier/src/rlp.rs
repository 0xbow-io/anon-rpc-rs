const SHORT_MAX: usize = 55;
const STRING_OFFSET: u8 = 0x80;
const LIST_OFFSET: u8 = 0xc0;
const LONG_STRING_OFFSET: u8 = 0xb7;
const LONG_LIST_OFFSET: u8 = 0xf7;

const _: () = assert!(STRING_OFFSET as usize + SHORT_MAX == LONG_STRING_OFFSET as usize);
const _: () = assert!(LIST_OFFSET as usize + SHORT_MAX == LONG_LIST_OFFSET as usize);

fn stripped(be: &[u8]) -> &[u8] {
    let zeros = be.iter().take_while(|&&byte| byte == 0).count();
    be.get(zeros..).unwrap_or_default()
}

fn length_bytes(len: usize) -> ([u8; 8], usize) {
    let be = u64::try_from(len).unwrap_or(u64::MAX).to_be_bytes();
    let used = stripped(&be).len();
    (be, used)
}

pub fn header_len(payload_len: usize) -> usize {
    if payload_len <= SHORT_MAX {
        1
    } else {
        1 + length_bytes(payload_len).1
    }
}

pub fn bytes_len(bytes: &[u8]) -> usize {
    match bytes {
        [single] if *single < STRING_OFFSET => 1,
        _ => header_len(bytes.len()) + bytes.len(),
    }
}

pub fn uint_len(be: &[u8]) -> usize {
    bytes_len(stripped(be))
}

pub fn u128_len(value: u128) -> usize {
    uint_len(&value.to_be_bytes())
}

pub fn list_len(payload_len: usize) -> usize {
    header_len(payload_len) + payload_len
}

fn push_header(out: &mut Vec<u8>, short_offset: u8, long_offset: u8, len: usize) {
    if len <= SHORT_MAX {
        out.push(short_offset + u8::try_from(len).unwrap_or(0));
        return;
    }
    let (be, used) = length_bytes(len);
    out.push(long_offset + u8::try_from(used).unwrap_or(0));
    out.extend_from_slice(be.get(be.len() - used..).unwrap_or_default());
}

pub fn push_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    match bytes {
        [single] if *single < STRING_OFFSET => out.push(*single),
        _ => {
            push_header(out, STRING_OFFSET, LONG_STRING_OFFSET, bytes.len());
            out.extend_from_slice(bytes);
        }
    }
}

pub fn push_uint(out: &mut Vec<u8>, be: &[u8]) {
    push_bytes(out, stripped(be));
}

pub fn push_u128(out: &mut Vec<u8>, value: u128) {
    push_uint(out, &value.to_be_bytes());
}

pub fn push_list_header(out: &mut Vec<u8>, payload_len: usize) {
    push_header(out, LIST_OFFSET, LONG_LIST_OFFSET, payload_len);
}
