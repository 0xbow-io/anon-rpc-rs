use alloc::vec::Vec;

pub const PREFACE: &[u8; 24] = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n";
pub const FRAME_HEADER_BYTES: usize = 9;
pub const FRAME_BYTES_DEFAULT: u32 = 16_384;
pub const FRAME_BYTES_LIMIT: u32 = (1 << 24) - 1;
pub const WINDOW_LIMIT: u32 = (1 << 31) - 1;
pub const STREAM_ID_LIMIT: u32 = (1 << 31) - 1;
pub const WINDOW_DEFAULT: u32 = 65_535;

pub(crate) const DATA: u8 = 0x0;
pub(crate) const HEADERS: u8 = 0x1;
pub(crate) const PRIORITY: u8 = 0x2;
pub(crate) const RST_STREAM: u8 = 0x3;
pub(crate) const SETTINGS: u8 = 0x4;
pub(crate) const PUSH_PROMISE: u8 = 0x5;
pub(crate) const PING: u8 = 0x6;
pub(crate) const GOAWAY: u8 = 0x7;
pub(crate) const WINDOW_UPDATE: u8 = 0x8;
pub(crate) const CONTINUATION: u8 = 0x9;

pub(crate) const END_STREAM: u8 = 0x1;
pub(crate) const ACK: u8 = 0x1;
pub(crate) const END_HEADERS: u8 = 0x4;
pub(crate) const PADDED: u8 = 0x8;
pub(crate) const PRIORITY_FLAG: u8 = 0x20;

pub(crate) const PRIORITY_BYTES: usize = 5;
pub(crate) const PING_BYTES: usize = 8;
pub(crate) const RST_STREAM_BYTES: usize = 4;
pub(crate) const WINDOW_UPDATE_BYTES: usize = 4;
pub(crate) const GOAWAY_BYTES_MIN: usize = 8;
pub(crate) const SETTING_BYTES: usize = 6;

pub(crate) const SETTINGS_HEADER_TABLE_SIZE: u16 = 0x1;
pub(crate) const SETTINGS_ENABLE_PUSH: u16 = 0x2;
pub(crate) const SETTINGS_MAX_CONCURRENT_STREAMS: u16 = 0x3;
pub(crate) const SETTINGS_INITIAL_WINDOW_SIZE: u16 = 0x4;
pub(crate) const SETTINGS_MAX_FRAME_SIZE: u16 = 0x5;
pub(crate) const SETTINGS_MAX_HEADER_LIST_SIZE: u16 = 0x6;
pub(crate) const SETTINGS_ENABLE_CONNECT_PROTOCOL: u16 = 0x8;
pub(crate) const SETTINGS_NO_RFC7540_PRIORITIES: u16 = 0x9;

const STREAM_ID_MASK: u32 = 0x7fff_ffff;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ErrorCode(pub u32);

impl ErrorCode {
    pub const NO_ERROR: ErrorCode = ErrorCode(0x0);
    pub const PROTOCOL_ERROR: ErrorCode = ErrorCode(0x1);
    pub const INTERNAL_ERROR: ErrorCode = ErrorCode(0x2);
    pub const FLOW_CONTROL_ERROR: ErrorCode = ErrorCode(0x3);
    pub const SETTINGS_TIMEOUT: ErrorCode = ErrorCode(0x4);
    pub const STREAM_CLOSED: ErrorCode = ErrorCode(0x5);
    pub const FRAME_SIZE_ERROR: ErrorCode = ErrorCode(0x6);
    pub const REFUSED_STREAM: ErrorCode = ErrorCode(0x7);
    pub const CANCEL: ErrorCode = ErrorCode(0x8);
    pub const COMPRESSION_ERROR: ErrorCode = ErrorCode(0x9);
    pub const CONNECT_ERROR: ErrorCode = ErrorCode(0xa);
    pub const ENHANCE_YOUR_CALM: ErrorCode = ErrorCode(0xb);
    pub const INADEQUATE_SECURITY: ErrorCode = ErrorCode(0xc);
    pub const HTTP_1_1_REQUIRED: ErrorCode = ErrorCode(0xd);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FrameHeader {
    pub(crate) length: u32,
    pub(crate) kind: u8,
    pub(crate) flags: u8,
    pub(crate) stream: u32,
}

impl FrameHeader {
    pub(crate) fn parse(input: &[u8]) -> Option<FrameHeader> {
        let header: &[u8; FRAME_HEADER_BYTES] = input.get(..FRAME_HEADER_BYTES)?.try_into().ok()?;
        let [l0, l1, l2, kind, flags, s0, s1, s2, s3] = *header;
        Some(FrameHeader {
            length: u32::from_be_bytes([0, l0, l1, l2]),
            kind,
            flags,
            stream: u32::from_be_bytes([s0, s1, s2, s3]) & STREAM_ID_MASK,
        })
    }

    pub(crate) fn has(&self, flag: u8) -> bool {
        self.flags & flag != 0
    }
}

pub(crate) fn write_header(out: &mut Vec<u8>, length: usize, kind: u8, flags: u8, stream: u32) {
    let length = u32::try_from(length).unwrap_or(u32::MAX);
    assert!(length <= FRAME_BYTES_LIMIT, "a frame's length fits 24 bits");
    assert!(stream <= STREAM_ID_LIMIT, "a stream id fits 31 bits");
    let [_, l0, l1, l2] = length.to_be_bytes();
    out.extend_from_slice(&[l0, l1, l2, kind, flags]);
    out.extend_from_slice(&stream.to_be_bytes());
}

pub(crate) fn patch_length(out: &mut [u8], header_at: usize, length: usize) {
    let length = u32::try_from(length).unwrap_or(u32::MAX);
    assert!(length <= FRAME_BYTES_LIMIT, "a frame's length fits 24 bits");
    let [_, l0, l1, l2] = length.to_be_bytes();
    if let Some(field) = out.get_mut(header_at..header_at + 3) {
        field.copy_from_slice(&[l0, l1, l2]);
    }
}

pub(crate) fn write_u32_frame(out: &mut Vec<u8>, kind: u8, stream: u32, value: u32) {
    write_header(out, 4, kind, 0, stream);
    out.extend_from_slice(&value.to_be_bytes());
}

pub(crate) fn read_u32(payload: &[u8], at: usize) -> u32 {
    let bytes: Option<[u8; 4]> = payload
        .get(at..at + 4)
        .and_then(|four| four.try_into().ok());
    u32::from_be_bytes(bytes.unwrap_or_default())
}

pub(crate) fn unpadded(header: &FrameHeader, payload: &[u8]) -> Option<(usize, usize)> {
    if !header.has(PADDED) {
        return Some((0, payload.len()));
    }
    let pad = usize::from(*payload.first()?);
    let end = payload.len().checked_sub(pad)?;
    (end >= 1).then_some((1, end))
}
