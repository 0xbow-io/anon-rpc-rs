pub const HEADER_BYTES_MAX: usize = 14;

pub const LEN_7_MAX: u64 = 125;

pub const LEN_16_MAX: u64 = 0xffff;

pub const OPCODE_LIMIT: u8 = 16;

pub const RSV_LIMIT: u8 = 8;

const LEN_16_CODE: u8 = 126;
const LEN_64_CODE: u8 = 127;
const MASK_BIT: u8 = 128;
const FIN_WEIGHT: u8 = 128;
const RSV_WEIGHT: u8 = 16;
const BYTE: u64 = 256;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameHeader {
    pub fin: bool,
    pub rsv: u8,
    pub opcode: u8,
    pub mask: Option<[u8; 4]>,
    pub payload_len: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeaderRead {
    Partial,
    Done {
        header: FrameHeader,
        header_len: usize,
    },
}

pub const fn header_len(second: u8) -> usize {
    let code = second % MASK_BIT;
    let extended = if code == LEN_16_CODE {
        2
    } else if code == LEN_64_CODE {
        8
    } else {
        0
    };
    let mask = if second >= MASK_BIT { 4 } else { 0 };
    2 + extended + mask
}

pub const fn encoded_len(payload_len: u64, masked: bool) -> usize {
    let extended = if payload_len <= LEN_7_MAX {
        0
    } else if payload_len <= LEN_16_MAX {
        2
    } else {
        8
    };
    let mask = if masked { 4 } else { 0 };
    2 + extended + mask
}

#[expect(clippy::cast_possible_truncation, reason = "each value is below 256")]
const fn byte_of(value: u64, shift: u32) -> u8 {
    ((value >> shift) % BYTE) as u8
}

const fn write_mask(out: &mut [u8; HEADER_BYTES_MAX], at: usize, mask: [u8; 4]) {
    if at == 2 {
        out[2] = mask[0];
        out[3] = mask[1];
        out[4] = mask[2];
        out[5] = mask[3];
    } else if at == 4 {
        out[4] = mask[0];
        out[5] = mask[1];
        out[6] = mask[2];
        out[7] = mask[3];
    } else {
        out[10] = mask[0];
        out[11] = mask[1];
        out[12] = mask[2];
        out[13] = mask[3];
    }
}

const fn first_byte(frame: &FrameHeader) -> u8 {
    let fin = if frame.fin { FIN_WEIGHT } else { 0 };
    fin + frame.rsv * RSV_WEIGHT + frame.opcode
}

const fn write_len(out: &mut [u8; HEADER_BYTES_MAX], len: u64, mask_bit: u8) -> usize {
    if len <= LEN_7_MAX {
        out[1] = mask_bit + byte_of(len, 0);
        2
    } else if len <= LEN_16_MAX {
        out[1] = mask_bit + LEN_16_CODE;
        out[2] = byte_of(len, 8);
        out[3] = byte_of(len, 0);
        4
    } else {
        out[1] = mask_bit + LEN_64_CODE;
        out[2] = byte_of(len, 56);
        out[3] = byte_of(len, 48);
        out[4] = byte_of(len, 40);
        out[5] = byte_of(len, 32);
        out[6] = byte_of(len, 24);
        out[7] = byte_of(len, 16);
        out[8] = byte_of(len, 8);
        out[9] = byte_of(len, 0);
        10
    }
}

pub const fn encode_header(frame: &FrameHeader, out: &mut [u8; HEADER_BYTES_MAX]) -> usize {
    assert!(frame.opcode < OPCODE_LIMIT, "an opcode has four bits");
    assert!(frame.rsv < RSV_LIMIT, "the reserved bits are three");
    out[0] = first_byte(frame);
    let mask_bit = if frame.mask.is_some() { MASK_BIT } else { 0 };
    let at = write_len(out, frame.payload_len, mask_bit);
    match frame.mask {
        Some(mask) => {
            write_mask(out, at, mask);
            at + 4
        }
        None => at,
    }
}

const fn len_16(head: &[u8; HEADER_BYTES_MAX]) -> u64 {
    (head[2] as u64) * BYTE + (head[3] as u64)
}

const fn len_64(head: &[u8; HEADER_BYTES_MAX]) -> u64 {
    let high = (((head[2] as u64) * BYTE + (head[3] as u64)) * BYTE + (head[4] as u64)) * BYTE
        + (head[5] as u64);
    let low = (((head[6] as u64) * BYTE + (head[7] as u64)) * BYTE + (head[8] as u64)) * BYTE
        + (head[9] as u64);
    high * (BYTE * BYTE * BYTE * BYTE) + low
}

const fn read_mask(head: &[u8; HEADER_BYTES_MAX], at: usize) -> [u8; 4] {
    if at == 2 {
        [head[2], head[3], head[4], head[5]]
    } else if at == 4 {
        [head[4], head[5], head[6], head[7]]
    } else {
        [head[10], head[11], head[12], head[13]]
    }
}

const fn read_len(head: &[u8; HEADER_BYTES_MAX], code: u8) -> (u64, usize) {
    if code == LEN_16_CODE {
        (len_16(head), 4)
    } else if code == LEN_64_CODE {
        (len_64(head), 10)
    } else {
        (code as u64, 2)
    }
}

const fn first_fields(first: u8) -> (bool, u8, u8) {
    (
        first >= FIN_WEIGHT,
        first / RSV_WEIGHT % RSV_LIMIT,
        first % OPCODE_LIMIT,
    )
}

pub const fn decode_header(head: &[u8; HEADER_BYTES_MAX], available: usize) -> HeaderRead {
    if available < 2 {
        return HeaderRead::Partial;
    }
    let header_len = header_len(head[1]);
    if available < header_len {
        return HeaderRead::Partial;
    }
    let (payload_len, at) = read_len(head, head[1] % MASK_BIT);
    let mask = if head[1] >= MASK_BIT {
        Some(read_mask(head, at))
    } else {
        None
    };
    let (fin, rsv, opcode) = first_fields(head[0]);
    HeaderRead::Done {
        header: FrameHeader {
            fin,
            rsv,
            opcode,
            mask,
            payload_len,
        },
        header_len,
    }
}
