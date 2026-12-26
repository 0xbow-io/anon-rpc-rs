pub const KEY_BYTES: usize = 32;
pub const XNONCE_BYTES: usize = 24;
const COUNTER_BYTES: usize = 4;
pub const HEADER: usize = KEY_BYTES + XNONCE_BYTES + COUNTER_BYTES + 1 + 2 + 1;
pub const AAD_LENGTH_AT: usize = HEADER - 1;
pub const AAD_MAX: usize = 64;
pub const SHORT_MESSAGE_MAX: usize = 340;
pub const RECORD_OCTETS: usize = 16 * 1024;
const MESSAGE_MAX: usize = RECORD_OCTETS + 1;
pub const MAX_REST: usize = AAD_MAX + MESSAGE_MAX;
const COUNTER_EDGE: u32 = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tamper {
    None,
    Ciphertext { index: usize, bit: u8 },
    Tag { index: usize, bit: u8 },
    Aad { index: usize, bit: u8 },
    Nonce { index: usize, bit: u8 },
    Key { index: usize, bit: u8 },
    Truncate,
}

#[derive(Clone, Debug)]
pub struct Input {
    pub key: [u8; KEY_BYTES],
    pub nonce: [u8; XNONCE_BYTES],
    pub counter: u32,
    pub tamper: Tamper,
    pub aad: Vec<u8>,
    pub message: Vec<u8>,
}

impl Input {
    pub fn read(data: &[u8]) -> Self {
        let mut header = [0u8; HEADER];
        let (head, rest) = data.split_at(data.len().min(HEADER));
        header[..head.len()].copy_from_slice(head);
        let mut key = [0u8; KEY_BYTES];
        key.copy_from_slice(&header[..KEY_BYTES]);
        let mut nonce = [0u8; XNONCE_BYTES];
        nonce.copy_from_slice(&header[KEY_BYTES..KEY_BYTES + XNONCE_BYTES]);
        let at = KEY_BYTES + XNONCE_BYTES;
        let raw = u32::from_le_bytes([header[at], header[at + 1], header[at + 2], header[at + 3]]);
        let control = &header[at + COUNTER_BYTES..];
        let counter = shaped(raw, control[0]);
        let tamper = tamper(control[1], control[2]);
        let aad_len = (usize::from(header[AAD_LENGTH_AT]) % (AAD_MAX + 1)).min(rest.len());
        let (aad, message) = rest.split_at(aad_len);
        Self {
            key,
            nonce,
            counter,
            tamper,
            aad: aad.to_vec(),
            message: message[..message.len().min(MESSAGE_MAX)].to_vec(),
        }
    }

    pub fn nonce12(&self) -> [u8; 12] {
        let mut out = [0u8; 12];
        out.copy_from_slice(&self.nonce[..12]);
        out
    }
}

fn shaped(raw: u32, shape: u8) -> u32 {
    match shape % 4 {
        1 => u32::MAX - raw % COUNTER_EDGE,
        2 => raw % COUNTER_EDGE,
        _ => raw,
    }
}

fn tamper(kind: u8, position: u8) -> Tamper {
    let index = usize::from(position);
    let bit = 1 << (kind >> 5);
    match kind % 8 {
        2 => Tamper::Ciphertext { index, bit },
        3 => Tamper::Tag { index, bit },
        4 => Tamper::Aad { index, bit },
        5 => Tamper::Nonce { index, bit },
        6 => Tamper::Key { index, bit },
        7 => Tamper::Truncate,
        _ => Tamper::None,
    }
}
