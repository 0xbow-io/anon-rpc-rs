use rsa_verify::HashId;

use crate::keys::{KEYS, LARGEST};

pub const HEADER: usize = 7;
const MESSAGE_MAX: usize = 200;
pub const MAX_REST: usize = MESSAGE_MAX;

pub const HASHES: [HashId; 5] = [
    HashId::Sha1,
    HashId::Sha224,
    HashId::Sha256,
    HashId::Sha384,
    HashId::Sha512,
];

const KEY_SLOTS: [usize; 16] = [0, 1, 1, 2, 2, 2, 3, 3, 4, 4, 5, 5, 0, 1, 2, 1];
const LARGEST_OCTET: u8 = 0xff;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scheme {
    Pss { hash: HashId, salt_len: usize },
    Pkcs1 { hash: HashId },
}

impl Scheme {
    pub const fn hash(self) -> HashId {
        match self {
            Self::Pss { hash, .. } | Self::Pkcs1 { hash } => hash,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mutation {
    None,
    EncodedBit { index: usize, bit: u8 },
    TopOctet { value: u8 },
    SignatureBit { index: usize, bit: u8 },
    SignaturePlusModulus,
    SignatureLonger,
    SignatureShorter,
    MessageBit { index: usize, bit: u8 },
    ModulusLeadingZero,
    ExponentLeadingZero,
    ExponentOne,
    ExponentBumped,
    ExponentLarge,
    ParamsOff,
}

#[derive(Clone, Debug)]
pub struct Input {
    pub key: usize,
    pub scheme: Scheme,
    pub mutation: Mutation,
    pub salt_seed: u8,
    pub message: Vec<u8>,
}

impl Input {
    pub fn read(data: &[u8]) -> Self {
        let mut header = [0u8; HEADER];
        let (head, rest) = data.split_at(data.len().min(HEADER));
        header[..head.len()].copy_from_slice(head);
        let [key, scheme, salt, kind, low, high, seed] = header;
        let position = usize::from(u16::from_le_bytes([low, high]));
        Self {
            key: key_index(key),
            scheme: scheme_of(scheme, salt),
            mutation: mutation(kind, position),
            salt_seed: seed,
            message: rest[..rest.len().min(MESSAGE_MAX)].to_vec(),
        }
    }
}

fn key_index(octet: u8) -> usize {
    if octet == LARGEST_OCTET {
        return LARGEST;
    }
    let index = KEY_SLOTS[usize::from(octet % 16)];
    assert!(index < KEYS.len() && index != LARGEST, "a slot names a key");
    index
}

fn scheme_of(octet: u8, salt: u8) -> Scheme {
    let hash = HASHES[usize::from(octet >> 1) % HASHES.len()];
    if octet & 1 == 0 {
        return Scheme::Pkcs1 { hash };
    }
    let salt_len = match salt % 4 {
        2 => 0,
        3 => usize::from(salt >> 2),
        _ => hash.output_len(),
    };
    Scheme::Pss { hash, salt_len }
}

fn mutation(kind: u8, position: usize) -> Mutation {
    let bit = 1 << (position >> 13);
    let index = position & 0x1fff;
    let value = u8::try_from(position & 0xff).expect("one octet");
    match kind % 16 {
        4 => Mutation::EncodedBit { index, bit },
        5 => Mutation::TopOctet { value },
        6 => Mutation::SignatureBit { index, bit },
        7 => Mutation::SignaturePlusModulus,
        8 => Mutation::SignatureLonger,
        9 => Mutation::SignatureShorter,
        10 => Mutation::MessageBit { index, bit },
        11 => Mutation::ModulusLeadingZero,
        12 => Mutation::ExponentLeadingZero,
        13 => Mutation::ExponentOne,
        14 if position & 1 == 0 => Mutation::ExponentBumped,
        14 => Mutation::ExponentLarge,
        15 => Mutation::ParamsOff,
        _ => Mutation::None,
    }
}
