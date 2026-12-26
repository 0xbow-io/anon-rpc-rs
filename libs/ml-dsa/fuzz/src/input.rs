use ml_dsa_verify::{ParameterSet, PreHash};

const FIELDS: usize = 8;
const SEED_BYTES: usize = 32;
pub const HEADER: usize = FIELDS + 2 * SEED_BYTES;
const MESSAGE_MAX: usize = 200;
pub const MAX_REST: usize = MESSAGE_MAX;
pub const CONTEXT_TOO_LONG: usize = 256;

pub const PRE_HASHES: [PreHash; 12] = [
    PreHash::Sha224,
    PreHash::Sha256,
    PreHash::Sha384,
    PreHash::Sha512,
    PreHash::Sha512_224,
    PreHash::Sha512_256,
    PreHash::Sha3_224,
    PreHash::Sha3_256,
    PreHash::Sha3_384,
    PreHash::Sha3_512,
    PreHash::Shake128,
    PreHash::Shake256,
];

const SETS: [ParameterSet; 3] = [
    ParameterSet::MlDsa44,
    ParameterSet::MlDsa65,
    ParameterSet::MlDsa87,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Interface {
    Pure,
    PreHash(PreHash),
    Internal,
    Mu,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mutation {
    None,
    SignatureBit { index: usize, bit: u8 },
    ChallengeBit { index: usize, bit: u8 },
    ZBoundary { index: usize, which: u8 },
    HintCountDecreases { row: usize },
    HintCountAboveOmega { value: u8 },
    HintPositionsSwapped { index: usize },
    HintTrailingNonzero { index: usize, value: u8 },
    HintExtra,
    MessageBit { index: usize, bit: u8 },
    ContextBit { index: usize, bit: u8 },
    PreHashOff,
    KeyBit { index: usize, bit: u8 },
    SignatureLonger,
    SignatureShorter,
    KeyShorter,
    ContextTooLong,
    RandomSignature { value: u8 },
}

#[derive(Clone, Debug)]
pub struct Input {
    pub set: ParameterSet,
    pub interface: Interface,
    pub mutation: Mutation,
    pub seed: [u8; SEED_BYTES],
    pub rnd: [u8; SEED_BYTES],
    pub context: Vec<u8>,
    pub message: Vec<u8>,
}

impl Input {
    pub fn read(data: &[u8]) -> Self {
        let mut header = [0u8; HEADER];
        let (head, rest) = data.split_at(data.len().min(HEADER));
        header[..head.len()].copy_from_slice(head);
        let (fields, keys) = header.split_at(FIELDS);
        let [set, interface, hash, kind, low, high, value, context] =
            <[u8; FIELDS]>::try_from(fields).expect("the fields");
        let seed: [u8; SEED_BYTES] = keys[..SEED_BYTES].try_into().expect("the seed");
        let rnd: [u8; SEED_BYTES] = keys[SEED_BYTES..].try_into().expect("the randomness");
        let interface = interface_of(interface, hash);
        let position = usize::from(u16::from_le_bytes([low, high]));
        Self {
            set: SETS[usize::from(set) % SETS.len()],
            interface,
            mutation: mutation(kind, position, value, interface),
            seed,
            rnd,
            context: context_of(context, &seed),
            message: rest[..rest.len().min(MESSAGE_MAX)].to_vec(),
        }
    }
}

fn interface_of(octet: u8, hash: u8) -> Interface {
    match octet % 8 {
        0..=2 => Interface::Pure,
        3 => Interface::Internal,
        4 => Interface::Mu,
        _ => Interface::PreHash(PRE_HASHES[usize::from(hash) % PRE_HASHES.len()]),
    }
}

fn context_of(octet: u8, seed: &[u8; SEED_BYTES]) -> Vec<u8> {
    let len = match octet % 4 {
        0 => 0,
        3 => 255,
        _ => usize::from(octet >> 2),
    };
    (0..len)
        .map(|i| seed[i % SEED_BYTES] ^ u8::try_from(i).expect("below 256"))
        .collect()
}

fn mutation(kind: u8, position: usize, value: u8, interface: Interface) -> Mutation {
    let bit = 1 << (position >> 13);
    let index = position & 0x1fff;
    match kind % 32 {
        8 | 9 => Mutation::SignatureBit { index, bit },
        10 => Mutation::ChallengeBit { index, bit },
        11 | 12 => Mutation::ZBoundary {
            index,
            which: value,
        },
        13 => Mutation::HintCountDecreases { row: index },
        14 => Mutation::HintCountAboveOmega { value },
        15 => Mutation::HintPositionsSwapped { index },
        16 => Mutation::HintTrailingNonzero { index, value },
        17 => Mutation::HintExtra,
        18 | 19 => Mutation::MessageBit { index, bit },
        20 | 21 => context_mutation(interface, index, bit),
        22 | 23 => Mutation::KeyBit { index, bit },
        24 => Mutation::SignatureLonger,
        25 => Mutation::SignatureShorter,
        26 => Mutation::KeyShorter,
        27 => match interface {
            Interface::Pure | Interface::PreHash(_) => Mutation::ContextTooLong,
            Interface::Internal | Interface::Mu => Mutation::RandomSignature { value },
        },
        28 => Mutation::RandomSignature { value },
        _ => Mutation::None,
    }
}

fn context_mutation(interface: Interface, index: usize, bit: u8) -> Mutation {
    match interface {
        Interface::PreHash(_) if index % 2 == 1 => Mutation::PreHashOff,
        Interface::Pure | Interface::PreHash(_) => Mutation::ContextBit { index, bit },
        Interface::Internal | Interface::Mu => Mutation::MessageBit { index, bit },
    }
}
