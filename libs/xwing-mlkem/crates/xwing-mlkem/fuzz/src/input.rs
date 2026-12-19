use ml_kem::mlkem1024;
use xwing_mlkem::mlkem1024_p384;

pub const P: [u8; 48] = hex48(
    b"fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff",
);
pub const N: [u8; 48] = hex48(
    b"ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
);

const fn hex48(text: &[u8; 96]) -> [u8; 48] {
    const fn digit(c: u8) -> u8 {
        match ct_hex::nibble_in(c, ct_hex::Alphabet::Lower) {
            Some(value) => value,
            None => panic!("a hex digit"),
        }
    }
    let mut out = [0u8; 48];
    let mut i = 0;
    while i < 48 {
        out[i] = (digit(text[2 * i]) << 4) | digit(text[2 * i + 1]);
        i += 1;
    }
    out
}

const SEED: usize = 64;
const M: usize = 32;
const HYBRID_SEED: usize = mlkem1024_p384::SEED_LEN;
const RANDOMNESS: usize = mlkem1024_p384::RANDOMNESS_LEN;
const CONTROLS: usize = 8;
pub const HEADER: usize = SEED + M + HYBRID_SEED + RANDOMNESS + CONTROLS;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Corruption {
    None,
    BitFlip,
    CoefficientAboveQ,
    Tag(u8),
    XIsP,
    OffCurve,
    Raw,
}

#[derive(Clone, Debug)]
pub struct Input {
    pub seed: [u8; SEED],
    pub m: [u8; M],
    pub hybrid_seed: [u8; HYBRID_SEED],
    pub randomness: [u8; RANDOMNESS],
    pub ct: (Corruption, usize),
    pub ek: (Corruption, usize),
    pub hybrid_ct: (Corruption, Corruption, usize),
    pub hybrid_ek: (Corruption, Corruption, usize),
    pub raw: Vec<u8>,
}

impl Input {
    pub fn read(data: &[u8]) -> Self {
        let mut header = [0u8; HEADER];
        let (head, rest) = data.split_at(data.len().min(HEADER));
        header[..head.len()].copy_from_slice(head);
        let (seed, header) = header.split_first_chunk::<SEED>().expect("layout");
        let (m, header) = header.split_first_chunk::<M>().expect("layout");
        let (hybrid_seed, header) = header.split_first_chunk::<HYBRID_SEED>().expect("layout");
        let (randomness, controls) = header.split_first_chunk::<RANDOMNESS>().expect("layout");
        let controls: &[u8; CONTROLS] = controls.try_into().expect("layout");
        let mut randomness = *randomness;
        shape_scalar_seed(&mut randomness, controls[0]);
        let position = usize::from(u16::from_le_bytes([controls[6], controls[7]]));
        Self {
            seed: *seed,
            m: *m,
            hybrid_seed: *hybrid_seed,
            randomness,
            ct: (pq_corruption(controls[1]), position),
            ek: (key_corruption(controls[2]), position),
            hybrid_ct: (
                pq_corruption(controls[3]),
                element_corruption(controls[4]),
                position,
            ),
            hybrid_ek: (
                key_corruption(controls[5] & 0x0f),
                element_corruption(controls[5] >> 4),
                position,
            ),
            raw: rest[..rest.len().min(97)].to_vec(),
        }
    }
}

fn shape_scalar_seed(randomness: &mut [u8; RANDOMNESS], shape: u8) {
    let window = randomness
        .last_chunk_mut::<48>()
        .expect("the randomness ends with the scalar seed");
    match shape % 16 {
        0 => *window = [0; 48],
        1 => *window = N,
        2 => {
            *window = N;
            window[47] -= 1;
        }
        3 => *window = [0xff; 48],
        4 => {
            *window = [0; 48];
            window[47] = 1;
        }
        _ => {}
    }
}

fn pq_corruption(control: u8) -> Corruption {
    if control & 1 == 0 {
        Corruption::None
    } else {
        Corruption::BitFlip
    }
}

fn key_corruption(control: u8) -> Corruption {
    match control % 4 {
        0 => Corruption::CoefficientAboveQ,
        1 => Corruption::BitFlip,
        _ => Corruption::None,
    }
}

fn element_corruption(control: u8) -> Corruption {
    const TAGS: [u8; 6] = [0x00, 0x02, 0x03, 0x05, 0x06, 0x07];
    match control % 16 {
        0..=5 => Corruption::Tag(TAGS[usize::from(control % 16)]),
        6 => Corruption::XIsP,
        7 => Corruption::OffCurve,
        8 => Corruption::Raw,
        9 => Corruption::BitFlip,
        _ => Corruption::None,
    }
}

pub fn corrupt_pq(bytes: &mut [u8], corruption: Corruption, position: usize, coefficients: usize) {
    match corruption {
        Corruption::BitFlip => {
            let at = position % bytes.len();
            bytes[at] ^= 1 << (position % 8);
        }
        Corruption::CoefficientAboveQ => {
            let pair = position % (coefficients / 3);
            bytes[3 * pair] = 0xff;
            bytes[3 * pair + 1] |= 0x0f;
        }
        _ => {}
    }
}

pub fn corrupt_element(
    element: &mut [u8; 97],
    corruption: Corruption,
    position: usize,
    raw: &[u8],
) {
    match corruption {
        Corruption::BitFlip => element[position % 97] ^= 1 << (position % 8),
        Corruption::Tag(tag) => element[0] = tag,
        Corruption::XIsP => element[1..49].copy_from_slice(&P),
        Corruption::OffCurve => element[96] ^= 1,
        Corruption::Raw => {
            *element = [0; 97];
            element[..raw.len()].copy_from_slice(raw);
        }
        Corruption::None | Corruption::CoefficientAboveQ => {}
    }
}

const _: () = assert!(mlkem1024::ENCAPSULATION_KEY_LEN == 1568);
