use ml_kem::mlkem1024;

const SEED: usize = 64;
const M: usize = 32;
const CONTROLS: usize = 4;
pub const HEADER: usize = CONTROLS + SEED + M;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Corruption {
    None,
    BitFlip,
    CoefficientAboveQ,
}

#[derive(Clone, Debug)]
pub struct Input {
    pub seed: [u8; SEED],
    pub m: [u8; M],
    pub ct: (Corruption, usize),
    pub ek: (Corruption, usize),
}

impl Input {
    pub fn read(data: &[u8]) -> Self {
        let mut header = [0u8; HEADER];
        let head = &data[..data.len().min(HEADER)];
        header[..head.len()].copy_from_slice(head);
        let (controls, header) = header.split_first_chunk::<CONTROLS>().expect("layout");
        let (seed, m) = header.split_first_chunk::<SEED>().expect("layout");
        let m: &[u8; M] = m.try_into().expect("layout");
        let position = usize::from(u16::from_le_bytes([controls[2], controls[3]]));
        Self {
            seed: *seed,
            m: *m,
            ct: (pq_corruption(controls[0]), position),
            ek: (key_corruption(controls[1]), position),
        }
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
        Corruption::None => {}
    }
}

const _: () = assert!(mlkem1024::ENCAPSULATION_KEY_LEN == 1568);
