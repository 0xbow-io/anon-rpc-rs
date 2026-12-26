use ml_dsa_verify::{ParameterSet, PreHash};
use sha2::Digest as _;
use sha3::digest::{ExtendableOutput, Update, XofReader};

#[derive(Clone, Copy, Debug)]
pub struct Table1 {
    pub k: usize,
    pub l: usize,
    pub c_tilde: usize,
    pub gamma1: i32,
    pub beta: i32,
    pub omega: usize,
    pub public_key: usize,
}

impl Table1 {
    pub fn of(set: ParameterSet) -> Self {
        match set {
            ParameterSet::MlDsa44 => Self {
                k: 4,
                l: 4,
                c_tilde: 32,
                gamma1: 1 << 17,
                beta: 78,
                omega: 80,
                public_key: 1312,
            },
            ParameterSet::MlDsa65 => Self {
                k: 6,
                l: 5,
                c_tilde: 48,
                gamma1: 1 << 19,
                beta: 196,
                omega: 55,
                public_key: 1952,
            },
            ParameterSet::MlDsa87 => Self {
                k: 8,
                l: 7,
                c_tilde: 64,
                gamma1: 1 << 19,
                beta: 120,
                omega: 75,
                public_key: 2592,
            },
        }
    }

    pub fn z_bits(&self) -> usize {
        1 + self.gamma1.trailing_zeros() as usize
    }

    pub fn z_offset(&self) -> usize {
        self.c_tilde
    }

    pub fn hint_offset(&self) -> usize {
        self.c_tilde + self.l * 32 * self.z_bits()
    }

    pub fn signature(&self) -> usize {
        self.hint_offset() + self.omega + self.k
    }
}

fn oid(pre_hash: PreHash) -> [u8; 11] {
    let arc = match pre_hash {
        PreHash::Sha256 => 0x01,
        PreHash::Sha384 => 0x02,
        PreHash::Sha512 => 0x03,
        PreHash::Sha224 => 0x04,
        PreHash::Sha512_224 => 0x05,
        PreHash::Sha512_256 => 0x06,
        PreHash::Sha3_224 => 0x07,
        PreHash::Sha3_256 => 0x08,
        PreHash::Sha3_384 => 0x09,
        PreHash::Sha3_512 => 0x0a,
        PreHash::Shake128 => 0x0b,
        PreHash::Shake256 => 0x0c,
    };
    [
        0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, arc,
    ]
}

pub fn pre_hash(pre_hash: PreHash, message: &[u8]) -> Vec<u8> {
    match pre_hash {
        PreHash::Sha224 => sha2::Sha224::digest(message).to_vec(),
        PreHash::Sha256 => sha2::Sha256::digest(message).to_vec(),
        PreHash::Sha384 => sha2::Sha384::digest(message).to_vec(),
        PreHash::Sha512 => sha2::Sha512::digest(message).to_vec(),
        PreHash::Sha512_224 => sha2::Sha512_224::digest(message).to_vec(),
        PreHash::Sha512_256 => sha2::Sha512_256::digest(message).to_vec(),
        PreHash::Sha3_224 => sha3::Sha3_224::digest(message).to_vec(),
        PreHash::Sha3_256 => sha3::Sha3_256::digest(message).to_vec(),
        PreHash::Sha3_384 => sha3::Sha3_384::digest(message).to_vec(),
        PreHash::Sha3_512 => sha3::Sha3_512::digest(message).to_vec(),
        PreHash::Shake128 => xof::<sha3::Shake128>(message, 32),
        PreHash::Shake256 => xof::<sha3::Shake256>(message, 64),
    }
}

fn xof<X: Default + Update + ExtendableOutput>(message: &[u8], len: usize) -> Vec<u8> {
    let mut xof = X::default();
    xof.update(message);
    let mut out = vec![0; len];
    xof.finalize_xof().read(&mut out);
    out
}

pub fn pure_message(message: &[u8], context: &[u8]) -> Vec<u8> {
    let len = u8::try_from(context.len()).expect("a context of at most 255 bytes");
    [&[0, len][..], context, message].concat()
}

pub fn prehash_message(ph: PreHash, message: &[u8], context: &[u8], with_oid: bool) -> Vec<u8> {
    let len = u8::try_from(context.len()).expect("a context of at most 255 bytes");
    let oid = if with_oid { &oid(ph)[..] } else { &[] };
    [&[1, len][..], context, oid, &pre_hash(ph, message)].concat()
}

pub fn mu_of(message: &[u8]) -> [u8; 64] {
    let out = xof::<sha3::Shake256>(message, 64);
    out.try_into().expect("64 bytes")
}

pub fn set_field(bytes: &mut [u8], bits: usize, index: usize, value: u32) {
    let mut bit = 0;
    while bit < bits {
        let at = index * bits + bit;
        let mask = 1 << (at % 8);
        if (value >> bit) & 1 == 1 {
            bytes[at / 8] |= mask;
        } else {
            bytes[at / 8] &= !mask;
        }
        bit += 1;
    }
}
