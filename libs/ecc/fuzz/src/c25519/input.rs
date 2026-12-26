use curve25519_dalek::constants::{ED25519_BASEPOINT_POINT, EIGHT_TORSION};
use curve25519_dalek::{EdwardsPoint, Scalar};
use sha2::{Digest as _, Sha512};

use crate::common::{corrupt, hex, offset};

pub const VALUE_BYTES: usize = 32;
const VALUES: usize = 4;
pub const HEADER: usize = VALUES * VALUE_BYTES + VALUES + 6;
pub const MESSAGE_MAX: usize = 96;

const P_BE: [u8; VALUE_BYTES] =
    hex(b"7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed");
const L_BE: [u8; VALUE_BYTES] =
    hex(b"1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed");

const fn reversed(be: &[u8; VALUE_BYTES]) -> [u8; VALUE_BYTES] {
    let mut out = [0u8; VALUE_BYTES];
    let mut i = 0;
    while i < VALUE_BYTES {
        out[i] = be[VALUE_BYTES - 1 - i];
        i += 1;
    }
    out
}

pub const L: [u8; VALUE_BYTES] = reversed(&L_BE);

pub fn below(a: &[u8; VALUE_BYTES], b: &[u8; VALUE_BYTES]) -> bool {
    reversed(a) < reversed(b)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignatureForm {
    Raw,
    Valid,
    UnreducedS,
    OtherMessage,
    TorsionR,
    OtherKey,
}

#[derive(Clone, Debug)]
pub struct Input {
    pub a: [u8; VALUE_BYTES],
    pub b: [u8; VALUE_BYTES],
    pub k: [u8; VALUE_BYTES],
    pub seed: [u8; VALUE_BYTES],
    pub encoding: [u8; VALUE_BYTES],
    pub signature_form: SignatureForm,
    pub signature: [u8; 64],
    pub public: [u8; VALUE_BYTES],
    pub message: Vec<u8>,
}

impl Input {
    pub fn read(data: &[u8]) -> Self {
        let mut header = [0u8; HEADER];
        let (head, rest) = data.split_at(data.len().min(HEADER));
        header[..head.len()].copy_from_slice(head);
        let shapes = &header[VALUES * VALUE_BYTES..VALUES * VALUE_BYTES + VALUES];
        let value = |index: usize| {
            let mut raw = [0u8; VALUE_BYTES];
            raw.copy_from_slice(&header[index * VALUE_BYTES..(index + 1) * VALUE_BYTES]);
            shaped(raw, shapes[index])
        };
        let (a, b, k, seed) = (value(0), value(1), value(2), value(3));
        let control = &header[VALUES * VALUE_BYTES + VALUES..];
        let message = rest[..rest.len().min(MESSAGE_MAX)].to_vec();
        let mut encoding = encode(control[0], &a, &b).to_vec();
        corrupt(&mut encoding, control[1], control[2]);
        encoding.resize(VALUE_BYTES, 0);
        let encoding: [u8; VALUE_BYTES] = encoding.try_into().expect("32 octets");
        let signature_form = match control[3] % 6 {
            0 => SignatureForm::Raw,
            1 => SignatureForm::Valid,
            2 => SignatureForm::UnreducedS,
            3 => SignatureForm::OtherMessage,
            4 => SignatureForm::TorsionR,
            _ => SignatureForm::OtherKey,
        };
        let (mut signature, signer) = sign(signature_form, &seed, &message, &a, &b, b[0]);
        let mut bytes = signature.to_vec();
        if control[3] & 0x80 != 0 {
            corrupt(&mut bytes, control[4], control[5]);
            bytes.resize(64, 0);
            signature = bytes.try_into().expect("64 octets");
        }
        let public = match signature_form {
            SignatureForm::Raw | SignatureForm::OtherKey => encoding,
            _ => signer,
        };
        Self {
            a,
            b,
            k,
            seed,
            encoding,
            signature_form,
            signature,
            public,
            message,
        }
    }
}

fn shaped(raw: [u8; VALUE_BYTES], shape: u8) -> [u8; VALUE_BYTES] {
    let small = raw[0];
    match shape % 8 {
        3 => reversed(&offset(&P_BE, small)),
        4 => reversed(&offset(&L_BE, small)),
        5 => {
            let mut out = [0u8; VALUE_BYTES];
            out[0] = small;
            out
        }
        6 => {
            let mut out = [0xff; VALUE_BYTES];
            out[0] = !small;
            out
        }
        7 => {
            let mut out = raw;
            out[VALUE_BYTES - 1] |= 0x80;
            out
        }
        _ => raw,
    }
}

pub fn multiple_of_base(b: &[u8; VALUE_BYTES]) -> EdwardsPoint {
    EdwardsPoint::mul_base(&Scalar::from_bytes_mod_order(*b))
}

fn encode(form: u8, a: &[u8; VALUE_BYTES], b: &[u8; VALUE_BYTES]) -> [u8; VALUE_BYTES] {
    let torsion = EIGHT_TORSION[usize::from(b[1] % 8)];
    let sign = (form >> 7) << 7;
    match form % 8 {
        0 => *a,
        1 => multiple_of_base(b).compress().to_bytes(),
        2 => {
            let mut out = offset(&P_BE, 128 + (b[0] % 19));
            out.reverse();
            out[VALUE_BYTES - 1] |= sign;
            out
        }
        3 => torsion.compress().to_bytes(),
        4 => (multiple_of_base(b) + torsion).compress().to_bytes(),
        5 => {
            let mut out = if b[0] & 1 == 0 {
                EdwardsPoint::default().compress().to_bytes()
            } else {
                EIGHT_TORSION[4].compress().to_bytes()
            };
            out[VALUE_BYTES - 1] |= 0x80;
            out
        }
        6 => EdwardsPoint::default().compress().to_bytes(),
        _ => {
            let mut out = multiple_of_base(b).compress().to_bytes();
            out[VALUE_BYTES - 1] ^= 0x80;
            out
        }
    }
}

fn sha512(parts: &[&[u8]]) -> [u8; 64] {
    let mut hasher = Sha512::new();
    for part in parts {
        hasher.update(part);
    }
    hasher.finalize().into()
}

fn sign(
    form: SignatureForm,
    seed: &[u8; VALUE_BYTES],
    message: &[u8],
    raw_r: &[u8; VALUE_BYTES],
    raw_s: &[u8; VALUE_BYTES],
    pick: u8,
) -> ([u8; 64], [u8; VALUE_BYTES]) {
    use ed25519_dalek::Signer as _;
    let key = ed25519_dalek::SigningKey::from_bytes(seed);
    let public = key.verifying_key().to_bytes();
    let mut out = [0u8; 64];
    match form {
        SignatureForm::Raw => {
            out[..32].copy_from_slice(raw_r);
            out[32..].copy_from_slice(raw_s);
        }
        SignatureForm::Valid | SignatureForm::OtherKey => {
            out = key.sign(message).to_bytes();
        }
        SignatureForm::UnreducedS => {
            out = key.sign(message).to_bytes();
            let mut s = [0u8; 32];
            s.copy_from_slice(&out[32..]);
            let mut carry = 0u16;
            for (byte, l) in s.iter_mut().zip(L) {
                let sum = u16::from(*byte) + u16::from(l) + carry;
                *byte = sum.to_le_bytes()[0];
                carry = sum >> 8;
            }
            out[32..].copy_from_slice(&s);
        }
        SignatureForm::OtherMessage => {
            let mut other = message.to_vec();
            other.push(0x01);
            out = key.sign(&other).to_bytes();
        }
        SignatureForm::TorsionR => {
            let expanded = sha512(&[seed]);
            let mut half = [0u8; 32];
            half.copy_from_slice(&expanded[..32]);
            half[0] &= 0b1111_1000;
            half[31] &= 0x7f;
            half[31] |= 0x40;
            let secret = Scalar::from_bytes_mod_order(half);
            let r = Scalar::from_bytes_mod_order_wide(&sha512(&[&expanded[32..], message]));
            let torsion = EIGHT_TORSION[1 + usize::from(pick % 7)];
            let big_r = (ED25519_BASEPOINT_POINT * r + torsion)
                .compress()
                .to_bytes();
            let k = Scalar::from_bytes_mod_order_wide(&sha512(&[&big_r, &public, message]));
            out[..32].copy_from_slice(&big_r);
            out[32..].copy_from_slice((r + k * secret).as_bytes());
        }
    }
    (out, public)
}
