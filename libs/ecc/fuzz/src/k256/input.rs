use k256::elliptic_curve::sec1::ToSec1Point as _;

use crate::common::{corrupt, hex, offset};

pub const VALUE_BYTES: usize = 32;
const VALUES: usize = 5;
pub const HEADER: usize = VALUES * VALUE_BYTES + VALUES + 6;
const RAW_MAX: usize = 80;

pub const P: [u8; VALUE_BYTES] =
    hex(b"fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f");
pub const N: [u8; VALUE_BYTES] =
    hex(b"fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141");
pub const HALF_N: [u8; VALUE_BYTES] =
    hex(b"7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0");

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignatureForm {
    Shaped,
    Valid { high: bool },
    OtherDigest,
}

#[derive(Clone, Debug)]
pub struct Input {
    pub a: [u8; VALUE_BYTES],
    pub b: [u8; VALUE_BYTES],
    pub k: [u8; VALUE_BYTES],
    pub k2: [u8; VALUE_BYTES],
    pub digest: [u8; VALUE_BYTES],
    pub encoding: Vec<u8>,
    pub signature: SignatureForm,
    pub recovery: u8,
    pub der: Vec<u8>,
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
        let (a, b, k, k2, digest) = (value(0), value(1), value(2), value(3), value(4));
        let control = &header[VALUES * VALUE_BYTES + VALUES..];
        let rest = &rest[..rest.len().min(RAW_MAX)];
        let mut encoding = encode(control[0], &a, &b, &k2, rest);
        corrupt(&mut encoding, control[1], control[2]);
        let signature = match control[3] % 4 {
            0 => SignatureForm::Shaped,
            1 => SignatureForm::Valid { high: false },
            2 => SignatureForm::Valid { high: true },
            _ => SignatureForm::OtherDigest,
        };
        let mut der = if control[3] & 0x80 == 0 {
            rest.to_vec()
        } else {
            valid_der(&k, &digest)
        };
        corrupt(&mut der, control[5], control[3] >> 2);
        Self {
            a,
            b,
            k,
            k2,
            digest,
            encoding,
            signature,
            recovery: control[4] % 4,
            der,
        }
    }
}

fn shaped(raw: [u8; VALUE_BYTES], shape: u8) -> [u8; VALUE_BYTES] {
    let small = raw[VALUE_BYTES - 1];
    match shape % 8 {
        3 => offset(&HALF_N, small),
        4 => offset(&P, small),
        5 => offset(&N, small),
        6 => {
            let mut out = [0u8; VALUE_BYTES];
            out[VALUE_BYTES - 1] = small;
            out
        }
        7 => {
            let mut out = [0xff; VALUE_BYTES];
            out[VALUE_BYTES - 1] = !small;
            out
        }
        _ => raw,
    }
}

fn encode(
    form: u8,
    a: &[u8; VALUE_BYTES],
    b: &[u8; VALUE_BYTES],
    k2: &[u8; VALUE_BYTES],
    rest: &[u8],
) -> Vec<u8> {
    match form % 8 {
        0 => rest.to_vec(),
        1 => [&[0x02 | (form >> 7)][..], a].concat(),
        2 => [&[0x04][..], a, b].concat(),
        7 => vec![0x00],
        _ => {
            let point = multiple_of_g(k2);
            let uncompressed = point.to_sec1_point(false);
            let (x, y) = (uncompressed.x(), uncompressed.y());
            match (form % 8, x, y) {
                (3, _, _) => uncompressed.as_bytes().to_vec(),
                (4, _, _) => point.to_sec1_point(true).as_bytes().to_vec(),
                (5, Some(x), _) => [&[0x05][..], x].concat(),
                (6, Some(x), Some(y)) => [&[0x06 | (y[VALUE_BYTES - 1] & 1)][..], x, y].concat(),
                _ => vec![0x00],
            }
        }
    }
}

pub fn multiple_of_g(k2: &[u8; VALUE_BYTES]) -> k256::AffinePoint {
    (k256::ProjectivePoint::GENERATOR * reduced(k2)).to_affine()
}

pub fn reduced(value: &[u8; VALUE_BYTES]) -> k256::Scalar {
    use k256::elliptic_curve::ops::Reduce as _;
    k256::Scalar::reduce(&k256::FieldBytes::from(*value))
}

fn valid_der(k: &[u8; VALUE_BYTES], digest: &[u8; VALUE_BYTES]) -> Vec<u8> {
    let key = incumbent_key(k);
    let (signature, _) = key.sign_prehash_recoverable(digest);
    signature.to_der().as_bytes().to_vec()
}

pub fn incumbent_key(k: &[u8; VALUE_BYTES]) -> k256::ecdsa::SigningKey {
    let scalar = reduced(k);
    let scalar = if bool::from(scalar.is_zero()) {
        k256::Scalar::ONE
    } else {
        scalar
    };
    k256::ecdsa::SigningKey::from_bytes(&scalar.to_bytes()).expect("a nonzero scalar")
}
