use p384::elliptic_curve::sec1::ToEncodedPoint;

pub const VALUE_BYTES: usize = 48;
const VALUES: usize = 4;
pub const HEADER: usize = VALUES * VALUE_BYTES + VALUES + 4;
const RAW_MAX: usize = 100;
pub const SEED_MAX: usize = 3 * VALUE_BYTES + 20;

pub const P: [u8; VALUE_BYTES] = crate::common::hex(
    b"fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff",
);
pub const N: [u8; VALUE_BYTES] = crate::common::hex(
    b"ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
);

#[derive(Clone, Debug)]
pub struct Input {
    pub a: [u8; VALUE_BYTES],
    pub b: [u8; VALUE_BYTES],
    pub k: [u8; VALUE_BYTES],
    pub encoding: Vec<u8>,
    pub seed: Vec<u8>,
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
        let (a, b, k, k2) = (value(0), value(1), value(2), value(3));
        let control = &header[VALUES * VALUE_BYTES + VALUES..];
        let mut encoding = encode(control[0], &a, &b, &k2, rest);
        corrupt(&mut encoding, control[1], control[2]);
        let seed_len = usize::from(control[3]) % (SEED_MAX + 1);
        let seed = [k, k2, a, b].concat()[..seed_len].to_vec();
        Self {
            a,
            b,
            k,
            encoding,
            seed,
        }
    }
}

fn shaped(raw: [u8; VALUE_BYTES], shape: u8) -> [u8; VALUE_BYTES] {
    let small = raw[VALUE_BYTES - 1];
    match shape % 8 {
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

fn offset(edge: &[u8; VALUE_BYTES], small: u8) -> [u8; VALUE_BYTES] {
    let mut out = *edge;
    let mut delta = i32::from(small) - 128;
    let mut index = VALUE_BYTES;
    while delta != 0 && index > 0 {
        index -= 1;
        let sum = i32::from(out[index]) + delta;
        out[index] = sum.rem_euclid(256).to_le_bytes()[0];
        delta = sum.div_euclid(256);
    }
    out
}

fn encode(
    form: u8,
    a: &[u8; VALUE_BYTES],
    b: &[u8; VALUE_BYTES],
    k2: &[u8; VALUE_BYTES],
    rest: &[u8],
) -> Vec<u8> {
    match form % 8 {
        0 => rest[..rest.len().min(RAW_MAX)].to_vec(),
        1 => [&[0x02 | (form >> 7)][..], a].concat(),
        2 => [&[0x04][..], a, b].concat(),
        7 => vec![0x00],
        _ => {
            let point = multiple_of_g(k2);
            let uncompressed = point.to_encoded_point(false);
            let (x, y) = (uncompressed.x(), uncompressed.y());
            match (form % 8, x, y) {
                (3, _, _) => uncompressed.as_bytes().to_vec(),
                (4, _, _) => point.to_encoded_point(true).as_bytes().to_vec(),
                (5, Some(x), _) => [&[0x05][..], x].concat(),
                (6, Some(x), Some(y)) => [&[0x06 | (y[VALUE_BYTES - 1] & 1)][..], x, y].concat(),
                _ => vec![0x00],
            }
        }
    }
}

fn multiple_of_g(k2: &[u8; VALUE_BYTES]) -> p384::AffinePoint {
    use p384::elliptic_curve::ops::Reduce;
    let scalar = <p384::Scalar as Reduce<p384::U384>>::reduce_bytes(&(*k2).into());
    (p384::ProjectivePoint::GENERATOR * scalar).to_affine()
}

fn corrupt(encoding: &mut Vec<u8>, position: u8, how: u8) {
    if encoding.is_empty() {
        return;
    }
    let index = usize::from(position) % encoding.len();
    match how % 4 {
        2 => encoding[index] ^= how | 1,
        3 if position.is_multiple_of(2) => {
            encoding.pop();
        }
        3 => encoding.push(how),
        _ => {}
    }
}
