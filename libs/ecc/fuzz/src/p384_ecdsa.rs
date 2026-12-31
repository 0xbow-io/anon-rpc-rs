use ecc_p384::PublicKey;
use ecc_p384::ecdsa::{self, Signature};
use p384::ecdsa::signature::hazmat::{PrehashSigner as _, PrehashVerifier as _};
use p384::elliptic_curve::ff::PrimeField as _;

use crate::common::{Counts, Names, comparator_self_test, corrupt, hex, offset, outcome};

const VALUE_BYTES: usize = 48;
const DIGEST_MAX: usize = 64;
pub const HEADER: usize = 3 * VALUE_BYTES + 3 + DIGEST_MAX + 4;
pub const RAW_MAX: usize = 112;
const DIGEST_LENGTHS: [usize; 3] = [32, 48, 64];

const N: [u8; VALUE_BYTES] = hex(
    b"ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
);

pub const CHECKS: [&str; 5] = [
    "fixed-decode",
    "der-decode",
    "der-encode",
    "verify",
    "verify-vartime",
];
const FIXED_DECODE: usize = 0;
const DER_DECODE: usize = 1;
const DER_ENCODE: usize = 2;
const VERIFY: usize = 3;
const VERIFY_VARTIME: usize = 4;

pub const CANARIES: [&str; 3] = ["digest-rightmost", "fixed-swapped", "der-trailing-octet"];
const DIGEST_RIGHTMOST: usize = 0;
const FIXED_SWAPPED: usize = 1;
const DER_TRAILING_OCTET: usize = 2;

pub static NAMES: Names = Names {
    checks: &CHECKS,
    canaries: &CANARIES,
    expected: &[],
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Form {
    Shaped,
    Valid { negated: bool },
    OtherDigest,
}

struct Input {
    key: [u8; VALUE_BYTES],
    r: [u8; VALUE_BYTES],
    s: [u8; VALUE_BYTES],
    digest: Vec<u8>,
    form: Form,
    der: Vec<u8>,
}

fn shaped(raw: [u8; VALUE_BYTES], shape: u8) -> [u8; VALUE_BYTES] {
    let small = raw[VALUE_BYTES - 1];
    match shape % 4 {
        1 => offset(&N, small),
        2 => {
            let mut out = [0u8; VALUE_BYTES];
            out[VALUE_BYTES - 1] = small;
            out
        }
        3 => {
            let mut out = [0xff; VALUE_BYTES];
            out[VALUE_BYTES - 1] = !small;
            out
        }
        _ => raw,
    }
}

impl Input {
    fn read(data: &[u8]) -> Self {
        let mut header = [0u8; HEADER];
        let (head, rest) = data.split_at(data.len().min(HEADER));
        header[..head.len()].copy_from_slice(head);
        let shapes = &header[3 * VALUE_BYTES..3 * VALUE_BYTES + 3];
        let value = |index: usize| {
            let mut raw = [0u8; VALUE_BYTES];
            raw.copy_from_slice(&header[index * VALUE_BYTES..(index + 1) * VALUE_BYTES]);
            shaped(raw, shapes[index])
        };
        let digest_start = 3 * VALUE_BYTES + 3;
        let control = &header[digest_start + DIGEST_MAX..];
        let digest_len = DIGEST_LENGTHS[usize::from(control[0]) % DIGEST_LENGTHS.len()];
        let mut digest = header[digest_start..digest_start + digest_len].to_vec();
        if control[0] & 0x80 != 0 {
            let edge = offset(&N, digest[0]);
            let used = digest_len.min(VALUE_BYTES);
            digest[..used].copy_from_slice(&edge[..used]);
        }
        let form = match control[1] % 4 {
            0 => Form::Shaped,
            1 => Form::Valid { negated: false },
            2 => Form::Valid { negated: true },
            _ => Form::OtherDigest,
        };
        let der_is_raw = control[1] & 0x80 == 0;
        let rest = &rest[..rest.len().min(RAW_MAX)];
        let mut input = Self {
            key: value(0),
            r: value(1),
            s: value(2),
            digest,
            form,
            der: rest.to_vec(),
        };
        if !der_is_raw {
            let bytes = input.signature_bytes();
            input.der = p384::ecdsa::Signature::from_slice(&bytes).map_or_else(
                |_| rest.to_vec(),
                |signature| signature.to_der().as_bytes().to_vec(),
            );
        }
        corrupt(&mut input.der, control[2], control[3]);
        input
    }

    fn signing_key(&self) -> p384::ecdsa::SigningKey {
        use p384::elliptic_curve::ops::Reduce as _;
        let scalar = p384::Scalar::reduce(&p384::FieldBytes::from(self.key));
        let scalar = if bool::from(scalar.is_zero()) {
            p384::Scalar::ONE
        } else {
            scalar
        };
        p384::ecdsa::SigningKey::from_bytes(&scalar.to_bytes()).expect("a nonzero scalar")
    }

    fn signature_bytes(&self) -> [u8; 2 * VALUE_BYTES] {
        let mut digest = self.digest.clone();
        if self.form == Form::OtherDigest {
            digest[0] ^= 1;
        }
        let signature: p384::ecdsa::Signature = self
            .signing_key()
            .sign_prehash(&digest)
            .expect("a digest of at least 24 octets signs");
        let mut bytes = [0u8; 2 * VALUE_BYTES];
        bytes.copy_from_slice(&signature.to_bytes());
        match self.form {
            Form::Shaped => {
                bytes[..VALUE_BYTES].copy_from_slice(&self.r);
                bytes[VALUE_BYTES..].copy_from_slice(&self.s);
            }
            Form::Valid { negated: true } => {
                let s: p384::Scalar = Option::from(p384::Scalar::from_repr(
                    <[u8; VALUE_BYTES]>::try_from(&bytes[VALUE_BYTES..])
                        .expect("48 octets")
                        .into(),
                ))
                .expect("a signature's s is below n");
                bytes[VALUE_BYTES..].copy_from_slice(&(-s).to_bytes());
            }
            _ => {}
        }
        bytes
    }
}

pub fn check(data: &[u8], counts: &mut Counts) {
    let input = Input::read(data);
    comparator_self_test(&input.key);
    counts.inputs += 1;
    let key = *input.signing_key().verifying_key();
    let ours_key = PublicKey::from_sec1(key.to_sec1_point(false).as_bytes())
        .expect("the incumbent's key decodes");
    let bytes = input.signature_bytes();

    counts.evaluate(FIXED_DECODE);
    let ours = Signature::from_bytes(&bytes).ok();
    let theirs = p384::ecdsa::Signature::from_slice(&bytes).ok();
    counts.agree(
        FIXED_DECODE,
        "p384",
        &outcome(ours.map(|s| s.to_bytes())),
        &outcome(theirs.map(|s| s.to_bytes().to_vec())),
    );

    counts.evaluate(VERIFY);
    let verdict = |signature: Option<Signature>, digest: &[u8]| {
        signature.is_some_and(|s| ecdsa::verify_prehash(&ours_key, digest, &s).is_ok())
    };
    let theirs_verdict = theirs.is_some_and(|s| key.verify_prehash(&input.digest, &s).is_ok());
    counts.agree(
        VERIFY,
        "p384",
        &[u8::from(verdict(ours, &input.digest))],
        &[u8::from(theirs_verdict)],
    );
    counts.evaluate(VERIFY_VARTIME);
    let vartime = ours
        .is_some_and(|s| ecc_p384::vartime::verify_prehash(&ours_key, &input.digest, &s).is_ok());
    counts.agree(
        VERIFY_VARTIME,
        "p384",
        &[u8::from(vartime)],
        &[u8::from(theirs_verdict)],
    );

    counts.evaluate(DER_DECODE);
    let ours_der = Signature::from_der(&input.der).ok();
    let theirs_der = p384::ecdsa::Signature::from_der(&input.der).ok();
    counts.agree(
        DER_DECODE,
        "p384",
        &outcome(ours_der.map(|s| s.to_bytes())),
        &outcome(theirs_der.map(|s| s.to_bytes().to_vec())),
    );
    if let (Some(ours_der), Some(theirs_der)) = (ours_der, theirs_der) {
        counts.evaluate(DER_ENCODE);
        let bytes = ours_der.to_bytes();
        let mut out = [0u8; RAW_MAX];
        let len = ecc_ecdsa::der::encode_signature(
            &bytes[..VALUE_BYTES],
            &bytes[VALUE_BYTES..],
            &mut out,
        )
        .expect("a P-384 signature fits 112 octets");
        counts.agree(
            DER_ENCODE,
            "p384",
            &out[..len],
            theirs_der.to_der().as_bytes(),
        );
        let mut trailing = input.der.clone();
        trailing.push(0);
        let theirs_trailing = p384::ecdsa::Signature::from_der(&trailing).ok();
        counts.canary(
            DER_TRAILING_OCTET,
            true,
            &outcome(Some(ours_der.to_bytes())),
            &outcome(theirs_trailing.map(|s| s.to_bytes().to_vec())),
        );
    }

    if input.digest.len() == DIGEST_MAX && theirs_verdict {
        let planted = verdict(ours, &input.digest[DIGEST_MAX - VALUE_BYTES..]);
        let distinct = input.digest[..VALUE_BYTES] != input.digest[DIGEST_MAX - VALUE_BYTES..];
        counts.canary(
            DIGEST_RIGHTMOST,
            distinct,
            &[u8::from(planted)],
            &[u8::from(theirs_verdict)],
        );
    }
    if let Some(theirs) = theirs {
        let mut swapped = [0u8; 2 * VALUE_BYTES];
        swapped[..VALUE_BYTES].copy_from_slice(&bytes[VALUE_BYTES..]);
        swapped[VALUE_BYTES..].copy_from_slice(&bytes[..VALUE_BYTES]);
        let planted = Signature::from_bytes(&swapped).ok();
        counts.canary(
            FIXED_SWAPPED,
            bytes[..VALUE_BYTES] != bytes[VALUE_BYTES..],
            &outcome(planted.map(|s| s.to_bytes())),
            &outcome(Some(theirs.to_bytes().to_vec())),
        );
    }
}
