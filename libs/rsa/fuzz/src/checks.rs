use num_bigint_dig::BigUint;
use rsa::BoxedUint;
use rsa::traits::PublicKeyParts as _;

use crate::encode;
use crate::harness::{
    AWS_LC_EXPONENT_ABOVE_LIMIT, AWS_LC_LEADING_ZERO, AWS_LC_MODULUS_BELOW_MINIMUM,
    AWS_LC_NO_PARAMETERS, Counts, OURS_AWS_LC, OURS_RUSTCRYPTO, PKCS1_SIGNATURE,
    RUSTCRYPTO_EXPONENT_ABOVE_LIMIT, UNMUTATED_ACCEPTED, agree,
};
use crate::input::{HASHES, Input, Mutation, Scheme};
use crate::keys::{Signer, signer};
use crate::oracles;

const EXPONENT_LIMIT_BITS: usize = 33;

#[derive(Debug)]
pub struct Case {
    pub key: usize,
    pub mutation: Mutation,
    pub sign_scheme: Scheme,
    pub verify_scheme: Scheme,
    pub bits: usize,
    pub n: Vec<u8>,
    pub e: Vec<u8>,
    pub message: Vec<u8>,
    pub signature: Vec<u8>,
    pub encodable: bool,
    pub baseline: Option<Vec<u8>>,
}

pub struct Outcome {
    pub ours: bool,
    pub rustcrypto: Option<bool>,
    pub aws_lc: Option<bool>,
    pub baseline_accepted: Option<bool>,
    pub rustcrypto_signature: Option<Vec<u8>>,
}

impl Case {
    pub fn build(input: &Input) -> Self {
        let key = signer(input.key);
        let k = key.n.len();
        let (mut m, encodable) = encoded(input, key);
        let mutation = mutate_encoding(input.mutation, key, &mut m);
        let signature = sign(key, &m);
        let mut case = Self {
            key: input.key,
            mutation,
            sign_scheme: input.scheme,
            verify_scheme: input.scheme,
            bits: key.bits,
            n: key.n.clone(),
            e: key.e.clone(),
            message: input.message.clone(),
            signature,
            encodable,
            baseline: None,
        };
        if mutation == (Mutation::TopOctet { value: m[0] }) {
            m[0] = 0;
            case.baseline = Some(sign(key, &m));
        }
        case.mutate_after_signing(key, &m, k);
        case
    }

    fn mutate_after_signing(&mut self, key: &Signer, m: &[u8], k: usize) {
        match self.mutation {
            Mutation::SignatureBit { index, bit } => {
                let at = index % self.signature.len();
                self.signature[at] ^= bit;
            }
            Mutation::SignaturePlusModulus => {
                let sum = BigUint::from_bytes_be(&self.signature) + &key.modulus;
                if sum.bits() <= 8 * k {
                    self.baseline = Some(self.signature.clone());
                    self.signature = i2osp(&sum, k);
                } else {
                    self.mutation = Mutation::None;
                }
            }
            Mutation::SignatureLonger => self.signature.insert(0, 0),
            Mutation::SignatureShorter => {
                self.signature.remove(0);
            }
            Mutation::MessageBit { index, bit } => match self.message.len() {
                0 => self.message.push(bit),
                len => self.message[index % len] ^= bit,
            },
            Mutation::ModulusLeadingZero => self.n.insert(0, 0),
            Mutation::ExponentLeadingZero => self.e.insert(0, 0),
            Mutation::ExponentOne => {
                self.e = vec![1];
                self.signature = m.to_vec();
            }
            Mutation::ExponentBumped => {
                self.e = (BigUint::from_bytes_be(&self.e) + 2u32).to_bytes_be();
            }
            Mutation::ExponentLarge => {
                self.e.clone_from(&key.large_e);
                let s = BigUint::from_bytes_be(m).modpow(&key.large_d, &key.modulus);
                self.signature = i2osp(&s, k);
            }
            Mutation::ParamsOff => self.verify_scheme = params_off(self.sign_scheme),
            Mutation::None | Mutation::EncodedBit { .. } | Mutation::TopOctet { .. } => {}
        }
    }
}

fn encoded(input: &Input, key: &Signer) -> (Vec<u8>, bool) {
    let k = key.n.len();
    let em = match input.scheme {
        Scheme::Pss { hash, salt_len } => {
            let salt = encode::salt(input.salt_seed, salt_len);
            encode::pss(hash, &input.message, &salt, key.bits - 1)
        }
        Scheme::Pkcs1 { hash } => encode::pkcs1(hash, &input.message, k),
    };
    if let Some(em) = em {
        let mut m = vec![0u8; k - em.len()];
        m.extend(em);
        (m, true)
    } else {
        let mut m = encode::salt(input.salt_seed ^ 0x5a, k);
        m[0] = 0;
        (m, false)
    }
}

fn mutate_encoding(mutation: Mutation, key: &Signer, m: &mut [u8]) -> Mutation {
    let em_len = (key.bits - 1).div_ceil(8);
    let skipped = m.len() - em_len;
    let original = m.to_vec();
    let applied = match mutation {
        Mutation::EncodedBit { index, bit } => {
            m[skipped + index % em_len] ^= bit;
            mutation
        }
        Mutation::TopOctet { value } if skipped == 1 => {
            m[0] = 1 + value % key.n[0];
            Mutation::TopOctet { value: m[0] }
        }
        Mutation::TopOctet { .. } => Mutation::None,
        _ => return mutation,
    };
    if *m >= *key.n {
        m.copy_from_slice(&original);
        return Mutation::None;
    }
    applied
}

fn params_off(scheme: Scheme) -> Scheme {
    match scheme {
        Scheme::Pss { hash, salt_len } => Scheme::Pss {
            hash,
            salt_len: salt_len + 1,
        },
        Scheme::Pkcs1 { hash } => {
            let at = HASHES
                .iter()
                .position(|&h| h == hash)
                .expect("a signing hash");
            Scheme::Pkcs1 {
                hash: HASHES[(at + 1) % HASHES.len()],
            }
        }
    }
}

fn sign(key: &Signer, m: &[u8]) -> Vec<u8> {
    let c = BoxedUint::from_be_slice(m, key.private.n_bits_precision())
        .expect("the representative has k octets");
    let s = rsa::hazmat::rsa_decrypt_and_check(&key.private, None::<&mut Unblinded>, &c)
        .expect("a representative below n signs");
    let s = s.to_be_bytes_trimmed_vartime();
    i2osp(&BigUint::from_bytes_be(&s), key.n.len())
}

pub fn i2osp(value: &BigUint, len: usize) -> Vec<u8> {
    let bytes = value.to_bytes_be();
    assert!(bytes.len() <= len, "the value fits in {len} octets");
    let mut out = vec![0u8; len - bytes.len()];
    out.extend(bytes);
    out
}

struct Unblinded;

impl rsa::rand_core::TryRng for Unblinded {
    type Error = core::convert::Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        unreachable!("signing is unblinded")
    }

    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        unreachable!("signing is unblinded")
    }

    fn try_fill_bytes(&mut self, _dest: &mut [u8]) -> Result<(), Self::Error> {
        unreachable!("signing is unblinded")
    }
}

impl rsa::rand_core::TryCryptoRng for Unblinded {}

pub fn compare(case: &Case, counts: &mut Counts) -> Outcome {
    let ours = oracles::ours(
        &case.n,
        &case.e,
        case.verify_scheme,
        &case.message,
        &case.signature,
    );
    counts.verdict(ours);
    counts.absorb(&case.signature);
    let mut outcome = Outcome {
        ours: ours.accepted(),
        rustcrypto: None,
        aws_lc: None,
        baseline_accepted: None,
        rustcrypto_signature: None,
    };
    compare_rustcrypto(case, &mut outcome, counts);
    compare_aws_lc(case, &mut outcome, counts);
    unmutated(case, &mut outcome, counts);
    outcome
}

fn compare_rustcrypto(case: &Case, outcome: &mut Outcome, counts: &mut Counts) {
    let theirs = oracle_or!(
        oracles::rustcrypto(
            &case.n,
            &case.e,
            case.verify_scheme,
            &case.message,
            &case.signature,
        ),
        outcome.ours && !exponent_above_limit(&case.e)
    );
    counts.absorb(&[u8::from(theirs)]);
    if exponent_above_limit(&case.e) {
        assert!(!theirs, "rsa 0.10.0 refuses e above 2^33 - 1 on {case:?}");
        counts.class(RUSTCRYPTO_EXPONENT_ABOVE_LIMIT, outcome.ours != theirs);
        return;
    }
    let verdicts = (&[u8::from(outcome.ours)][..], &[u8::from(theirs)][..]);
    agree(counts, OURS_RUSTCRYPTO, "rsa 0.10.0", verdicts, case);
    outcome.rustcrypto = Some(theirs);
    if let (Scheme::Pss { .. }, Mutation::SignaturePlusModulus | Mutation::TopOctet { .. }) =
        (case.verify_scheme, case.mutation)
    {
        outcome.baseline_accepted = Some(baseline_accepted(case));
    }
}

fn baseline_accepted(case: &Case) -> bool {
    let baseline = case
        .baseline
        .as_ref()
        .expect("the mutation keeps a baseline");
    oracles::ours(
        &case.n,
        &case.e,
        case.verify_scheme,
        &case.message,
        baseline,
    )
    .accepted()
}

fn compare_aws_lc(case: &Case, outcome: &mut Outcome, counts: &mut Counts) {
    let Some(min_bits) = oracles::aws_lc_min_bits(case.verify_scheme) else {
        #[cfg(feature = "oracle")]
        assert!(oracles::aws_lc_params(case.verify_scheme).is_none());
        counts.class(AWS_LC_NO_PARAMETERS, false);
        return;
    };
    let class = if case.n[0] == 0 || case.e[0] == 0 {
        Some(AWS_LC_LEADING_ZERO)
    } else if exponent_above_limit(&case.e) {
        Some(AWS_LC_EXPONENT_ABOVE_LIMIT)
    } else if case.bits < min_bits {
        Some(AWS_LC_MODULUS_BELOW_MINIMUM)
    } else {
        None
    };
    let theirs = oracle_or!(
        {
            let (params, aws_lc_min) = oracles::aws_lc_params(case.verify_scheme)
                .expect("aws-lc-rs has the parameters aws_lc_min_bits names");
            assert_eq!(aws_lc_min, min_bits, "on {case:?}");
            oracles::aws_lc(params, &case.n, &case.e, &case.message, &case.signature)
        },
        outcome.ours && class.is_none()
    );
    counts.absorb(&[u8::from(theirs)]);
    let Some(class) = class else {
        let verdicts = (&[u8::from(outcome.ours)][..], &[u8::from(theirs)][..]);
        agree(counts, OURS_AWS_LC, "aws-lc-rs 1.19.0", verdicts, case);
        outcome.aws_lc = Some(theirs);
        return;
    };
    assert!(
        !theirs,
        "{} makes aws-lc-rs refuse {case:?}",
        crate::harness::CLASSES[class]
    );
    counts.class(class, outcome.ours != theirs);
}

fn exponent_above_limit(e: &[u8]) -> bool {
    BigUint::from_bytes_be(e).bits() > EXPONENT_LIMIT_BITS
}

fn unmutated(case: &Case, outcome: &mut Outcome, counts: &mut Counts) {
    if case.mutation != Mutation::None || !case.encodable {
        return;
    }
    let accepted = (&[u8::from(outcome.ours)][..], &[1u8][..]);
    agree(counts, UNMUTATED_ACCEPTED, "the signer", accepted, case);
    #[cfg_attr(
        not(feature = "oracle"),
        expect(unused_variables, reason = "only the oracle signs with the hash")
    )]
    let Scheme::Pkcs1 { hash } = case.sign_scheme else {
        return;
    };
    let theirs = oracle_or!(
        {
            let key = &signer(case.key).private;
            let hashed = encode::digest(hash, &[&case.message]);
            key.sign(oracles::pkcs1_padding(hash), &hashed)
                .expect("RustCrypto signs what the harness encoded")
        },
        case.signature.clone()
    );
    agree(
        counts,
        PKCS1_SIGNATURE,
        "rsa 0.10.0",
        (&case.signature, &theirs),
        case,
    );
    outcome.rustcrypto_signature = Some(theirs);
}
