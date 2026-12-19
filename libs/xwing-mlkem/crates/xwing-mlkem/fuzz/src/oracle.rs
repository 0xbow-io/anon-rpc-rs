use libcrux_ml_kem::mlkem1024::{
    MlKem1024Ciphertext, MlKem1024KeyPair, MlKem1024PublicKey, decapsulate, encapsulate,
    generate_key_pair, validate_public_key,
};
use p384::elliptic_curve::PrimeField as _;
use p384::elliptic_curve::group::Group as _;
use p384::elliptic_curve::sec1::{FromEncodedPoint as _, ToEncodedPoint as _};
use sha3::Digest;
use shake::{ExtendableOutput as _, Update as _, XofReader as _};

pub const PQ_EK: usize = 1568;
pub const PQ_CT: usize = 1568;
pub const NELEM: usize = 97;
const NSCALAR: usize = 48;
const LABEL: &[u8] = b"MLKEM1024-P384";

pub struct KeyPair {
    pub pq: MlKem1024KeyPair,
    pub dk_t: p384::Scalar,
    pub ek_t: [u8; NELEM],
}

impl KeyPair {
    pub fn encapsulation_key(&self) -> Vec<u8> {
        [self.pq.public_key().as_slice(), self.ek_t.as_slice()].concat()
    }
}

pub fn random_scalar(seed: &[u8]) -> Option<p384::Scalar> {
    let bytes: [u8; NSCALAR] = seed.try_into().ok()?;
    let scalar: Option<p384::Scalar> = p384::Scalar::from_repr(bytes.into()).into();
    scalar.filter(|k| !bool::from(k.is_zero()))
}

pub fn random_scalar_bytes(seed: &[u8]) -> Option<[u8; NSCALAR]> {
    random_scalar(seed).map(|scalar| scalar.to_bytes().into())
}

pub fn element(bytes: &[u8]) -> Option<p384::AffinePoint> {
    if bytes.len() != NELEM {
        return None;
    }
    let encoded = p384::EncodedPoint::from_bytes(bytes).ok()?;
    let point: Option<p384::AffinePoint> = p384::AffinePoint::from_encoded_point(&encoded).into();
    point.filter(|p| !bool::from(p384::ProjectivePoint::from(*p).is_identity()))
}

pub fn exp(point: &p384::AffinePoint, scalar: &p384::Scalar) -> Option<[u8; NELEM]> {
    let product = (p384::ProjectivePoint::from(*point) * scalar).to_affine();
    product.to_encoded_point(false).as_bytes().try_into().ok()
}

fn shared_secret(point: &p384::AffinePoint, scalar: &p384::Scalar) -> Option<[u8; 48]> {
    let product = exp(point, scalar)?;
    product[1..49].try_into().ok()
}

pub fn combiner(ss_pq: &[u8], ss_t: &[u8], ct_t: &[u8], ek_t: &[u8]) -> [u8; 32] {
    let mut kdf = sha3::Sha3_256::new();
    for part in [ss_pq, ss_t, ct_t, ek_t, LABEL] {
        Digest::update(&mut kdf, part);
    }
    kdf.finalize().into()
}

pub fn key_pair(seed: &[u8; 32]) -> Option<KeyPair> {
    let mut expanded = [0u8; 112];
    let mut prg = shake::Shake256::default();
    prg.update(seed);
    prg.finalize_xof().read(&mut expanded);
    let pq_seed: [u8; 64] = expanded[..64].try_into().expect("64 octets");
    let pq = generate_key_pair(pq_seed);
    let dk_t = random_scalar(&expanded[64..])?;
    let ek_t = exp(&p384::AffinePoint::GENERATOR, &dk_t)?;
    Some(KeyPair { pq, dk_t, ek_t })
}

pub fn pq_key_valid(ek: &[u8]) -> bool {
    let pk: [u8; PQ_EK] = ek[..PQ_EK]
        .try_into()
        .expect("an encapsulation key's ML-KEM half");
    validate_public_key(&MlKem1024PublicKey::from(pk))
}

pub fn encapsulate_derand(ek: &[u8], randomness: &[u8; 80]) -> Option<(Vec<u8>, [u8; 32])> {
    let (ek_pq, ek_t) = ek.split_at(PQ_EK);
    let pk: [u8; PQ_EK] = ek_pq.try_into().ok()?;
    let point = element(ek_t)?;
    let m: [u8; 32] = randomness[..32].try_into().expect("32 octets");
    let sk_e = random_scalar(&randomness[32..])?;
    let (ct_pq, ss_pq) = encapsulate(&MlKem1024PublicKey::from(pk), m);
    let ct_t = exp(&p384::AffinePoint::GENERATOR, &sk_e)?;
    let ss_t = shared_secret(&point, &sk_e)?;
    let ss = combiner(&ss_pq, &ss_t, &ct_t, ek_t);
    Some(([ct_pq.as_slice(), ct_t.as_slice()].concat(), ss))
}

pub fn decapsulate_with(keys: &KeyPair, ct: &[u8]) -> Option<[u8; 32]> {
    let (ct_pq, ct_t) = ct.split_at(PQ_CT);
    let ct_pq: [u8; PQ_CT] = ct_pq.try_into().ok()?;
    let ss_pq = decapsulate(keys.pq.private_key(), &MlKem1024Ciphertext::from(ct_pq));
    let point = element(ct_t)?;
    let ss_t = shared_secret(&point, &keys.dk_t)?;
    Some(combiner(&ss_pq, &ss_t, ct_t, &keys.ek_t))
}
