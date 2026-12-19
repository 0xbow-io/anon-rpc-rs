use ecc_p384::hybrid;
use ml_kem::mlkem1024;

pub const PQ_EK: usize = mlkem1024::ENCAPSULATION_KEY_LEN;

pub fn random_scalar_bytes(seed: &[u8]) -> Option<[u8; 48]> {
    hybrid::random_scalar(seed).ok().map(|scalar| {
        let mut bytes = [0u8; 48];
        scalar.write_be_bytes(&mut bytes);
        bytes
    })
}

pub fn element(bytes: &[u8]) -> Option<[u8; hybrid::NSS]> {
    hybrid::element_to_shared_secret(bytes).ok()
}

pub fn pq_key_valid(ek: &[u8]) -> bool {
    let pk: &[u8; PQ_EK] = ek[..PQ_EK]
        .try_into()
        .expect("an encapsulation key's ML-KEM half");
    mlkem1024::EncapsulationKey::from_bytes(pk).is_ok()
}
