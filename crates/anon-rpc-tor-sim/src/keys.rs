use rsa::pkcs1::{DecodeRsaPrivateKey, EncodeRsaPublicKey};
use rsa::{Pkcs1v15Sign, RsaPrivateKey};

const FIXTURE: &str = include_str!("../fixtures/rsa-keys.txt");

pub struct RsaKey {
    private: RsaPrivateKey,
    pub public_der: Vec<u8>,
    pub bits: u32,
}

impl RsaKey {
    pub fn sign_unprefixed(&self, digest: &[u8]) -> Vec<u8> {
        self.private
            .sign(Pkcs1v15Sign::new_unprefixed(), digest)
            .expect("an RSA key from the fixture signs a digest shorter than its modulus")
    }

    pub fn rsa_id(&self) -> [u8; 20] {
        sha1::sha1(&self.public_der)
    }
}

pub fn pool(bits: u32) -> Vec<RsaKey> {
    FIXTURE
        .lines()
        .filter(|line| !line.starts_with('#'))
        .filter_map(|line| {
            let mut fields = line.split(' ').skip(1);
            let key_bits: u32 = fields.next()?.strip_prefix("bits=")?.parse().ok()?;
            let der = hex(fields.next()?.strip_prefix("der=")?);
            (key_bits == bits).then(|| {
                let private =
                    RsaPrivateKey::from_pkcs1_der(&der).expect("fixture keys are PKCS#1 DER");
                let public_der = private
                    .to_public_key()
                    .to_pkcs1_der()
                    .expect("an RSA public key encodes")
                    .into_vec();
                RsaKey {
                    private,
                    public_der,
                    bits,
                }
            })
        })
        .collect()
}

pub fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).expect("fixture hex"))
        .collect()
}
