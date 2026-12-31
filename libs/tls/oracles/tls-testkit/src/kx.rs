use aws_lc_rs::{agreement, kem};
use rustls::crypto::{ActiveKeyExchange, CompletedKeyExchange, SharedSecret, SupportedKxGroup};
use rustls::{Error, NamedGroup, PeerMisbehaved};

const CODE: u16 = 0x11ed;
const POINT: usize = 97;
const EK: usize = 1568;
const CT: usize = 1568;

#[derive(Debug)]
pub struct SecP384r1MlKem1024;

pub static SECP384R1MLKEM1024: &dyn SupportedKxGroup = &SecP384r1MlKem1024;

fn bad_share() -> Error {
    PeerMisbehaved::InvalidKeyShare.into()
}

struct Client {
    ecdh: agreement::PrivateKey,
    dk: kem::DecapsulationKey<kem::AlgorithmId>,
    share: Vec<u8>,
}

impl SupportedKxGroup for SecP384r1MlKem1024 {
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let fail = |_| Error::General("key generation".into());
        let ecdh = agreement::PrivateKey::generate(&agreement::ECDH_P384).map_err(fail)?;
        let dk = kem::DecapsulationKey::generate(&kem::ML_KEM_1024).map_err(fail)?;
        let mut share = ecdh.compute_public_key().map_err(fail)?.as_ref().to_vec();
        let ek = dk.encapsulation_key().map_err(fail)?;
        share.extend_from_slice(ek.key_bytes().map_err(fail)?.as_ref());
        Ok(Box::new(Client { ecdh, dk, share }))
    }

    fn start_and_complete(&self, client_share: &[u8]) -> Result<CompletedKeyExchange, Error> {
        if client_share.len() != POINT + EK {
            return Err(bad_share());
        }
        let (point, ek) = client_share.split_at(POINT);
        let ek = kem::EncapsulationKey::new(&kem::ML_KEM_1024, ek).map_err(|_| bad_share())?;
        let (ct, ss_k) = ek.encapsulate().map_err(|_| bad_share())?;
        let ecdh = agreement::PrivateKey::generate(&agreement::ECDH_P384)
            .map_err(|_| Error::General("key generation".into()))?;
        let mut secret = agreement::agree(
            &ecdh,
            agreement::UnparsedPublicKey::new(&agreement::ECDH_P384, point),
            bad_share(),
            |s| Ok(s.to_vec()),
        )?;
        secret.extend_from_slice(ss_k.as_ref());
        let mut pub_key = ecdh
            .compute_public_key()
            .map_err(|_| bad_share())?
            .as_ref()
            .to_vec();
        pub_key.extend_from_slice(ct.as_ref());
        Ok(CompletedKeyExchange {
            group: self.name(),
            pub_key,
            secret: SharedSecret::from(secret),
        })
    }

    fn name(&self) -> NamedGroup {
        NamedGroup::from(CODE)
    }
}

impl ActiveKeyExchange for Client {
    fn complete(self: Box<Self>, server_share: &[u8]) -> Result<SharedSecret, Error> {
        if server_share.len() != POINT + CT {
            return Err(bad_share());
        }
        let (point, ct) = server_share.split_at(POINT);
        let mut secret = agreement::agree(
            &self.ecdh,
            agreement::UnparsedPublicKey::new(&agreement::ECDH_P384, point),
            bad_share(),
            |s| Ok(s.to_vec()),
        )?;
        let ss = self
            .dk
            .decapsulate(kem::Ciphertext::from(ct))
            .map_err(|_| bad_share())?;
        secret.extend_from_slice(ss.as_ref());
        Ok(SharedSecret::from(secret))
    }

    fn pub_key(&self) -> &[u8] {
        &self.share
    }

    fn group(&self) -> NamedGroup {
        NamedGroup::from(CODE)
    }
}
