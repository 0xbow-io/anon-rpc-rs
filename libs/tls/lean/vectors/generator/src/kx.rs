use ml_kem::{Decapsulate, KeyExport, MlKem1024, MlKem768};
use rustls::crypto::{ActiveKeyExchange, CompletedKeyExchange, SharedSecret, SupportedKxGroup};
use rustls::{Error, NamedGroup};

use crate::rand;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ec {
    X25519,
    P256,
    P384,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kem {
    MlKem768,
    MlKem1024,
}

#[derive(Debug, Clone, Copy)]
pub struct Group {
    pub code: u16,
    pub name: &'static str,
    pub ec: Ec,
    pub kem: Option<Kem>,
    pub kem_first: bool,
}

pub static X25519: Group = Group {
    code: 0x001d,
    name: "x25519",
    ec: Ec::X25519,
    kem: None,
    kem_first: false,
};
pub static SECP256R1: Group = Group {
    code: 0x0017,
    name: "secp256r1",
    ec: Ec::P256,
    kem: None,
    kem_first: false,
};
pub static SECP384R1: Group = Group {
    code: 0x0018,
    name: "secp384r1",
    ec: Ec::P384,
    kem: None,
    kem_first: false,
};
pub static X25519MLKEM768: Group = Group {
    code: 0x11ec,
    name: "X25519MLKEM768",
    ec: Ec::X25519,
    kem: Some(Kem::MlKem768),
    kem_first: true,
};
pub static SECP256R1MLKEM768: Group = Group {
    code: 0x11eb,
    name: "SecP256r1MLKEM768",
    ec: Ec::P256,
    kem: Some(Kem::MlKem768),
    kem_first: false,
};
pub static SECP384R1MLKEM1024: Group = Group {
    code: 0x11ed,
    name: "SecP384r1MLKEM1024",
    ec: Ec::P384,
    kem: Some(Kem::MlKem1024),
    kem_first: false,
};

#[derive(Debug, Clone)]
pub struct KeyRecord {
    pub server: bool,
    pub group: &'static str,
    pub ec_private: Vec<u8>,
    pub kem_secret: Option<Vec<u8>>,
    pub share: Vec<u8>,
}

impl Ec {
    fn share_len(self) -> usize {
        match self {
            Ec::X25519 => 32,
            Ec::P256 => 65,
            Ec::P384 => 97,
        }
    }

    fn keygen(self) -> (Vec<u8>, Vec<u8>) {
        match self {
            Ec::X25519 => {
                let mut sk = [0u8; 32];
                rand::fill(&mut sk);
                let pk = x25519_dalek::PublicKey::from(&x25519_dalek::StaticSecret::from(sk));
                (sk.to_vec(), pk.as_bytes().to_vec())
            }
            Ec::P256 => {
                let sk = scalar(32, |b| p256::SecretKey::from_slice(b).ok());
                let pk =
                    p256::elliptic_curve::sec1::ToSec1Point::to_sec1_point(&sk.public_key(), false);
                (sk.to_bytes().to_vec(), pk.as_bytes().to_vec())
            }
            Ec::P384 => {
                let sk = scalar(48, |b| p384::SecretKey::from_slice(b).ok());
                let pk =
                    p384::elliptic_curve::sec1::ToSec1Point::to_sec1_point(&sk.public_key(), false);
                (sk.to_bytes().to_vec(), pk.as_bytes().to_vec())
            }
        }
    }

    fn shared(self, private: &[u8], peer: &[u8]) -> Result<Vec<u8>, Error> {
        if peer.len() != self.share_len() {
            return Err(Error::General("ECDHE share of the wrong length".into()));
        }
        match self {
            Ec::X25519 => {
                let sk: [u8; 32] = private.try_into().expect("32-byte X25519 key");
                let pk: [u8; 32] = peer.try_into().expect("length checked");
                let ss = x25519_dalek::StaticSecret::from(sk)
                    .diffie_hellman(&x25519_dalek::PublicKey::from(pk));
                if !ss.was_contributory() {
                    return Err(Error::General("all-zero X25519 output".into()));
                }
                Ok(ss.as_bytes().to_vec())
            }
            Ec::P256 => {
                let sk = p256::SecretKey::from_slice(private).expect("valid scalar");
                let pk = p256::PublicKey::from_sec1_bytes(peer)
                    .map_err(|_| Error::General("bad P-256 point".into()))?;
                let ss = p256::ecdh::diffie_hellman(sk.to_nonzero_scalar(), pk.as_affine());
                Ok(ss.raw_secret_bytes().to_vec())
            }
            Ec::P384 => {
                let sk = p384::SecretKey::from_slice(private).expect("valid scalar");
                let pk = p384::PublicKey::from_sec1_bytes(peer)
                    .map_err(|_| Error::General("bad P-384 point".into()))?;
                let ss = p384::ecdh::diffie_hellman(sk.to_nonzero_scalar(), pk.as_affine());
                Ok(ss.raw_secret_bytes().to_vec())
            }
        }
    }
}

const SCALAR_DRAWS: usize = 64;

fn scalar<K>(len: usize, parse: impl Fn(&[u8]) -> Option<K>) -> K {
    for _ in 0..SCALAR_DRAWS {
        let mut b = vec![0u8; len];
        rand::fill(&mut b);
        if let Some(k) = parse(&b) {
            return k;
        }
    }
    panic!("no scalar in {SCALAR_DRAWS} draws");
}

impl Kem {
    fn ek_len(self) -> usize {
        match self {
            Kem::MlKem768 => 1184,
            Kem::MlKem1024 => 1568,
        }
    }

    fn ct_len(self) -> usize {
        match self {
            Kem::MlKem768 => 1088,
            Kem::MlKem1024 => 1568,
        }
    }

    fn keygen(self, seed: &[u8]) -> Vec<u8> {
        let seed = ml_kem::Seed::try_from(seed).expect("64-byte seed");
        match self {
            Kem::MlKem768 => ml_kem::DecapsulationKey::<MlKem768>::from_seed(seed)
                .encapsulation_key()
                .to_bytes()
                .to_vec(),
            Kem::MlKem1024 => ml_kem::DecapsulationKey::<MlKem1024>::from_seed(seed)
                .encapsulation_key()
                .to_bytes()
                .to_vec(),
        }
    }

    fn encaps(self, ek: &[u8], m: &[u8]) -> Result<(Vec<u8>, Vec<u8>), Error> {
        let m = ml_kem::B32::try_from(m).expect("32-byte randomness");
        let bad = |_| Error::General("bad ML-KEM encapsulation key".into());
        match self {
            Kem::MlKem768 => {
                let key = ml_kem::Key::<ml_kem::EncapsulationKey<MlKem768>>::try_from(ek)
                    .map_err(|_| Error::General("ek length".into()))?;
                let ek = ml_kem::EncapsulationKey::<MlKem768>::new(&key).map_err(bad)?;
                let (ct, ss) = ek.encapsulate_deterministic(&m);
                Ok((ct.to_vec(), ss.to_vec()))
            }
            Kem::MlKem1024 => {
                let key = ml_kem::Key::<ml_kem::EncapsulationKey<MlKem1024>>::try_from(ek)
                    .map_err(|_| Error::General("ek length".into()))?;
                let ek = ml_kem::EncapsulationKey::<MlKem1024>::new(&key).map_err(bad)?;
                let (ct, ss) = ek.encapsulate_deterministic(&m);
                Ok((ct.to_vec(), ss.to_vec()))
            }
        }
    }

    fn decaps(self, seed: &[u8], ct: &[u8]) -> Result<Vec<u8>, Error> {
        let seed = ml_kem::Seed::try_from(seed).expect("64-byte seed");
        let bad = |_| Error::General("ML-KEM ciphertext of the wrong length".into());
        match self {
            Kem::MlKem768 => {
                let dk = ml_kem::DecapsulationKey::<MlKem768>::from_seed(seed);
                Ok(dk.decapsulate_slice(ct).map_err(bad)?.to_vec())
            }
            Kem::MlKem1024 => {
                let dk = ml_kem::DecapsulationKey::<MlKem1024>::from_seed(seed);
                Ok(dk.decapsulate_slice(ct).map_err(bad)?.to_vec())
            }
        }
    }
}

fn order(kem_first: bool, ec: &[u8], kem: &[u8]) -> Vec<u8> {
    if kem_first {
        [kem, ec].concat()
    } else {
        [ec, kem].concat()
    }
}

fn split(kem_first: bool, ec_len: usize, b: &[u8]) -> (&[u8], &[u8]) {
    if kem_first {
        let (kem, ec) = b.split_at(b.len() - ec_len);
        (ec, kem)
    } else {
        b.split_at(ec_len)
    }
}

impl Group {
    fn named(&self) -> NamedGroup {
        NamedGroup::from(self.code)
    }
}

impl SupportedKxGroup for Group {
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let (ec_private, ec_share) = self.ec.keygen();
        let (kem_secret, share) = match self.kem {
            None => (None, ec_share),
            Some(kem) => {
                let mut seed = vec![0u8; 64];
                rand::fill(&mut seed);
                let ek = kem.keygen(&seed);
                (Some(seed), order(self.kem_first, &ec_share, &ek))
            }
        };
        let record = KeyRecord {
            server: false,
            group: self.name,
            ec_private,
            kem_secret,
            share,
        };
        rand::record(record.clone());
        Ok(Box::new(ClientKx {
            group: *self,
            record,
        }))
    }

    fn start_and_complete(&self, client_share: &[u8]) -> Result<CompletedKeyExchange, Error> {
        let ec_len = self.ec.share_len();
        let (ec_private, ec_share) = self.ec.keygen();
        let (kem_secret, share, secret) = match self.kem {
            None => {
                let ss = self.ec.shared(&ec_private, client_share)?;
                (None, ec_share, ss)
            }
            Some(kem) => {
                if client_share.len() != ec_len + kem.ek_len() {
                    return Err(Error::General(
                        "hybrid client share of the wrong length".into(),
                    ));
                }
                let (ec_peer, ek) = split(self.kem_first, ec_len, client_share);
                let mut m = vec![0u8; 32];
                rand::fill(&mut m);
                let (ct, kem_ss) = kem.encaps(ek, &m)?;
                let ec_ss = self.ec.shared(&ec_private, ec_peer)?;
                (
                    Some(m),
                    order(self.kem_first, &ec_share, &ct),
                    order(self.kem_first, &ec_ss, &kem_ss),
                )
            }
        };
        rand::record(KeyRecord {
            server: true,
            group: self.name,
            ec_private,
            kem_secret,
            share: share.clone(),
        });
        Ok(CompletedKeyExchange {
            group: self.named(),
            pub_key: share,
            secret: SharedSecret::from(secret),
        })
    }

    fn name(&self) -> NamedGroup {
        self.named()
    }
}

struct ClientKx {
    group: Group,
    record: KeyRecord,
}

impl ActiveKeyExchange for ClientKx {
    fn complete(self: Box<Self>, server_share: &[u8]) -> Result<SharedSecret, Error> {
        let g = self.group;
        let ec_len = g.ec.share_len();
        let secret = match g.kem {
            None => g.ec.shared(&self.record.ec_private, server_share)?,
            Some(kem) => {
                if server_share.len() != ec_len + kem.ct_len() {
                    return Err(Error::General(
                        "hybrid server share of the wrong length".into(),
                    ));
                }
                let (ec_peer, ct) = split(g.kem_first, ec_len, server_share);
                let seed = self
                    .record
                    .kem_secret
                    .as_ref()
                    .expect("hybrid key has a seed");
                let kem_ss = kem.decaps(seed, ct)?;
                let ec_ss = g.ec.shared(&self.record.ec_private, ec_peer)?;
                order(g.kem_first, &ec_ss, &kem_ss)
            }
        };
        Ok(SharedSecret::from(secret))
    }

    fn pub_key(&self) -> &[u8] {
        &self.record.share
    }

    fn group(&self) -> NamedGroup {
        self.group.named()
    }
}

pub fn rejection(group: &str, seed: &[u8], server_share: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
    let g = [&X25519MLKEM768, &SECP256R1MLKEM768, &SECP384R1MLKEM1024]
        .into_iter()
        .find(|g| g.name == group)?;
    let kem = g.kem?;
    let (_, ct) = split(g.kem_first, g.ec.share_len(), server_share);
    let mut ct = ct.to_vec();
    ct[0] ^= 1;
    let ss = kem.decaps(seed, &ct).ok()?;
    Some((ct, ss))
}

pub fn ecdh(group: &Group, private: &[u8], peer: &[u8]) -> Vec<u8> {
    group.ec.shared(private, peer).expect("an ECDH share")
}
