use aes_gcm::ctr::Aes128Ctr;
use anon_rpc_tor::crypt::{Body, SendmeTag, TOR1_MATERIAL_LEN};

const DIGEST_START: usize = 5;
const DIGEST_END: usize = 9;

pub struct RelayLayer {
    forward_cipher: Aes128Ctr,
    forward_digest: sha1::Sha1,
    backward_cipher: Aes128Ctr,
    backward_digest: sha1::Sha1,
}

impl RelayLayer {
    pub fn new(material: &[u8; TOR1_MATERIAL_LEN]) -> Self {
        let (df, rest) = material.split_at(20);
        let (db, rest) = rest.split_at(20);
        let (kf, rest) = rest.split_at(16);
        let (kb, _) = rest.split_at(16);
        let (kf, kb): (&[u8; 16], &[u8; 16]) = (kf.try_into().unwrap(), kb.try_into().unwrap());
        let mut forward_digest = sha1::Sha1::new();
        forward_digest.update(df);
        let mut backward_digest = sha1::Sha1::new();
        backward_digest.update(db);
        Self {
            forward_cipher: Aes128Ctr::new(kf, &[0; 16]),
            forward_digest,
            backward_cipher: Aes128Ctr::new(kb, &[0; 16]),
            backward_digest,
        }
    }

    pub fn decrypt_forward(&mut self, body: &mut Body) -> Option<SendmeTag> {
        self.forward_cipher.apply(body);
        if body[1..3] != [0, 0] {
            return None;
        }
        let mut trial = self.forward_digest.clone();
        trial.update(&body[..DIGEST_START]);
        trial.update(&[0; DIGEST_END - DIGEST_START]);
        trial.update(&body[DIGEST_END..]);
        let tag = trial.clone().finalize();
        if body[DIGEST_START..DIGEST_END] == tag[..DIGEST_END - DIGEST_START] {
            self.forward_digest = trial;
            Some(tag)
        } else {
            None
        }
    }

    pub fn originate(&mut self, body: &mut Body) -> SendmeTag {
        body[1..3].fill(0);
        body[DIGEST_START..DIGEST_END].fill(0);
        self.backward_digest.update(body);
        let tag = self.backward_digest.clone().finalize();
        body[DIGEST_START..DIGEST_END].copy_from_slice(&tag[..DIGEST_END - DIGEST_START]);
        self.backward_cipher.apply(body);
        tag
    }

    pub fn encrypt_backward(&mut self, body: &mut Body) {
        self.backward_cipher.apply(body);
    }
}
