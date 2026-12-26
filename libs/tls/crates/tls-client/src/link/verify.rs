use core::cell::Cell;

use x509_verify::DateTime;
use x509_verify::signature::PublicKey;

use super::leaf::{LEAF_DIGEST_LEN, leaf_key};
use crate::client::ServerName;
use crate::codec::copy_prefix;
use crate::error::Error;
use crate::messages::Chain;
use crate::provider::Provider;
use crate::suite::MAX_HASH_LEN;
use crate::verify::Authenticator;

#[derive(Debug, Default)]
pub struct LinkVerifier {
    leaf_sha256: Cell<Option<[u8; LEAF_DIGEST_LEN]>>,
}

impl LinkVerifier {
    pub const fn new() -> Self {
        Self {
            leaf_sha256: Cell::new(None),
        }
    }

    pub fn leaf_sha256(&self) -> Option<[u8; LEAF_DIGEST_LEN]> {
        self.leaf_sha256.get()
    }
}

impl<P: Provider> Authenticator<P> for LinkVerifier {
    fn authenticate<'k>(
        &self,
        p: &P,
        chain: &Chain<'k>,
        _server: ServerName<'_>,
        _now: DateTime,
    ) -> Result<PublicKey<'k>, Error> {
        let mut digest = [0u8; MAX_HASH_LEN];
        let key = leaf_key(p, chain, &mut digest);
        if key.is_ok() {
            let mut leaf_sha256 = [0u8; LEAF_DIGEST_LEN];
            copy_prefix(&mut leaf_sha256, &digest);
            self.leaf_sha256.set(Some(leaf_sha256));
        }
        key
    }
}
