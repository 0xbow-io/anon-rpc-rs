use std::sync::Arc;

use tls_client::verify::ServerVerifier;
use tls_client_floor::known::{ChainMemo, Chains};
use x509_verify::path::ReferenceId;
use x509_verify::signature::Verifier;
use x509_verify::{DateTime, Error};

use crate::bounds::PARTITION_BYTES_MAX;
use crate::config::TlsConfig;

pub(crate) struct Trust {
    config: Arc<TlsConfig>,
    memo: Box<dyn ChainMemo + Send>,
}

impl Trust {
    pub(crate) fn new(config: Arc<TlsConfig>, memo: Box<dyn ChainMemo + Send>) -> Self {
        assert!(
            memo.partition().len() <= PARTITION_BYTES_MAX,
            "a memo's partition holds at most PARTITION_BYTES_MAX octets"
        );
        Self { config, memo }
    }

    fn partition(&self) -> &[u8] {
        if sim_canary!(self.config, "a-memo-crosses-partitions") {
            return &[];
        }
        self.memo.partition()
    }
}

impl ServerVerifier for Trust {
    fn verify_chain<V: Verifier + ?Sized>(
        &self,
        verifier: &V,
        end_entity: &[u8],
        intermediates: &[&[u8]],
        server: ReferenceId<'_>,
        now: DateTime,
    ) -> Result<(), Error> {
        let chains = Chains {
            roots: &self.config.roots,
            memo: &*self.memo,
            partition: self.partition(),
        };
        chains.verify_chain(verifier, end_entity, intermediates, server, now)
    }
}
