use std::fmt;
use std::sync::Arc;

use sha2_hmac::{SHA256_LEN, Sha256};
use tls_client::messages::MAX_CERTIFICATES;
use tls_client::roots::Roots;
use tls_client::verify::ServerVerifier;
use x509_verify::cert::Certificate;
use x509_verify::path::ReferenceId;
use x509_verify::signature::Verifier;
use x509_verify::{DateTime, Error};

use crate::bounds::PARTITION_BYTES_MAX;
use crate::config::TlsConfig;

const DOMAIN: &[u8] = b"tls-stream known chain\0";

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ChainDigest([u8; SHA256_LEN]);

impl fmt::Debug for ChainDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("ChainDigest(..)")
    }
}

#[derive(Clone)]
pub struct KnownChain {
    roots: Arc<Roots>,
    digest: ChainDigest,
    not_before_s: u64,
    not_after_s: u64,
}

impl fmt::Debug for KnownChain {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("KnownChain(..)")
    }
}

pub trait ChainMemo: Send {
    fn partition(&self) -> &[u8];
    fn recall(&self, digest: &ChainDigest) -> Option<KnownChain>;
    fn record(&self, chain: KnownChain);
}

pub struct NoMemo;

impl ChainMemo for NoMemo {
    fn partition(&self) -> &[u8] {
        &[]
    }

    fn recall(&self, _digest: &ChainDigest) -> Option<KnownChain> {
        None
    }

    fn record(&self, chain: KnownChain) {
        drop(chain);
    }
}

impl KnownChain {
    pub fn digest(&self) -> &ChainDigest {
        &self.digest
    }

    fn holds(&self, roots: &Arc<Roots>, digest: &ChainDigest, now: DateTime) -> bool {
        let now_s = now.seconds();
        Arc::ptr_eq(&self.roots, roots)
            && self.digest == *digest
            && self.not_before_s <= now_s
            && now_s <= self.not_after_s
    }
}

pub(crate) struct Trust {
    config: Arc<TlsConfig>,
    memo: Box<dyn ChainMemo>,
}

impl Trust {
    pub(crate) fn new(config: Arc<TlsConfig>, memo: Box<dyn ChainMemo>) -> Self {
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

#[expect(
    clippy::cast_possible_truncation,
    reason = "a certificate message carries under 2^24 octets, so each length fits in 32 bits"
)]
fn digest_of(
    partition: &[u8],
    end_entity: &[u8],
    intermediates: &[&[u8]],
    server: ReferenceId<'_>,
) -> ChainDigest {
    let (kind, name) = match server {
        ReferenceId::Dns(name) => (0_u8, name),
        ReferenceId::Ip(address) => (1_u8, address),
    };
    let mut hash = Sha256::new();
    hash.update_unwiped(DOMAIN);
    hash.update_unwiped(&(partition.len() as u32).to_be_bytes());
    hash.update_unwiped(partition);
    hash.update_unwiped(&[kind]);
    hash.update_unwiped(&(name.len() as u32).to_be_bytes());
    hash.update_unwiped(name);
    hash.update_unwiped(&(intermediates.len() as u32).to_be_bytes());
    for cert in core::iter::once(&end_entity).chain(intermediates) {
        hash.update_unwiped(&(cert.len() as u32).to_be_bytes());
        hash.update_unwiped(cert);
    }
    ChainDigest(hash.finalize_unwiped())
}

fn window(end_entity: &[u8], intermediates: &[&[u8]]) -> Option<(u64, u64)> {
    let mut not_before_s = 0;
    let mut not_after_s = u64::MAX;
    for cert in core::iter::once(&end_entity).chain(intermediates) {
        let validity = Certificate::decode(cert).ok()?.tbs.validity;
        not_before_s = not_before_s.max(validity.not_before.seconds());
        not_after_s = not_after_s.min(validity.not_after.seconds());
    }
    (not_before_s <= not_after_s).then_some((not_before_s, not_after_s))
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
        assert!(
            intermediates.len() < MAX_CERTIFICATES,
            "the certificate message holds at most MAX_CERTIFICATES certificates"
        );
        let roots = &self.config.roots;
        let digest = digest_of(self.partition(), end_entity, intermediates, server);
        if self
            .memo
            .recall(&digest)
            .is_some_and(|known| known.holds(roots, &digest, now))
        {
            return Ok(());
        }
        roots.verify_chain(verifier, end_entity, intermediates, server, now)?;
        let learned =
            window(end_entity, intermediates).map(|(not_before_s, not_after_s)| KnownChain {
                roots: Arc::clone(roots),
                digest,
                not_before_s,
                not_after_s,
            });
        assert!(
            learned
                .as_ref()
                .is_none_or(|known| known.holds(roots, &digest, now)),
            "a chain that passed now holds now"
        );
        if let Some(learned) = learned {
            self.memo.record(learned);
        }
        Ok(())
    }
}
