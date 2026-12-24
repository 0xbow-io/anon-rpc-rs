use alloc::rc::Rc;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::cell::RefCell;

use tls_client::roots::Roots;
use tls_client::verify::ServerVerifier;
use tls_client_floor::known::{ChainDigest, ChainMemo, Chains, KnownChain};
use x509_verify::path::ReferenceId;
use x509_verify::signature::Verifier;
use x509_verify::{DateTime, Error};

pub const KNOWN_CHAINS_MAX: usize = 16;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Place {
    isolation: u64,
    host: String,
    port: u16,
}

struct Known {
    place: Place,
    chain: KnownChain,
}

#[derive(Default)]
pub(crate) struct KnownChains {
    kept: RefCell<Vec<Known>>,
    #[cfg(feature = "sim")]
    checked: RefCell<Vec<(u64, String, u16)>>,
}

impl KnownChains {
    pub(crate) fn memo(chains: &Rc<Self>, isolation: u64, host: &str, port: u16) -> OriginMemo {
        OriginMemo {
            chains: Rc::clone(chains),
            partition: isolation.to_be_bytes(),
            place: Place {
                isolation,
                host: String::from(host),
                port,
            },
        }
    }

    #[cfg(feature = "sim")]
    pub(crate) fn unshared(isolation: u64, host: &str, port: u16) -> OriginMemo {
        Self::memo(&Rc::new(Self::default()), isolation, host, port)
    }

    #[cfg(feature = "sim")]
    pub(crate) fn take_checked(&self) -> Vec<(u64, String, u16)> {
        core::mem::take(&mut *self.checked.borrow_mut())
    }
}

pub(crate) struct OriginMemo {
    chains: Rc<KnownChains>,
    partition: [u8; 8],
    place: Place,
}

impl OriginMemo {
    fn matches(&self, place: &Place) -> bool {
        if sim_canary!("wasm-memo-crosses-isolation") {
            return place.host == self.place.host && place.port == self.place.port;
        }
        *place == self.place
    }
}

impl ChainMemo for OriginMemo {
    fn partition(&self) -> &[u8] {
        if sim_canary!("wasm-memo-crosses-isolation") {
            return &[];
        }
        &self.partition
    }

    fn recall(&self, digest: &ChainDigest) -> Option<KnownChain> {
        if sim_canary!("wasm-memo-forgets") {
            return None;
        }
        let kept = self.chains.kept.borrow();
        kept.iter()
            .find(|known| self.matches(&known.place) && known.chain.digest() == digest)
            .map(|known| known.chain.clone())
    }

    fn record(&self, chain: KnownChain) {
        let mut kept = self.chains.kept.borrow_mut();
        kept.retain(|known| known.place != self.place);
        if kept.len() >= KNOWN_CHAINS_MAX {
            kept.remove(0);
        }
        kept.push(Known {
            place: self.place.clone(),
            chain,
        });
        assert!(
            kept.len() <= KNOWN_CHAINS_MAX,
            "the worker keeps at most KNOWN_CHAINS_MAX chains"
        );
        #[cfg(feature = "sim")]
        self.chains.checked.borrow_mut().push((
            self.place.isolation,
            self.place.host.clone(),
            self.place.port,
        ));
    }
}

pub(crate) struct Trust {
    roots: Arc<Roots>,
    memo: OriginMemo,
}

impl Trust {
    pub(crate) fn new(roots: Arc<Roots>, memo: OriginMemo) -> Self {
        Self { roots, memo }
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
            roots: &self.roots,
            memo: &self.memo,
            partition: self.memo.partition(),
        };
        chains.verify_chain(verifier, end_entity, intermediates, server, now)
    }
}
