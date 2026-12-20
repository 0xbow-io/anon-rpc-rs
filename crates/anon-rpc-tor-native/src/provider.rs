use std::sync::Arc;

use poll_loop::Net;
use tls_client_floor::{Entropy, Floor};

pub(crate) struct SeamEntropy(pub(crate) Arc<dyn Net>);

impl Entropy for SeamEntropy {
    fn fill(&self, out: &mut [u8]) -> bool {
        self.0.fill_entropy(out).is_ok()
    }
}

pub(crate) type Provider = Floor<SeamEntropy>;

pub(crate) fn provider(net: Arc<dyn Net>) -> Provider {
    Floor::new(SeamEntropy(net))
}
