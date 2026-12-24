use std::sync::Arc;
#[expect(
    clippy::disallowed_types,
    reason = "the seeds read how a session last rested, which no message reports"
)]
use std::sync::atomic::{AtomicBool, Ordering};

use crate::config::TlsConfig;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Canary {
    pub name: &'static str,
    pub sentence: &'static str,
}

pub const CANARIES: &[Canary] = &[
    Canary {
        name: "read-drops-a-byte",
        sentence: "A read hands the caller one byte fewer than the record carried.",
    },
    Canary {
        name: "close-skips-close-notify",
        sentence: "Closing shuts the transport without sending close_notify.",
    },
    Canary {
        name: "an-empty-read-answers-as-end",
        sentence: "A read that would block before any plaintext arrives reads as the end.",
    },
    Canary {
        name: "a-released-read-keeps-its-lent-buffer",
        sentence: "A session told to release its buffers keeps a large buffer lent to a read that waits.",
    },
    Canary {
        name: "a-reclaimed-lend-reads-from-zero",
        sentence: "A lent buffer that its reader abandoned is read again from its first octet, not from where the read began.",
    },
    Canary {
        name: "a-kept-remainder-loses-an-octet",
        sentence: "The octets of a read that input left over lose their first octet when kept.",
    },
    Canary {
        name: "a-memo-crosses-partitions",
        sentence: "A chain checked in one memo partition skips the check in every other partition.",
    },
    Canary {
        name: "h2-reads-as-http1",
        sentence: "A server that chose h2 reads as one that chose HTTP/1.1.",
    },
    Canary {
        name: "http1-offers-h2",
        sentence: "A connection that offers HTTP/1.1 alone offers h2 too.",
    },
    Canary {
        name: "release-waits-for-the-next-read",
        sentence: "A stream told to release its buffers while a read waits keeps them until the next read.",
    },
    Canary {
        name: "a-failed-write-ends-reads",
        sentence: "A write that fails after the handshake fails the reads too, losing what the server already sent.",
    },
    Canary {
        name: "a-lent-read-overwrites-what-it-holds",
        sentence: "A read into a lent buffer writes from its start, over the octets the caller held there.",
    },
    Canary {
        name: "eof-reads-as-end",
        sentence: "A transport that ends without close_notify reads as a clean end.",
    },
];

pub fn arm(config: &Arc<TlsConfig>, canary: Option<&str>) -> Option<Arc<TlsConfig>> {
    let armed = match canary {
        None => None,
        Some(name) => Some(CANARIES.iter().find(|known| known.name == name)?.name),
    };
    let mut copy = TlsConfig::clone(config);
    copy.armed = armed;
    Some(Arc::new(copy))
}

#[expect(
    clippy::disallowed_types,
    reason = "the seeds read how a session last rested, which no message reports"
)]
pub(crate) type Rest = Arc<AtomicBool>;

pub(crate) fn record_rest(rest: &Rest, kept: bool) {
    rest.store(kept, Ordering::Relaxed);
}

pub(crate) fn rested_with_buffers(rest: &Rest) -> bool {
    rest.load(Ordering::Relaxed)
}
