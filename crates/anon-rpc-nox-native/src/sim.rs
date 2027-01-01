#![expect(
    clippy::disallowed_methods,
    reason = "the canary switch the simulator flips is the driver's one shared state, built only with `sim`"
)]

use std::cell::Cell;
use std::net::SocketAddr;
use std::sync::Arc;

use poll_loop::{ByteStream, Net};

use crate::https::{HttpsError, Method, Request, send_over};

pub use anon_rpc_nox::sim::Canary;

pub const CANARIES: &[Canary] = &[
    Canary {
        name: "each-packet-dials-the-gateway",
        sentence: "Packets that leave together open one gateway connection each.",
    },
    Canary {
        name: "closed-gateway-connection-fails-the-packets",
        sentence: "A gateway that closes a kept connection fails the packets it did not answer.",
    },
    Canary {
        name: "restart-waits-for-the-directory",
        sentence: "A new client fetches the directory before it opens a tunnel, though a verified one is stored.",
    },
    Canary {
        name: "first-start-waits-for-the-seed",
        sentence: "A first start waits for the seed list though the registry has confirmed every key in the release's list.",
    },
    Canary {
        name: "stored-directory-never-refreshes",
        sentence: "A client that starts from a stored directory keeps it past its refresh age.",
    },
    Canary {
        name: "closed-client-lingers",
        sentence: "A closed client leaves its tunnels open at the exit.",
    },
    Canary {
        name: "avoided-exits-lost",
        sentence: "Once every exit is on the stored avoid list, the client gives up instead of trying one again.",
    },
    Canary {
        name: "busy-client-evicted",
        sentence: "At the client limit a client that serves a stream is closed for the next key.",
    },
    Canary {
        name: "full-client-refuses-opens",
        sentence: "An open past a client's tunnel limit fails at once instead of waiting for a tunnel to close.",
    },
    Canary {
        name: "released-stream-reads-as-ended",
        sentence: "A resting stream closed to make room reads as ended, so its next call cannot tell it is safe to resend.",
    },
    Canary {
        name: "resting-stream-stays-busy",
        sentence: "A stream kept for a later call holds its client's place against a call that waits.",
    },
    Canary {
        name: "resting-stream-lives-on",
        sentence: "A stream kept for a later call keeps its tunnel open at the exit for good.",
    },
    Canary {
        name: "unreachable-reads-as-limit",
        sentence: "A stream whose entries cannot be reached ends with ClientLimit instead of the real kind.",
    },
    Canary {
        name: "recover-strands-waiters",
        sentence: "A recover during a boot drops the fetch and starts no other, so its waiters hang.",
    },
    Canary {
        name: "waiting-open-outlives-deadline",
        sentence: "An open that waits for the directory is never held to its deadline.",
    },
    Canary {
        name: "full-boot-waiters-read-closed",
        sentence: "A bootstrap past the waiter limit drops its reply, which reads as a closed client.",
    },
    Canary {
        name: "directory-used-past-usable",
        sentence: "An open builds a client from a directory past its usable age.",
    },
    Canary {
        name: "refresh-retries-at-once",
        sentence: "After a failed refresh every open fetches the directory again.",
    },
    Canary {
        name: "refresh-keeps-stale-client",
        sentence: "An idle client built from an old directory serves opens after a refresh.",
    },
];

std::thread_local! {
    static ARMED: Cell<usize> = const { Cell::new(0) };
    static POLLS: Cell<u64> = const { Cell::new(0) };
}

pub fn polls() -> u64 {
    POLLS.get()
}

pub(crate) fn polled() {
    POLLS.set(POLLS.get().saturating_add(1));
}

pub fn arm(name: Option<&str>) {
    let core = name.filter(|name| {
        anon_rpc_nox::sim::DRIVER_CANARIES
            .iter()
            .any(|canary| canary.name == *name)
    });
    let name = name.filter(|_| core.is_none());
    let index = name.map_or(0, |name| {
        let position = CANARIES.iter().position(|canary| canary.name == name);
        assert!(position.is_some(), "no canary is named {name}");
        position.map_or(0, |position| position + 1)
    });
    ARMED.set(index);
    POLLS.set(0);
    anon_rpc_nox::sim::arm(core);
}

pub fn armed(name: &str) -> bool {
    let index = ARMED.get();
    index != 0
        && CANARIES
            .get(index - 1)
            .is_some_and(|canary| canary.name == name)
}

pub struct PlainGateway {
    net: Arc<dyn Net>,
    address: SocketAddr,
    kept: Option<Box<dyn ByteStream>>,
}

impl PlainGateway {
    #[must_use]
    pub fn new(net: Arc<dyn Net>, address: SocketAddr) -> PlainGateway {
        PlainGateway {
            net,
            address,
            kept: None,
        }
    }

    pub async fn post(&mut self, bodies: &[Vec<u8>], timeout_ms: u64) -> Vec<Vec<u8>> {
        let requests: Vec<Request<'_>> = bodies
            .iter()
            .map(|body| Request {
                method: Method::Post,
                path: "/packets",
                content_type: None,
                body,
                timeout_ms,
            })
            .collect();
        let (net, address) = (&self.net, self.address);
        let dial = || async move { net.connect(address).await.map_err(HttpsError::Net) };
        let (responses, _) =
            send_over(&mut self.kept, dial, net, "gateway.sim.test", &requests).await;
        responses
            .into_iter()
            .map(|response| response.body)
            .collect()
    }
}
