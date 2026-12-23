#![expect(
    clippy::disallowed_types,
    reason = "the canary switch the simulator flips is the bundle's one shared state, built only with `sim`"
)]

use core::sync::atomic::{AtomicUsize, Ordering};

pub struct Canary {
    pub name: &'static str,
    pub sentence: &'static str,
}

pub const CANARIES: &[Canary] = &[
    Canary {
        name: "client-skip-signatures",
        sentence: "The client accepts a consensus whatever its signatures say.",
    },
    Canary {
        name: "client-skip-md-digest",
        sentence: "The client files a microdescriptor under a digest it does not have.",
    },
    Canary {
        name: "accept-stale-cache",
        sentence: "A stored directory past its valid-until time is used.",
    },
    Canary {
        name: "ignore-deadline",
        sentence: "A gateway that never answers is waited on forever.",
    },
    Canary {
        name: "ignore-connect-status",
        sentence: "A tunnel counts as open whatever status the gateway answers CONNECT with.",
    },
    Canary {
        name: "tunnel-without-connect",
        sentence: "A gateway whose metadata leaves out connect is tunnelled through.",
    },
    Canary {
        name: "wasm-waits-to-restart",
        sentence: "The browser client waits and restarts on a directory it could not bootstrap from, instead of handing back to the driver.",
    },
    Canary {
        name: "http-truncated-ok",
        sentence: "A response cut off before its framing says it ends counts as whole.",
    },
    Canary {
        name: "http-unbounded-interims",
        sentence: "Interim responses are read past their bound.",
    },
    Canary {
        name: "tls-stall-unbounded",
        sentence: "A TLS handshake that stalls after the exit answers CONNECTED waits without a bound.",
    },
    Canary {
        name: "stall-wake-replaces",
        sentence: "The handshake limit's wake time replaces the Tor client's own instead of joining it.",
    },
    Canary {
        name: "http-reuse-unended",
        sentence: "A connection whose response did not end by its framing carries the next request.",
    },
];

pub const PEER_CANARIES: &[Canary] = &[
    Canary {
        name: "wasm-memo-forgets",
        sentence: "Each handshake checks the server's chain, even when the same isolation key and origin checked it in the burst.",
    },
    Canary {
        name: "wasm-memo-crosses-isolation",
        sentence: "A chain checked under one isolation key skips the check under another.",
    },
    Canary {
        name: "wasm-idle-keeps-buffers",
        sentence: "An idle connection keeps its TLS record buffers.",
    },
];

const CLIENT_PREFIX: &str = "client-";

fn every() -> impl Iterator<Item = &'static Canary> {
    CANARIES.iter().chain(PEER_CANARIES)
}

static ARMED: AtomicUsize = AtomicUsize::new(0);

pub fn arm(name: Option<&str>) {
    let client = name.filter(|name| name.starts_with(CLIENT_PREFIX));
    anon_rpc_tor::sim::arm(client);
    let name = name.filter(|name| !name.starts_with(CLIENT_PREFIX));
    let index = name.map_or(0, |name| {
        let position = every().position(|canary| canary.name == name);
        assert!(position.is_some(), "no canary is named {name}");
        position.map_or(0, |position| position + 1)
    });
    ARMED.store(index, Ordering::SeqCst);
}

pub fn armed(name: &str) -> bool {
    let index = ARMED.load(Ordering::SeqCst);
    index != 0
        && every()
            .nth(index - 1)
            .is_some_and(|canary| canary.name == name)
}
