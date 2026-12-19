#![expect(
    clippy::disallowed_types,
    reason = "the canary switch the simulator flips is the client's one shared state, built only with `sim`"
)]

use core::sync::atomic::{AtomicUsize, Ordering};

pub struct Canary {
    pub name: &'static str,
    pub sentence: &'static str,
}

pub const CANARIES: &[Canary] = &[
    Canary {
        name: "ntor-skip-auth",
        sentence: "An ntor reply is accepted whatever its AUTH says.",
    },
    Canary {
        name: "ntor3-skip-auth",
        sentence: "An ntor v3 reply is accepted whatever its AUTH says.",
    },
    Canary {
        name: "fast-skip-check",
        sentence: "A CREATED_FAST reply is accepted whatever its KH says.",
    },
    Canary {
        name: "crypt-last-hop-wins",
        sentence: "A relay cell no hop recognizes is read as the last hop's.",
    },
    Canary {
        name: "channel-skip-tls",
        sentence: "The channel trusts the TLS certificate the CERTS cell does not certify.",
    },
    Canary {
        name: "channel-skip-expiry",
        sentence: "The channel accepts expired certificates.",
    },
    Canary {
        name: "channel-skip-identity",
        sentence: "The channel opens to a relay other than the one it targeted.",
    },
    Canary {
        name: "stream-data-before-connected",
        sentence: "A stream takes DATA before its CONNECTED.",
    },
    Canary {
        name: "stream-unknown-ignored",
        sentence: "A message for a stream the client never opened is dropped instead of closing the circuit.",
    },
];

static ARMED: AtomicUsize = AtomicUsize::new(0);

pub fn arm(name: Option<&str>) {
    let index = name.map_or(0, |name| {
        let position = CANARIES.iter().position(|canary| canary.name == name);
        assert!(position.is_some(), "no canary is named {name}");
        position.map_or(0, |position| position + 1)
    });
    ARMED.store(index, Ordering::SeqCst);
}

pub fn armed(name: &str) -> bool {
    let index = ARMED.load(Ordering::SeqCst);
    index != 0
        && CANARIES
            .get(index - 1)
            .is_some_and(|canary| canary.name == name)
}
