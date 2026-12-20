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
        name: "skip-consensus-signatures",
        sentence: "A consensus is accepted whatever its signatures say.",
    },
    Canary {
        name: "skip-microdesc-digest",
        sentence: "A microdescriptor counts whatever its digest is.",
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
