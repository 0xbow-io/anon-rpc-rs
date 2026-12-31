#![expect(
    clippy::disallowed_methods,
    reason = "the canary switch the simulator flips is the driver's one shared state, built only with `sim`"
)]

use std::cell::Cell;

pub use anon_rpc_nox::sim::Canary;

pub const CANARIES: &[Canary] = &[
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
