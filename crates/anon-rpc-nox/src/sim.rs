#![expect(
    clippy::disallowed_methods,
    reason = "the canary switch the simulator flips is the client's one shared state, built only with `sim`"
)]

extern crate std;

use core::cell::Cell;

pub struct Canary {
    pub name: &'static str,
    pub sentence: &'static str,
}

pub const CANARIES: &[Canary] = &[
    Canary {
        name: "directory-skips-profiles",
        sentence: "A seed member is trusted whatever its registry profile says.",
    },
    Canary {
        name: "directory-one-provider-trusts-changes",
        sentence: "One registry provider is enough to accept members changed since the pinned snapshot.",
    },
    Canary {
        name: "directory-accepts-stale",
        sentence: "A seed snapshot is accepted however old it is.",
    },
    Canary {
        name: "tunnel-skips-offsets",
        sentence: "Tunnel bytes are delivered in arrival order, whatever their offsets say.",
    },
    Canary {
        name: "tunnel-ignores-reopen",
        sentence: "A retryable refusal of a tunnel open ends the stream instead of trying another exit.",
    },
    Canary {
        name: "route-keeps-dead-gateway",
        sentence: "An entry gateway that stops answering stays on the route.",
    },
    Canary {
        name: "client-ignores-seed",
        sentence: "Every client draws from the same random stream, so isolation keys share reply blocks.",
    },
    Canary {
        name: "route-keeps-dead-mix",
        sentence: "A tunnel that dies silently is retried through the same mixes.",
    },
    Canary {
        name: "directory-accepts-any-work",
        sentence: "A seed may ask for any proof-of-work difficulty the packet builder can solve.",
    },
    Canary {
        name: "tunnel-copies-late",
        sentence: "An exchange that got no answer is sent again only after the exit's longest hold.",
    },
    Canary {
        name: "tunnel-asks-by-copy",
        sentence: "A tunnel asks for more reply blocks by repeating its exchange, so the exit sends parts in flight again.",
    },
    Canary {
        name: "tunnel-uploads-again",
        sentence: "A repeated exchange carries its upload again after the exit confirmed it.",
    },
    Canary {
        name: "tunnel-waits-out-a-lost-tail",
        sentence: "A lost last part waits for the exit's hold to end, because a full part before it asks for nothing.",
    },
];

pub const DRIVER_CANARIES: &[Canary] = &[
    Canary {
        name: "claims-leave-out-the-newest",
        sentence: "A claim lists the oldest reply blocks first, so past its most ids the newest wait unclaimed.",
    },
    Canary {
        name: "claims-pile-up",
        sentence: "Claims wait for reply blocks that a newer exchange replaced, until every claim slot waits.",
    },
    Canary {
        name: "every-claim-waits-long",
        sentence: "Every claim slot waits for one tunnel's replies, so another tunnel's replies wait behind them.",
    },
    Canary {
        name: "tunnel-wakes-when-quiet",
        sentence: "A tunnel that has ended, holds a full inbox or stopped listening still names a wake-up time.",
    },
    Canary {
        name: "tunnel-counts-asks-as-losses",
        sentence: "An exit that answers and asks for more reply blocks counts as a lost copy, so quiet and slow tunnels die.",
    },
    Canary {
        name: "lost-exchange-waits-for-its-copy",
        sentence: "A call whose gateway connection closed waits for the copy timer before it is sent again.",
    },
    Canary {
        name: "exit-blamed-for-a-stalled-link",
        sentence: "A call that no entry gateway has taken yet counts against the exit's time to answer.",
    },
    Canary {
        name: "full-client-keeps-old-reply-blocks",
        sentence: "A client that holds its most reply blocks fails the tunnel that asks for more instead of dropping the oldest.",
    },
    Canary {
        name: "busy-gateway-counts-as-lost",
        sentence: "A packet that a gateway refuses for its rate limit is rebuilt and sent again at once, so the client uploads it over and over.",
    },
    Canary {
        name: "redials-never-pause",
        sentence: "A client whose link is down tries its gateways again without a pause.",
    },
];

std::thread_local! {
    static ARMED: Cell<usize> = const { Cell::new(0) };
}

pub fn arm(name: Option<&str>) {
    let index = name.map_or(0, |name| {
        let position = CANARIES
            .iter()
            .chain(DRIVER_CANARIES)
            .position(|canary| canary.name == name);
        assert!(position.is_some(), "no canary is named {name}");
        position.map_or(0, |position| position + 1)
    });
    ARMED.set(index);
}

pub fn armed(name: &str) -> bool {
    let index = ARMED.get();
    index != 0
        && CANARIES
            .iter()
            .chain(DRIVER_CANARIES)
            .nth(index - 1)
            .is_some_and(|canary| canary.name == name)
}
