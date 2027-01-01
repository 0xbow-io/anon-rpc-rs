#![expect(
    clippy::disallowed_methods,
    reason = "the canary switch the replay flips is the directory's one shared state, built only with `sim`"
)]

extern crate std;

use core::cell::Cell;

pub struct Canary {
    pub name: &'static str,
    pub sentence: &'static str,
}

pub const CANARIES: &[Canary] = &[
    Canary {
        name: "dir-skip-record-accumulator",
        sentence: "Records are used without recomputing the signed LtHash accumulator.",
    },
    Canary {
        name: "dir-skip-identities-hash",
        sentence: "Node identities are used without checking the signed identities hash.",
    },
    Canary {
        name: "dir-skip-snapshot-signature",
        sentence: "A snapshot counts towards quorum without a valid signature.",
    },
    Canary {
        name: "dir-quorum-of-one",
        sentence: "One signer is enough for a quorum.",
    },
    Canary {
        name: "dir-skip-proof-root",
        sentence: "An ICS23 path is accepted whatever root it reaches.",
    },
    Canary {
        name: "dir-accept-older",
        sentence: "A snapshot older than the directory held replaces it.",
    },
    Canary {
        name: "dir-skip-score-accumulator",
        sentence: "Performance scores are used without recomputing their signed accumulator.",
    },
    Canary {
        name: "dir-keep-keyless-node",
        sentence: "A node without a key for the current rotation stays in the directory.",
    },
    Canary {
        name: "dir-counts-absent-pages",
        sentence: "An empty page past the directory's end counts towards its pages, so the set never completes.",
    },
    Canary {
        name: "dir-skew-reads-expired",
        sentence: "A clock behind the signed epoch reads as an expired directory, not clock skew.",
    },
];

std::thread_local! {
    static ARMED: Cell<usize> = const { Cell::new(0) };
}

pub fn arm(name: Option<&str>) {
    let index = name.map_or(0, |name| {
        let position = CANARIES.iter().position(|canary| canary.name == name);
        assert!(position.is_some(), "no canary is named {name}");
        position.map_or(0, |position| position + 1)
    });
    ARMED.set(index);
}

pub fn armed(name: &str) -> bool {
    let index = ARMED.get();
    index != 0
        && CANARIES
            .get(index - 1)
            .is_some_and(|canary| canary.name == name)
}
