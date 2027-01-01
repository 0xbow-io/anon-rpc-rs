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
        name: "acks-never-late",
        sentence: "The wait for an acknowledgement ignores how late they arrive.",
    },
    Canary {
        name: "aged-directory-mixes",
        sentence: "The client sends packets through the nodes of a directory that has expired.",
    },
    Canary {
        name: "blocks-ignore-demand",
        sentence: "The exit gets the same few reply blocks during a download as when idle, so it waits for more.",
    },
    Canary {
        name: "exit-any-connect-reply",
        sentence: "A connect reply opens the exit whichever request it answers.",
    },
    Canary {
        name: "exit-left-quiet",
        sentence: "Nothing is sent to an idle exit, which then drops the client.",
    },
    Canary {
        name: "fragment-finished-set-reopened",
        sentence: "A fragment of a finished set opens the set again.",
    },
    Canary {
        name: "gateway-skip-signature",
        sentence: "A gateway is accepted whatever its handshake signature says.",
    },
    Canary {
        name: "late-mixnet-reads-as-a-queue",
        sentence: "A mixnet that is always slow makes the client send less, as if its own uplink had a queue.",
    },
    Canary {
        name: "link-full-stays-due",
        sentence: "A full send buffer leaves the mix timer due, so the client spins.",
    },
    Canary {
        name: "link-silence-ignored",
        sentence: "A gateway that stops answering keeps its session for ever.",
    },
    Canary {
        name: "link-waits-for-the-claim",
        sentence: "The client sends no packet before the gateway answers its proof and its bandwidth claim.",
    },
    Canary {
        name: "mix-copies-everything",
        sentence: "Bare acknowledgements are sent twice, in slots that could carry reply blocks.",
    },
    Canary {
        name: "mix-never-resends",
        sentence: "A fragment with no acknowledgement is dropped and never sent again.",
    },
    Canary {
        name: "mix-sends-one-copy",
        sentence: "An idle send slot carries cover while a fragment waits for its acknowledgement, so each lost packet waits out the resend timer.",
    },
    Canary {
        name: "pace-ignores-delivery",
        sentence: "A queue on the uplink slows the client by a fixed step, whatever rate the link delivers.",
    },
    Canary {
        name: "pause-reads-as-a-queue",
        sentence: "Acknowledgements that a paused link held back make the client resend and slow down once the link is back.",
    },
    Canary {
        name: "reply-stranger-gets-blocks",
        sentence: "A request for reply blocks is answered whoever it names.",
    },
    Canary {
        name: "silent-exit-waits-in-full",
        sentence: "The client waits EXIT_WAIT for an exit that stays silent while the mixnet acknowledges its cover.",
    },
    Canary {
        name: "slow-mixnet-blames-the-exit",
        sentence: "The client gives up an honest exit when the mixnet itself is slow.",
    },
    Canary {
        name: "rotation-keeps-old-blocks",
        sentence: "A key rotation sends the exit no fresh reply blocks.",
    },
];

std::thread_local! {
    static ARMED: Cell<Option<&'static str>> = const { Cell::new(None) };
}

pub fn arm(name: Option<&'static str>) {
    ARMED.with(|armed| armed.set(name));
}

pub fn armed(name: &str) -> bool {
    ARMED.with(Cell::get) == Some(name)
}
