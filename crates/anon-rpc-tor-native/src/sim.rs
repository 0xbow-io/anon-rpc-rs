pub struct Canary {
    pub name: &'static str,
    pub sentence: &'static str,
}

pub const CANARIES: &[Canary] = &[
    Canary {
        name: "staging-name-reused",
        sentence: "Every store writes the same staging name, so one staging file left by a failed store blocks the stores after it.",
    },
    Canary {
        name: "staging-kept-on-failure",
        sentence: "A store whose rename fails leaves its staging file behind.",
    },
    Canary {
        name: "lock-error-ignored",
        sentence: "An error taking the state lock reads as holding it, so the client runs on state it never locked.",
    },
    Canary {
        name: "recover-moves-nothing",
        sentence: "Recovering from corrupt state moves no file aside, so the bootstrap after it reads the same state.",
    },
    Canary {
        name: "store-failure-unreported",
        sentence: "A refused write reaches the event sink as a store that succeeded.",
    },
    Canary {
        name: "boot-waiting-unanswered",
        sentence: "The driver answers a read of the bootstrap's wait reason with nothing while it waits.",
    },
    Canary {
        name: "write-ignores-room",
        sentence: "A stream takes writes past the room in its outbox, so a fast writer ends its own stream.",
    },
    Canary {
        name: "stream-keeps-the-writer",
        sentence: "A stream that has credit still holds the waker of the last call that wrote to it.",
    },
    Canary {
        name: "close-skips-flush",
        sentence: "Closing the client drops the state changes still waiting for their write.",
    },
    Canary {
        name: "flush-drops-rewrites",
        sentence: "A closing driver drops a state change made while an earlier write of the same file was in flight.",
    },
    Canary {
        name: "flush-spins",
        sentence: "A closing driver wakes itself and saves state on every poll until its stores finish.",
    },
    Canary {
        name: "flush-ignores-deadline",
        sentence: "A closing driver waits for its stores with no time limit.",
    },
    Canary {
        name: "flush-serves-commands",
        sentence: "A closing driver still accepts opens and other commands.",
    },
    Canary {
        name: "flush-keeps-client-running",
        sentence: "A closing driver keeps its connections and runs the client until its stores finish.",
    },
    Canary {
        name: "state-lock-never-retried",
        sentence: "A driver that found the state lock held never writes state, even after the lock is free.",
    },
    Canary {
        name: "append-at-start",
        sentence: "An append writes the new microdescriptors at the start of the file instead of after the length the client names.",
    },
    Canary {
        name: "store-in-place",
        sentence: "A store overwrites the file in place, so a crash mid-write leaves it torn.",
    },
    Canary {
        name: "wake-dropped",
        sentence: "A WakeAt that comes while a timer is armed is dropped.",
    },
    Canary {
        name: "spans-reach-every-owner",
        sentence: "A handle's events carry the spans of streams that another isolated handle opened.",
    },
    Canary {
        name: "spans-reach-another-owner",
        sentence: "The driver sends each owner's spans to one other owner instead.",
    },
    Canary {
        name: "failed-isolation-sees-every-span",
        sentence: "A handle whose isolation draw failed gets the spans of every owner.",
    },
    Canary {
        name: "isolation-merged",
        sentence: "An isolated handle keeps its parent's isolation key.",
    },
    Canary {
        name: "driver-never-paces",
        sentence: "The driver never paces a stream, so the exit sends a slow reader's bytes as fast as the circuit allows.",
    },
    Canary {
        name: "backlog-ends-newest",
        sentence: "Past the driver's bound on held bytes, the stream that just received data ends, not the one that has held bytes longest.",
    },
    Canary {
        name: "stream-full-drops-data",
        sentence: "Data for a stream whose queue is full is dropped instead of kept.",
    },
    Canary {
        name: "storage-permission-untyped",
        sentence: "A refused read reaches the client as an access failure, not a permission failure.",
    },
    Canary {
        name: "ignore-connect-deadline",
        sentence: "A connect or link handshake runs past CONNECT_MS_MAX instead of failing at it.",
    },
    Canary {
        name: "ignore-handshake-deadline",
        sentence: "The deadline covers the TCP connect but not the link TLS and handshake after it.",
    },
    Canary {
        name: "upgrade-every-start",
        sentence: "The driver reads the state an older release left on every start, not only until its own state exists.",
    },
    Canary {
        name: "upgrade-skips-guards",
        sentence: "The first start after an upgrade drops the guards the older release chose.",
    },
    Canary {
        name: "upgrade-skips-cache",
        sentence: "The first start after an upgrade ignores the directory cache the older release kept.",
    },
    Canary {
        name: "upgrade-bad-file-fails",
        sentence: "An unreadable directory cache from an older release fails the start instead of starting cold.",
    },
    Canary {
        name: "upgrade-removes-state",
        sentence: "The upgrade deletes the guards the older release saved, so a rollback picks new guards.",
    },
];
