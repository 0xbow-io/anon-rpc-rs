pub struct Canary {
    pub name: &'static str,
    pub sentence: &'static str,
}

pub const CANARIES: &[Canary] = &[
    Canary {
        name: "close-skips-flush",
        sentence: "Closing the client drops the state changes still waiting for their write.",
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
        name: "isolation-merged",
        sentence: "An isolated handle keeps its parent's isolation key.",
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
];
