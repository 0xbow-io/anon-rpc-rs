pub const CLASSES: [&str; 22] = [
    "value",
    "exception",
    "pending-exception",
    "failed-in-throw",
    "panic-contained",
    "external-read",
    "external-refused",
    "buffer-external",
    "buffer-copied",
    "resolved",
    "rejected",
    "dropped-rejected",
    "torn-down-pending",
    "torn-down-queued",
    "settled-late",
    "promise-abandoned",
    "lie-refused",
    "lie-harmless",
    "wasm-taken",
    "wasm-refused",
    "wasm-stale-handle",
    "wasm-host-refused",
];

pub const CANARIES: [&str; 12] = [
    "value-changed",
    "exception-swallowed",
    "settled-twice",
    "never-settled",
    "finalized-twice",
    "never-finalized",
    "hook-left",
    "allocation-leaked",
    "wasm-taken-twice",
    "wasm-stale-handle-found",
    "wasm-window-ignored",
    "wasm-unwiped",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub reached: [u64; CLASSES.len()],
    pub armed: [u64; CANARIES.len()],
    pub fired: [u64; CANARIES.len()],
    pub inputs: u64,
    pub digest: u64,
}

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

impl Default for Counts {
    fn default() -> Self {
        Self {
            reached: [0; CLASSES.len()],
            armed: [0; CANARIES.len()],
            fired: [0; CANARIES.len()],
            inputs: 0,
            digest: FNV_OFFSET,
        }
    }
}

impl Counts {
    pub fn absorb(&mut self, text: &str) {
        for byte in text.bytes() {
            self.digest = (self.digest ^ u64::from(byte)).wrapping_mul(FNV_PRIME);
        }
    }

    pub fn reach(&mut self, class: &str) {
        self.reached[at(&CLASSES, class)] += 1;
    }

    pub fn canary(&mut self, name: &str, verdict: Option<Result<(), String>>) {
        let Some(verdict) = verdict else {
            return;
        };
        let canary = at(&CANARIES, name);
        self.armed[canary] += 1;
        assert!(verdict.is_err(), "the judge accepts the planted bug {name}");
        self.fired[canary] += 1;
    }
}

fn at(names: &[&str], name: &str) -> usize {
    let found = names.iter().position(|known| *known == name);
    found.unwrap_or_else(|| panic!("{name} is not listed"))
}
