pub const CLASSES: [&str; 35] = [
    "value-read",
    "round-trip",
    "float-moved",
    "value-refused",
    "repeated-key",
    "repeat-in-skipped",
    "too-deep",
    "deep-skipped",
    "eof",
    "trailing",
    "bad-escape",
    "lone-surrogate",
    "control-character",
    "bad-number",
    "number-out-of-range",
    "escape-read",
    "float-read",
    "negative-read",
    "typed-read",
    "typed-refused",
    "wide-integer",
    "f64-plain",
    "f64-scientific",
    "f64-tie",
    "f32-written",
    "integer-written",
    "string-escaped",
    "value-api",
    "error-api",
    "object-edited",
    "sorted-written",
    "value-typed",
    "bytes-refused",
    "shape-read",
    "shape-refused",
];

pub const CANARIES: [&str; 9] = [
    "position-off-by-one",
    "refusal-missed",
    "value-refused",
    "trailing-ignored",
    "depth-unbounded",
    "number-changed",
    "escape-unwritten",
    "float-digit-dropped",
    "tie-rounded-up",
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
        assert!(
            verdict.is_err(),
            "the comparison accepts the planted bug {name}"
        );
        self.fired[canary] += 1;
    }
}

fn at(names: &[&str], name: &str) -> usize {
    let found = names.iter().position(|known| *known == name);
    found.unwrap_or_else(|| panic!("{name} is not listed"))
}
