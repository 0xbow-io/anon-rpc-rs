use flate2::{FlushDecompress, Status as TheirStatus};
use inflate_decoder::{Error, Inflate, Status, WINDOW_BYTES, Wrapper, canary, decompress};

use crate::draws::Draws;
use crate::oracle::{Verdict, decompressor, fault_name, one_shot};
use crate::streams::{self, KINDS};

pub const CHECKS: [&str; 2] = ["call-by-call", "one-shot"];
pub const CANARIES: [&str; 4] = [
    "output-byte-changed",
    "rest-off-by-one",
    "fault-renamed",
    "cap-ignored",
];
pub const PLANTS: [(&str, u8); 1] = [("pairs-kept-across-tables", canary::PAIRS_KEPT)];
pub const OUTCOMES: usize = Error::ALL.len() + 1;
const CALLS_MAX: usize = 20_000;
const PIECE_MAX_BYTES: usize = 64;
const ROOM_MAX_BYTES: usize = 2000;
const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
pub const SEED_BYTES: usize = 8;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub inputs: u64,
    pub evaluated: [u64; CHECKS.len()],
    pub kinds: [u64; KINDS.len()],
    pub outcomes: [u64; OUTCOMES],
    pub armed: [u64; CANARIES.len()],
    pub fired: [u64; CANARIES.len()],
    pub planted: [u64; PLANTS.len()],
    pub caught: [u64; PLANTS.len()],
    pub digest: u64,
}

impl Default for Counts {
    fn default() -> Self {
        Self {
            inputs: 0,
            evaluated: [0; CHECKS.len()],
            kinds: [0; KINDS.len()],
            outcomes: [0; OUTCOMES],
            armed: [0; CANARIES.len()],
            fired: [0; CANARIES.len()],
            planted: [0; PLANTS.len()],
            caught: [0; PLANTS.len()],
            digest: FNV_OFFSET,
        }
    }
}

impl Counts {
    fn absorb(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.digest = (self.digest ^ u64::from(byte)).wrapping_mul(FNV_PRIME);
        }
    }

    fn canary(&mut self, canary: usize, planted: &[u8], right: &[u8]) {
        self.armed[canary] += 1;
        assert!(
            !same(planted, right),
            "canary {} was armed and the comparator accepted its planted output",
            CANARIES[canary]
        );
        self.fired[canary] += 1;
    }
}

fn same(ours: &[u8], theirs: &[u8]) -> bool {
    ours == theirs
}

fn comparator_self_test(sample: &[u8]) {
    let mut sample = sample.to_vec();
    sample.push(0);
    assert!(
        same(&sample, &sample.clone()),
        "the comparator accepts equal bytes"
    );
    let mut other = sample.clone();
    other[0] ^= 1;
    assert!(
        !same(&sample, &other),
        "the comparator refuses bytes one bit apart"
    );
    assert!(
        !same(&sample, &sample[1..]),
        "the comparator refuses a shorter output"
    );
}

pub fn outcome_names() -> Vec<String> {
    let mut names: Vec<String> = Error::ALL
        .iter()
        .map(|fault| format!("{fault:?}"))
        .collect();
    names.push("Decoded".to_owned());
    names
}

pub fn check(data: &[u8], counts: &mut Counts) {
    let mut seed = [0u8; SEED_BYTES];
    let head = data.len().min(SEED_BYTES);
    seed[..head].copy_from_slice(&data[..head]);
    let raw = data.get(SEED_BYTES + 1..).unwrap_or_default();
    let wrapper = if data.get(SEED_BYTES).is_some_and(|byte| byte & 1 != 0) {
        Wrapper::Gzip
    } else {
        Wrapper::Zlib
    };
    comparator_self_test(data);
    counts.inputs += 1;
    let mut draws = Draws::new(u64::from_le_bytes(seed));
    let (kind, stream) = streams::stream(&mut draws, wrapper, raw);
    counts.kinds[kind] += 1;
    counts.evaluated[0] += 1;
    feed(&mut draws, wrapper, &stream, counts);
    counts.evaluated[1] += 1;
    one_shot_check(&mut draws, wrapper, &stream, counts);
    plants(wrapper, &stream, counts);
}

fn plants(wrapper: Wrapper, stream: &[u8], counts: &mut Counts) {
    let right = Verdict::of(decompress(wrapper, stream, usize::MAX));
    if !matches!(right, Verdict::Decoded { .. }) {
        return;
    }
    for (at, (_, bug)) in PLANTS.iter().enumerate() {
        canary::plant(*bug);
        let planted = Verdict::of(decompress(wrapper, stream, usize::MAX));
        canary::plant(canary::NONE);
        counts.planted[at] += 1;
        counts.caught[at] += u64::from(planted != right);
    }
}

#[derive(Debug, PartialEq)]
struct Call {
    taken: usize,
    given: Vec<u8>,
    outcome: Result<bool, String>,
}

fn feed(draws: &mut Draws, wrapper: Wrapper, stream: &[u8], counts: &mut Counts) {
    let mut ours = Inflate::new(wrapper);
    let mut theirs = decompressor(wrapper);
    let (mut at, mut out) = (0, Vec::new());
    for _ in 0..CALLS_MAX {
        let piece = (stream.len() - at).min(1 + draws.below(PIECE_MAX_BYTES));
        let room = 1 + draws.below(ROOM_MAX_BYTES);
        let mut input = &stream[at..at + piece];
        let before = out.len();
        let outcome = ours
            .inflate(&mut input, &mut out, room)
            .map(|status| status == Status::StreamEnd)
            .map_err(|fault| format!("{fault:?}"));
        let ours_call = Call {
            taken: piece - input.len(),
            given: out[before..].to_vec(),
            outcome,
        };
        let mut given = vec![0; room];
        let (total_in, total_out) = (theirs.total_in(), theirs.total_out());
        let status = theirs.decompress(&stream[at..at + piece], &mut given, FlushDecompress::None);
        given.truncate(usize::try_from(theirs.total_out() - total_out).expect("given"));
        let theirs_call = Call {
            taken: usize::try_from(theirs.total_in() - total_in).expect("taken"),
            given,
            outcome: match status {
                Ok(TheirStatus::StreamEnd) => Ok(true),
                Ok(_) => Ok(false),
                Err(error) => Err(fault_name(&error)),
            },
        };
        assert_eq!(
            ours_call, theirs_call,
            "call-by-call differs from zlib-rs on {wrapper:?} {stream:02x?}"
        );
        counts.absorb(&ours_call.given);
        slide(draws, &mut out);
        at += ours_call.taken;
        if ours_call.outcome != Ok(false) || (piece == 0 && ours_call.given.is_empty()) {
            counts.absorb(format!("{:?}", ours_call.outcome).as_bytes());
            return;
        }
    }
    panic!("the stream took more than {CALLS_MAX} calls");
}

fn slide(draws: &mut Draws, out: &mut Vec<u8>) {
    if draws.below(2) == 0 {
        return;
    }
    let kept = (WINDOW_BYTES + draws.below(WINDOW_BYTES)).min(out.len());
    out.drain(..out.len() - kept);
}

fn one_shot_check(draws: &mut Draws, wrapper: Wrapper, stream: &[u8], counts: &mut Counts) {
    let whole = Verdict::of(decompress(wrapper, stream, usize::MAX));
    let decoded = match &whole {
        Verdict::Decoded { out, .. } => out.len(),
        Verdict::Refused(_) => stream.len(),
    };
    let caps = [
        usize::MAX,
        draws.below(2 * decoded + 2),
        decoded,
        decoded.saturating_sub(1),
    ];
    let cap = caps[draws.below(caps.len())];
    let ours = Verdict::of(decompress(wrapper, stream, cap));
    let theirs = one_shot(wrapper, stream, (cap != usize::MAX).then_some(cap));
    assert_eq!(
        ours, theirs,
        "one-shot differs from zlib-rs with cap {cap} on {wrapper:?} {stream:02x?}"
    );
    let ours_bytes = ours.bytes();
    counts.absorb(&ours_bytes);
    let names = outcome_names();
    let name = match &ours {
        Verdict::Decoded { .. } => "Decoded",
        Verdict::Refused(name) => name.as_str(),
    };
    let at = names
        .iter()
        .position(|known| known == name)
        .expect("a known outcome");
    counts.outcomes[at] += 1;
    canaries(&whole, &ours, cap, counts);
}

fn canaries(whole: &Verdict, ours: &Verdict, cap: usize, counts: &mut Counts) {
    let right = ours.bytes();
    match ours {
        Verdict::Decoded { out, rest } if !out.is_empty() => {
            let mut changed = out.clone();
            changed[out.len() / 2] ^= 0x20;
            let planted = Verdict::Decoded {
                out: changed,
                rest: *rest,
            };
            counts.canary(0, &planted.bytes(), &right);
            let planted = Verdict::Decoded {
                out: out.clone(),
                rest: rest + 1,
            };
            counts.canary(1, &planted.bytes(), &right);
        }
        Verdict::Refused(name) => {
            let other = if name == "Truncated" {
                "DataCheck"
            } else {
                "Truncated"
            };
            counts.canary(2, &Verdict::Refused(other.to_owned()).bytes(), &right);
        }
        Verdict::Decoded { .. } => {}
    }
    if let Verdict::Decoded { out, .. } = whole
        && out.len() > cap
    {
        counts.canary(3, &whole.bytes(), &right);
    }
}
