//! Runs the committed inputs of both targets, then generated inputs from a seed, and prints how
//! often each outcome came up: `cargo run --release --example replay -- [seed] [inputs]`.

use http1_fuzz::{CLASSES, Counts, check_chunked, check_head};

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 200_000;
const INPUT_BYTES_MAX: u64 = 256;

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

/// Generated inputs draw their bytes from text that heads and chunked bodies hold, so that they
/// reach past the first line.
const ALPHABET: &[u8] = b"HTTP/1.01 200 OK\r\n\r\n:;\t abcfABCF0123456789x\x00\x7f\xff,chunked";

fn committed(target: &str, check: fn(&[u8], &mut Counts), counts: &mut Counts) {
    let corpus = format!("{}/corpus/{target}", env!("CARGO_MANIFEST_DIR"));
    let mut paths: Vec<_> = std::fs::read_dir(&corpus)
        .and_then(Iterator::collect::<Result<Vec<_>, _>>)
        .expect("the committed inputs")
        .iter()
        .map(std::fs::DirEntry::path)
        .collect();
    paths.sort();
    assert!(!paths.is_empty(), "{corpus} is empty");
    for path in &paths {
        check(&std::fs::read(path).expect("a committed input"), counts);
    }
    println!("{target}: {} committed inputs", paths.len());
}

fn main() {
    let args: Vec<u64> = std::env::args()
        .skip(1)
        .map(|arg| arg.parse().expect("a number"))
        .collect();
    let seed = args.first().copied().unwrap_or(DEFAULT_SEED);
    let inputs = args.get(1).copied().unwrap_or(DEFAULT_INPUTS);
    let counts = run(seed, inputs);
    let again = run(seed, inputs);
    assert_eq!(
        digest(&counts),
        digest(&again),
        "seed {seed} replays the same"
    );
    for (name, count) in CLASSES.iter().zip(counts.reached) {
        println!("{name:<28} {count}");
    }
    println!(
        "replay ok: seed {seed}, {} checks, digest {:016x} twice",
        counts.inputs,
        digest(&counts)
    );
}

fn run(seed: u64, inputs: u64) -> Counts {
    let mut counts = Counts::default();
    committed("head", check_head, &mut counts);
    committed("chunked", check_chunked, &mut counts);
    let mut rng = Rng(seed);
    let mut data = Vec::new();
    for _ in 0..inputs {
        let len = rng.next_u64() % (INPUT_BYTES_MAX + 1);
        data.clear();
        data.push(rng.next_u64().to_le_bytes()[0]);
        data.extend((0..len).map(|_| {
            let pick = rng.next_u64();
            if pick.is_multiple_of(4) {
                pick.to_le_bytes()[1]
            } else {
                ALPHABET[usize::try_from(pick >> 8).expect("an index") % ALPHABET.len()]
            }
        }));
        check_head(&data, &mut counts);
        check_chunked(&data, &mut counts);
    }
    counts
}

/// FNV-1a over the counts, so two runs of a seed can be compared at a glance.
fn digest(counts: &Counts) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for count in std::iter::once(counts.inputs).chain(counts.reached) {
        for byte in count.to_le_bytes() {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0100_0000_01b3);
        }
    }
    hash
}
