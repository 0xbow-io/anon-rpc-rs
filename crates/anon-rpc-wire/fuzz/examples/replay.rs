use anon_rpc_wire_fuzz::{Counts, check, self_test};

struct Xorshift(u64);

impl Xorshift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn bytes(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| self.next().to_le_bytes()[0]).collect()
    }
}

fn corpus(dir: &str) -> Vec<Vec<u8>> {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return Vec::new();
    };
    let mut paths: Vec<_> = entries
        .map(|entry| entry.expect("an entry").path())
        .collect();
    paths.sort();
    paths
        .iter()
        .map(|path| std::fs::read(path).expect("a corpus file"))
        .collect()
}

fn argument(name: &str, default: u64) -> u64 {
    std::env::args()
        .skip(1)
        .find_map(|argument| {
            argument
                .strip_prefix(name)
                .and_then(|rest| rest.strip_prefix('='))
                .map(str::to_owned)
        })
        .map_or(default, |value| value.parse().expect("a count"))
}

fn main() {
    self_test();
    let random = argument("random", 0);
    let seed = argument("seed", 0x9e37_79b9_7f4a_7c15);
    let inputs = corpus(concat!(env!("CARGO_MANIFEST_DIR"), "/corpus/wire"));
    let mut counts = Counts::default();
    for input in &inputs {
        check(input, &mut counts);
    }
    let mut rng = Xorshift(seed | 1);
    for _ in 0..random {
        let len = usize::try_from(rng.next() % 384).expect("a small length");
        check(&rng.bytes(len), &mut counts);
    }
    println!(
        "wire: {} corpus + {random} random inputs: {counts:?}",
        inputs.len()
    );
}
