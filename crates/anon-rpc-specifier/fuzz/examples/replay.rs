use anon_rpc_specifier_fuzz::{
    Counts, check_abi, check_form, check_rpc, check_text, check_tx, check_u256,
};

type Check = fn(&[u8], &mut Counts);

const TARGETS: &[(&str, Check)] = &[
    ("abi", check_abi),
    ("tx", check_tx),
    ("text", check_text),
    ("u256", check_u256),
    ("rpc", check_rpc),
    ("form", check_form),
];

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

fn main() {
    let random: u64 = std::env::args()
        .skip(1)
        .find_map(|argument| argument.strip_prefix("random=").map(str::to_owned))
        .map_or(0, |count| count.parse().expect("random=<count>"));
    let root = env!("CARGO_MANIFEST_DIR");
    for (index, (target, check)) in TARGETS.iter().enumerate() {
        let inputs = corpus(&format!("{root}/corpus/{target}"));
        let mut counts = Counts::default();
        for input in &inputs {
            check(input, &mut counts);
        }
        let mut rng = Xorshift(0x9e37_79b9_7f4a_7c15 ^ (index as u64 + 1));
        for _ in 0..random {
            let len = usize::try_from(rng.next() % 512).expect("a small length");
            check(&rng.bytes(len), &mut counts);
        }
        println!(
            "{target}: {} corpus + {random} random inputs: {counts:?}",
            inputs.len()
        );
    }
}
