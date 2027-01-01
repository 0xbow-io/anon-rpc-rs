use aead_ciphers_fuzz::siv::{CANARIES, CHECKS, Counts, INPUT_MAX, check};

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 2_000;
const MAX_INPUTS: u64 = 1_000_000;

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

fn run(seed: u64, inputs: u64) -> Counts {
    let mut rng = Rng(seed);
    let mut counts = Counts::default();
    let mut data = Vec::new();
    for _ in 0..inputs {
        let len = usize::try_from(rng.next_u64() % (INPUT_MAX as u64 + 1)).expect("fits usize");
        data.clear();
        data.extend((0..len).map(|_| rng.next_u64().to_le_bytes()[0]));
        check(&data, &mut counts);
    }
    counts
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut seed, mut inputs, mut digest) = (DEFAULT_SEED, DEFAULT_INPUTS, None);
    let mut rest = args.as_slice();
    while let [flag, value, tail @ ..] = rest {
        let number = |radix| u64::from_str_radix(value, radix).ok();
        match (flag.as_str(), number(10), number(16)) {
            ("--seed", Some(n), _) => seed = n,
            ("--inputs", Some(n), _) if (1..=MAX_INPUTS).contains(&n) => inputs = n,
            ("--digest", _, Some(n)) => digest = Some(n),
            _ => {
                eprintln!("usage: siv_replay [--seed <n>] [--inputs <n>] [--digest <hex>]");
                return std::process::ExitCode::FAILURE;
            }
        }
        rest = tail;
    }
    let first = run(seed, inputs);
    assert_eq!(first, run(seed, inputs), "two runs of seed {seed} agree");
    for (name, evaluated) in CHECKS.iter().zip(first.evaluated) {
        assert_eq!(evaluated, inputs, "{name} ran on every input");
        println!("evaluated {name:<22} {evaluated}");
    }
    for (k, name) in CANARIES.iter().enumerate() {
        assert!(first.armed[k] > 0, "canary {name} was never armed");
        println!("canary    {name:<22} armed {} fired {}", first.armed[k], first.fired[k]);
    }
    println!(
        "replay ok: seed {seed}, {} inputs, digest {:016x}, run twice",
        first.inputs, first.digest
    );
    if let Some(expected) = digest {
        assert_eq!(first.digest, expected, "the committed digest");
    }
    std::process::ExitCode::SUCCESS
}
