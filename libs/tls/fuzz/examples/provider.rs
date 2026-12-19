use tls_client_fuzz::{OP_NAMES, OPS, PrimitiveCounts, check_primitives};

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 3_000;
const MAX_INPUTS: u64 = 1_000_000;
const INPUT_LEN: usize = 512;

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

fn arg(args: &[String], name: &str, default: u64) -> Result<u64, String> {
    match args.iter().position(|a| a == name) {
        None => Ok(default),
        Some(i) => args
            .get(i + 1)
            .and_then(|v| v.parse().ok())
            .ok_or_else(|| format!("{name} takes a number")),
    }
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (seed, n) = match (
        arg(&args, "--seed", DEFAULT_SEED),
        arg(&args, "--inputs", DEFAULT_INPUTS),
    ) {
        (Ok(s), Ok(n)) if n > 0 && n <= MAX_INPUTS => (s, n),
        _ => {
            eprintln!("provider: --seed <n> --inputs <1..={MAX_INPUTS}>");
            return std::process::ExitCode::FAILURE;
        }
    };
    let mut rng = Rng(seed);
    let mut counts = PrimitiveCounts::default();
    for _ in 0..n {
        let data: Vec<u8> = (0..INPUT_LEN)
            .map(|_| rng.next_u64().to_le_bytes()[0])
            .collect();
        check_primitives(&data, &mut counts);
    }
    for (name, count) in OP_NAMES.iter().zip(counts.ops) {
        println!("op {name:<7} {count}");
        assert!(count > 0, "the {name} operation never ran");
    }
    assert!(counts.both_refused > 0, "no changed operand was refused");
    println!(
        "provider ok: seed {seed}, {} inputs over {OPS} operations, {} refused by both",
        counts.inputs, counts.both_refused
    );
    std::process::ExitCode::SUCCESS
}
