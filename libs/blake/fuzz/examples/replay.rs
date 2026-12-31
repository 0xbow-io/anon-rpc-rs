use blake_fuzz::{CANARIES, CHECKS, Counts, Input, check};

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 2_000;
const MAX_INPUTS: u64 = 1_000_000;
const MAX_INPUT_BYTES: u64 = 64 + 255 + 80 + 64 + 128 + 2048;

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
        let len = usize::try_from(rng.next_u64() % (MAX_INPUT_BYTES + 1)).expect("fits usize");
        data.clear();
        data.extend((0..len).map(|_| rng.next_u64().to_le_bytes()[0]));
        check(&Input::read(&data), &mut counts);
    }
    counts
}

fn parse(args: &[String]) -> Result<(u64, u64), String> {
    let (mut seed, mut inputs) = (DEFAULT_SEED, DEFAULT_INPUTS);
    let mut rest = args;
    while let [flag, value, tail @ ..] = rest {
        let value = value
            .parse()
            .map_err(|_| format!("{value} is not a number"))?;
        match flag.as_str() {
            "--seed" => seed = value,
            "--inputs" => inputs = value,
            _ => return Err(format!("unknown flag {flag}")),
        }
        rest = tail;
    }
    if !rest.is_empty() {
        return Err("usage: replay [--seed <n>] [--inputs <n>]".to_owned());
    }
    if inputs == 0 || inputs > MAX_INPUTS {
        return Err(format!(
            "--inputs {inputs} is outside 1 through {MAX_INPUTS}"
        ));
    }
    Ok((seed, inputs))
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (seed, inputs) = match parse(&args) {
        Ok(parsed) => parsed,
        Err(message) => {
            eprintln!("{message}");
            return std::process::ExitCode::FAILURE;
        }
    };
    let counts = run(seed, inputs);
    assert_eq!(
        run(seed, inputs),
        counts,
        "the same seed replays the same digest"
    );
    println!(
        "seed {seed} inputs {} digest {:016x}",
        counts.inputs, counts.digest
    );
    println!("longest message {} bytes", counts.message_bytes_max);
    for (name, count) in CHECKS.iter().zip(counts.evaluated) {
        println!("check {name} {count}");
        assert!(count > 0, "check {name} never ran");
    }
    for ((name, armed), fired) in CANARIES.iter().zip(counts.armed).zip(counts.fired) {
        println!("canary {name} armed {armed} fired {fired}");
        assert!(armed > 0, "canary {name} was never armed");
    }
    std::process::ExitCode::SUCCESS
}
