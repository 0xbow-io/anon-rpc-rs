use os_entropy_fuzz::{CANARIES, CLASSES, Counts, Input, MAX_INPUT_BYTES, check};

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 20_000;
const MAX_INPUTS: u64 = 10_000_000;
const LEAST_LIKELY: f64 = 8.5e-4;
const BY_CHANCE: f64 = 1e-6;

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
        let len = usize::try_from(rng.next_u64() % (MAX_INPUT_BYTES as u64 + 1)).expect("a length");
        data.clear();
        data.extend((0..len).map(|_| rng.next_u64().to_le_bytes()[0]));
        check(&Input::read(&data), &mut counts);
    }
    counts
}

struct Options {
    seed: u64,
    inputs: u64,
    digest: Option<u64>,
}

fn parse(args: &[String]) -> Result<Options, String> {
    let mut options = Options {
        seed: DEFAULT_SEED,
        inputs: DEFAULT_INPUTS,
        digest: None,
    };
    let mut rest = args;
    while let [flag, value, tail @ ..] = rest {
        let number = |radix| {
            u64::from_str_radix(value, radix).map_err(|_| format!("{flag} {value} is not a number"))
        };
        match flag.as_str() {
            "--seed" => options.seed = number(10)?,
            "--inputs" => options.inputs = number(10)?,
            "--digest" => options.digest = Some(number(16)?),
            _ => return Err(format!("unknown flag {flag}")),
        }
        rest = tail;
    }
    if !rest.is_empty() {
        return Err("usage: replay [--seed <n>] [--inputs <n>] [--digest <hex>]".to_owned());
    }
    if options.inputs == 0 || options.inputs > MAX_INPUTS {
        return Err(format!(
            "--inputs {} is outside 1 through {MAX_INPUTS}",
            options.inputs
        ));
    }
    Ok(options)
}

fn fewest_reaches(inputs: u64) -> u64 {
    let inputs = u32::try_from(inputs).expect("`MAX_INPUTS` is below 2^32");
    let n = f64::from(inputs);
    let step = (LEAST_LIKELY / (1.0 - LEAST_LIKELY)).ln();
    let mut log_mass = n * (-LEAST_LIKELY).ln_1p();
    let mut below = 0.0;
    // Bound: the probability below `k` passes `BY_CHANCE` before `k` reaches the mean, under
    // `inputs`.
    for k in 0..inputs {
        below += log_mass.exp();
        if below > BY_CHANCE {
            return u64::from(k);
        }
        log_mass += ((n - f64::from(k)) / (f64::from(k) + 1.0)).ln() + step;
    }
    u64::from(inputs)
}

fn report(seed: u64, inputs: u64, counts: &Counts) {
    let fewest = fewest_reaches(inputs).max(1);
    println!("reach   at least {fewest} each");
    let reached = |count: u64| count >= fewest;
    for (name, &count) in CLASSES.iter().zip(&counts.reached) {
        assert!(
            reached(count),
            "{name} reached by {count} of {inputs} inputs"
        );
        println!("reached {name:<25} {count}");
    }
    for (k, name) in CANARIES.iter().enumerate() {
        let (armed, fired) = (counts.armed[k], counts.fired[k]);
        assert!(reached(armed), "canary {name} armed {armed} times");
        assert_eq!(armed, fired, "canary {name} fired on every arming");
        println!("canary  {name:<25} armed {armed} fired {fired}");
    }
    println!(
        "replay ok: seed {seed}, {} inputs, digest {:016x}, run twice",
        counts.inputs, counts.digest
    );
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Options {
        seed,
        inputs,
        digest,
    } = match parse(&args) {
        Ok(options) => options,
        Err(error) => {
            eprintln!("replay: {error}");
            return std::process::ExitCode::FAILURE;
        }
    };
    let first = run(seed, inputs);
    let second = run(seed, inputs);
    assert_eq!(first, second, "two runs of seed {seed} agree");
    report(seed, inputs, &first);
    if let Some(digest) = digest {
        if first.digest != digest {
            eprintln!(
                "replay: the digest is {:016x}, not {digest:016x}",
                first.digest
            );
            return std::process::ExitCode::FAILURE;
        }
        println!("digest matches the committed {digest:016x}");
    }
    std::process::ExitCode::SUCCESS
}
