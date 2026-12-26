use rsa_verify_fuzz::{
    CANARIES, CHECKS, CLASSES, Counts, HEADER, Input, MAX_REST, VERDICTS, check,
};

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 2_000;
const MAX_INPUTS: u64 = 1_000_000;
const MAX_INPUT_BYTES: u64 = (HEADER + MAX_REST) as u64;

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

fn report(seed: u64, counts: &Counts) {
    for (name, evaluated) in CHECKS.iter().zip(counts.evaluated) {
        assert!(evaluated > 0, "{name} never ran");
        println!("evaluated {name:<30} {evaluated}");
    }
    for (k, name) in CLASSES.iter().enumerate() {
        let (reached, differed) = (counts.classes[k], counts.differences[k]);
        assert!(reached > 0, "class {name} was never reached");
        println!("expected  {name:<30} {reached} inputs, {differed} verdicts differ");
    }
    for (k, name) in CANARIES.iter().enumerate() {
        let (armed, fired) = (counts.armed[k], counts.fired[k]);
        assert!(armed > 0, "canary {name} was never armed");
        assert_eq!(armed, fired, "canary {name} fired on every arming");
        println!("canary    {name:<30} armed {armed} fired {fired}");
    }
    for (name, count) in VERDICTS.iter().zip(counts.verdicts) {
        println!("verdict   {name:<30} {count}");
    }
    println!(
        "replay ok: seed {seed}, {} inputs, digest {:016x}, run twice, {}",
        counts.inputs,
        counts.digest,
        if cfg!(feature = "oracle") {
            "compared with the oracles"
        } else {
            "first-party outputs only"
        }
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
    report(seed, &first);
    if let Some(expected) = digest {
        assert_eq!(
            first.digest, expected,
            "seed {seed}'s digest {:016x} is the committed {expected:016x}",
            first.digest
        );
        println!("digest matches the committed {expected:016x}");
    }
    std::process::ExitCode::SUCCESS
}
