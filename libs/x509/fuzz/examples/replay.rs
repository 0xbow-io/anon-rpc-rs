use x509_verify_fuzz::{CLASSES, Counts, MAX_INPUT, check};

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 5_000;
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
    #[expect(clippy::disallowed_methods, reason = "`MAX_INPUT` names the maximum")]
    let mut data = Vec::with_capacity(MAX_INPUT);
    for _ in 0..inputs {
        data.clear();
        data.extend((0..MAX_INPUT).map(|_| rng.next_u64().to_le_bytes()[0]));
        check(&data, &mut counts);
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
    println!("inputs    {}", counts.inputs);
    println!("mutated   {}", counts.mutated);
    println!("accepted  {} by both", counts.both_accept);
    println!("refused   {} by both", counts.both_refuse);
    assert!(
        counts.both_accept > 0,
        "no chain was accepted by both verifiers"
    );
    assert!(
        counts.both_refuse > 0,
        "no chain was refused by both verifiers"
    );
    assert!(counts.mutated > 0, "no input was mutated");
    for (class, n) in CLASSES.iter().zip(counts.classes) {
        assert!(n > 0, "the expected class {class:?} was never reached");
        println!("expected  {class:?} {n}");
    }
    assert!(
        counts.canary_armed > 0,
        "the accept-all canary was never armed"
    );
    assert_eq!(
        counts.canary_armed, counts.canary_fired,
        "the canary fired on every arming"
    );
    println!(
        "canary    accept-all armed {} fired {}",
        counts.canary_armed, counts.canary_fired
    );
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
