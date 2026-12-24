use inflate_decoder_fuzz::check::SEED_BYTES;
use inflate_decoder_fuzz::draws::Draws;
use inflate_decoder_fuzz::{CANARIES, CHECKS, Counts, KINDS, PLANTS, check, outcome_names};

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 2_000;
const MAX_INPUTS: u64 = 1_000_000;
const RAW_MAX_BYTES: usize = 300;

fn run(seed: u64, inputs: u64) -> Counts {
    let mut draws = Draws::new(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let mut counts = Counts::default();
    for _ in 0..inputs {
        let length = SEED_BYTES + 1 + draws.below(RAW_MAX_BYTES + 1);
        let data = draws.bytes(length);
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

fn report(seed: u64, inputs: u64, counts: &Counts) {
    for (name, evaluated) in CHECKS.iter().zip(counts.evaluated) {
        assert_eq!(evaluated, inputs, "{name} ran on every input");
        println!("evaluated {name:<22} {evaluated}");
    }
    for (name, count) in KINDS.iter().zip(counts.kinds) {
        assert!(count > 0, "no input made a {name} stream");
        println!("stream    {name:<22} {count}");
    }
    for (name, count) in outcome_names().iter().zip(counts.outcomes) {
        println!("outcome   {name:<22} {count}");
    }
    for (k, name) in CANARIES.iter().enumerate() {
        let (armed, fired) = (counts.armed[k], counts.fired[k]);
        assert!(armed > 0, "canary {name} was never armed");
        assert_eq!(armed, fired, "canary {name} fired on every arming");
        println!("canary    {name:<22} armed {armed} fired {fired}");
    }
    for (k, (name, _)) in PLANTS.iter().enumerate() {
        let (planted, caught) = (counts.planted[k], counts.caught[k]);
        assert!(caught > 0, "plant {name} was never caught");
        println!("plant     {name:<22} planted {planted} caught {caught}");
    }
    println!(
        "replay ok: seed {seed}, {} inputs, digest {:016x}, run twice, compared with zlib-rs",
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
    if let Some(expected) = digest {
        assert_eq!(
            first.digest, expected,
            "seed {seed}'s digest is the committed one"
        );
        println!("digest matches the committed {expected:016x}");
    }
    std::process::ExitCode::SUCCESS
}
