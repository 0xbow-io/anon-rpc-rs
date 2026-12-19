use aead_ciphers_fuzz::{
    AAD_LENGTH_AT, AAD_MAX, CANARIES, CHECKS, Counts, HEADER, Input, MAX_REST, RECORD_OCTETS,
    SHORT_MESSAGE_MAX, check,
};

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 2_000;
const MAX_INPUTS: u64 = 1_000_000;
const MAX_INPUT_BYTES: u64 = (HEADER + MAX_REST) as u64;
const SHORT_INPUT_BYTES: u64 = (HEADER + AAD_MAX + SHORT_MESSAGE_MAX) as u64;
const RECORD_EDGES: [usize; 3] = [RECORD_OCTETS - 1, RECORD_OCTETS, RECORD_OCTETS + 1];
const MIN_REACH_THOUSANDTHS: u64 = 1000;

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
    for i in 0..inputs {
        let cap = if i % 2 == 0 {
            SHORT_INPUT_BYTES
        } else {
            MAX_INPUT_BYTES
        };
        let len = usize::try_from(rng.next_u64() % (cap + 1)).expect("fits usize");
        data.clear();
        data.extend((0..len).map(|_| rng.next_u64().to_le_bytes()[0]));
        check(&Input::read(&data), &mut counts);
    }
    for message in RECORD_EDGES {
        data.clear();
        data.extend((0..HEADER + message).map(|_| rng.next_u64().to_le_bytes()[0]));
        data[AAD_LENGTH_AT] = 0;
        let input = Input::read(&data);
        assert_eq!(
            input.message.len(),
            message,
            "the input holds the whole message"
        );
        check(&input, &mut counts);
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
        assert!(
            1000 * evaluated >= MIN_REACH_THOUSANDTHS * inputs,
            "{name} ran on {evaluated} of {inputs} inputs"
        );
        println!("evaluated {name:<27} {evaluated}");
    }
    for (k, name) in CANARIES.iter().enumerate() {
        let (armed, fired) = (counts.armed[k], counts.fired[k]);
        assert!(armed > 0, "canary {name} was never armed");
        assert_eq!(armed, fired, "canary {name} fired on every arming");
        println!("canary    {name:<27} armed {armed} fired {fired}");
    }
    assert!(
        counts.last_block_refusals > 0,
        "the last-block refusal class was never reached"
    );
    println!(
        "expected  last-block-refusals         {}",
        counts.last_block_refusals
    );
    assert!(counts.refused_opens > 0, "no tampered open was refused");
    println!(
        "expected  refused-opens               {}",
        counts.refused_opens
    );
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
    report(seed, inputs, &first);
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
