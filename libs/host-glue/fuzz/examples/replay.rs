use host_glue_fuzz::{CANARIES, CLASSES, Counts, MAX_INPUT_BYTES, check};

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 20_000;
const MAX_INPUTS: u64 = 10_000_000;
const MIN_REACH: u64 = 50;
const REACH_SCALE: u64 = 100_000;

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
        check(&data, &mut counts);
    }
    counts
}

fn committed() {
    let corpus = concat!(env!("CARGO_MANIFEST_DIR"), "/corpus/crossing");
    let mut paths: Vec<_> = std::fs::read_dir(corpus)
        .and_then(Iterator::collect::<Result<Vec<_>, _>>)
        .expect("the committed inputs")
        .iter()
        .map(std::fs::DirEntry::path)
        .collect();
    paths.sort();
    assert!(!paths.is_empty(), "{corpus} is empty");
    for path in &paths {
        let data = std::fs::read(path).expect("a committed input");
        let checked = std::panic::catch_unwind(|| check(&data, &mut Counts::default()));
        assert!(checked.is_ok(), "{} departs from the model", path.display());
    }
    println!("{} committed inputs", paths.len());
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
    let reached = |count: u64| count * REACH_SCALE >= MIN_REACH * inputs && count > 0;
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
    committed();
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
