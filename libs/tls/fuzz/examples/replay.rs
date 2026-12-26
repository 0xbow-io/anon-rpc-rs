use std::collections::BTreeMap;

use tls_client_fuzz::{CHANGES, CLASSES, Counts, MAX_INPUT, Mutation, check, classify, compare};

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 2_000;
const MAX_INPUTS: u64 = 100_000;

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

fn inputs(seed: u64, n: u64) -> impl Iterator<Item = Vec<u8>> {
    let mut rng = Rng(seed);
    (0..n).map(move |_| {
        (0..MAX_INPUT)
            .map(|_| rng.next_u64().to_le_bytes()[0])
            .collect()
    })
}

fn corpus() -> Vec<Vec<u8>> {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("corpus/differential");
    let mut paths: Vec<_> = std::fs::read_dir(&dir)
        .expect("the corpus directory")
        .map(|e| e.expect("a corpus entry").path())
        .collect();
    paths.sort();
    paths
        .iter()
        .map(|p| std::fs::read(p).expect("a corpus seed"))
        .collect()
}

fn decisions(c: &Counts) -> (u64, u64, u64, &BTreeMap<Mutation, u64>, u64, u64, u64) {
    (
        c.inputs,
        c.both_connect,
        c.both_refuse,
        &c.mutations,
        c.canary_armed,
        c.canary_fired,
        c.digest,
    )
}

fn run(seed: u64, n: u64) -> Counts {
    let mut counts = Counts::default();
    for data in corpus().into_iter().chain(inputs(seed, n)) {
        check(&data, &mut counts);
    }
    counts
}

fn survey(seed: u64, n: u64) {
    let mut kinds: BTreeMap<String, (u64, String)> = BTreeMap::new();
    for data in inputs(seed, n) {
        let (sc, ours, theirs, _) = compare(&data);
        if ours != theirs {
            let class =
                classify(&sc, &ours, &theirs).map_or("unexpected".into(), |c| format!("{c:?}"));
            let key = format!(
                "{class} {:?}\n  tls-client {ours:?}\n  rustls     {theirs:?}",
                sc.mutation
            );
            let e = kinds.entry(key).or_insert((0, format!("{sc:?}")));
            e.0 += 1;
        }
    }
    for (k, (count, example)) in &kinds {
        println!("{count:>6}  {k}\n        e.g. {example}");
    }
    println!("survey: {} disagreement kinds in {n} inputs", kinds.len());
}

struct Options {
    seed: u64,
    inputs: u64,
    digest: Option<u64>,
    survey: bool,
}

fn parse(args: &[String]) -> Result<Options, String> {
    let mut options = Options {
        seed: DEFAULT_SEED,
        inputs: DEFAULT_INPUTS,
        digest: None,
        survey: false,
    };
    let mut rest = args;
    loop {
        match rest {
            [flag, tail @ ..] if flag == "--survey" => {
                options.survey = true;
                rest = tail;
            }
            [flag, value, tail @ ..] => {
                let number = |radix| {
                    u64::from_str_radix(value, radix)
                        .map_err(|_| format!("{flag} {value} is not a number"))
                };
                match flag.as_str() {
                    "--seed" => options.seed = number(10)?,
                    "--inputs" => options.inputs = number(10)?,
                    "--digest" => options.digest = Some(number(16)?),
                    _ => return Err(format!("unknown flag {flag}")),
                }
                rest = tail;
            }
            [] => break,
            [_] => {
                return Err(
                    "usage: replay [--seed <n>] [--inputs <n>] [--digest <hex>] [--survey]".into(),
                );
            }
        }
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
    println!("connected {} by both", counts.both_connect);
    println!(
        "refused   {} by both, {} with the same alert",
        counts.both_refuse, counts.same_alert
    );
    assert!(
        counts.both_connect > 0,
        "no connection was made by both clients"
    );
    assert!(
        counts.both_refuse > 0,
        "no server was refused by both clients"
    );
    for m in Mutation::ALL {
        let n = counts.mutations.get(&m).copied().unwrap_or(0);
        assert!(n > 0, "the change {m:?} was never made");
        println!("change    {m:?} {n}");
    }
    for (class, n) in CLASSES.iter().zip(counts.classes) {
        assert!(n > 0, "the expected class {class:?} was never reached");
        println!("expected  {class:?} {n}");
    }
    for change in CHANGES {
        let n = counts.steps.taken.get(&change).copied().unwrap_or(0);
        assert!(n > 0, "no step went {change:?}");
        println!("steps     {:?} to {:?} {n}", change.0, change.1);
    }
    for (name, n) in counts.steps.faults() {
        assert!(n > 0, "the fault \"{name}\" was never planted");
        println!("fault     {name}: planted and refused {n}");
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
    let options = match parse(&args) {
        Ok(options) => options,
        Err(error) => {
            eprintln!("replay: {error}");
            return std::process::ExitCode::FAILURE;
        }
    };
    if options.survey {
        survey(options.seed, options.inputs);
        return std::process::ExitCode::SUCCESS;
    }
    let first = run(options.seed, options.inputs);
    let second = run(options.seed, options.inputs);
    assert_eq!(
        decisions(&first),
        decisions(&second),
        "two runs of seed {} agree",
        options.seed
    );
    report(options.seed, &first);
    if let Some(expected) = options.digest {
        assert_eq!(
            first.digest, expected,
            "seed {}'s digest {:016x} is the committed {expected:016x}",
            options.seed, first.digest
        );
        println!("digest matches the committed {expected:016x}");
    }
    std::process::ExitCode::SUCCESS
}
