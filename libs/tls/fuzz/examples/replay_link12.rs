use std::collections::BTreeMap;

use tls_client_fuzz::MAX_INPUT;
use tls_client_fuzz::link12::{Change, Counts, EXCUSES, Excuse, Target, check, compare, excuse};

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

fn corpus(target: Target) -> Vec<Vec<u8>> {
    let name = match target {
        Target::Link => "corpus/link12",
        Target::Web => "corpus/client12",
    };
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(name);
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

fn run(target: Target, seed: u64, n: u64) -> Counts {
    let mut counts = Counts::default();
    for data in corpus(target).into_iter().chain(inputs(seed, n)) {
        check(target, &data, &mut counts);
    }
    counts
}

fn survey(target: Target, seed: u64, n: u64) {
    let mut kinds: BTreeMap<String, (u64, String)> = BTreeMap::new();
    for data in inputs(seed, n) {
        let o = compare(target, &data);
        if o.even && o.ours != o.theirs {
            let class = excuse(&o.scenario, &o.ours, &o.theirs)
                .map_or("unexpected".into(), |c| format!("{c:?}"));
            let key = format!(
                "{class} {:?}\n  tls-client {:?}\n  rustls     {:?}",
                o.scenario.change, o.ours, o.theirs
            );
            let input = ct_hex::encode(&data, ct_hex::Case::Lower);
            let e = kinds
                .entry(key)
                .or_insert((0, format!("{:?} input {input}", o.scenario)));
            e.0 += 1;
        }
    }
    for (k, (count, example)) in &kinds {
        println!("{count:>6}  {k}\n        e.g. {example}");
    }
    println!("survey: {} disagreement kinds in {n} inputs", kinds.len());
}

struct Options {
    target: Target,
    seed: u64,
    inputs: u64,
    survey: bool,
    input: Option<Vec<u8>>,
}

fn parse(args: &[String]) -> Result<Options, String> {
    let mut options = Options {
        target: Target::Link,
        seed: DEFAULT_SEED,
        inputs: DEFAULT_INPUTS,
        survey: false,
        input: None,
    };
    let mut rest = args;
    for _ in 0..args.len() {
        match rest {
            [flag, tail @ ..] if flag == "--survey" => {
                options.survey = true;
                rest = tail;
            }
            [flag, value, tail @ ..] if flag == "--target" => {
                options.target = match value.as_str() {
                    "link" => Target::Link,
                    "web" => Target::Web,
                    _ => return Err(format!("--target {value} is not link or web")),
                };
                rest = tail;
            }
            [flag, value, tail @ ..] if flag == "--input" => {
                let data = ct_hex::decode(value.as_bytes(), ct_hex::Alphabet::Either)
                    .map_err(|_| format!("--input {value} is not hex"))?;
                options.input = Some(data);
                rest = tail;
            }
            [flag, value, tail @ ..] => {
                let number = value
                    .parse::<u64>()
                    .map_err(|_| format!("{flag} {value} is not a number"))?;
                match flag.as_str() {
                    "--seed" => options.seed = number,
                    "--inputs" => options.inputs = number,
                    _ => return Err(format!("unknown flag {flag}")),
                }
                rest = tail;
            }
            [] => break,
            [_] => {
                return Err(
                    "usage: replay_link12 [--target link|web] [--seed <n>] [--inputs <n>] [--survey] \
                     [--input <hex>]"
                        .into(),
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

fn reachable(target: Target, e: Excuse) -> bool {
    match target {
        Target::Link => !matches!(e, Excuse::CcsDropped | Excuse::BigCookie),
        Target::Web => !matches!(e, Excuse::CcsDropped | Excuse::LeafDecode),
    }
}

fn report(target: Target, seed: u64, counts: &Counts) {
    println!("inputs    {}, {} uneven", counts.inputs, counts.uneven);
    assert_eq!(
        counts.uneven, 0,
        "an input's flights differed in length on every attempt"
    );
    println!(
        "both      {} connected, {} refused alike, {} stalled alike",
        counts.both_connect, counts.both_refuse, counts.both_stall
    );
    assert!(
        counts.both_connect > 0,
        "no relay was reached by both clients"
    );
    assert!(
        counts.both_refuse > 0,
        "no relay was refused by both clients"
    );
    for c in Change::ALL.into_iter().chain(Change::EXTRA) {
        let made = counts.changes.get(&c).copied().unwrap_or(0);
        let applied = counts.applied.get(&c).copied().unwrap_or(0);
        assert!(
            c == Change::None || applied > 0,
            "the change {c:?} was never applied"
        );
        println!("change    {c:?} drawn {made} applied {applied}");
    }
    for (v, n) in &counts.versions {
        println!("version   {v:04x} reached {n}");
    }
    for (class, n) in &counts.classes {
        println!("refusal   {class:?} {n}");
    }
    for e in EXCUSES {
        let n = counts.excused.get(&e).copied().unwrap_or(0);
        assert!(
            n > 0 || !reachable(target, e),
            "the expected divergence {e:?} was never reached"
        );
        println!("expected  {e:?} {n}");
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
    if target == Target::Web {
        assert!(
            counts.root_canary_armed > 0,
            "the foreign-root canary was never armed"
        );
    }
    assert_eq!(
        counts.root_canary_armed, counts.root_canary_fired,
        "the foreign-root canary fired on every arming"
    );
    println!(
        "canary    foreign-root armed {} fired {}",
        counts.root_canary_armed, counts.root_canary_fired
    );
    println!(
        "replay ok: {target:?}, seed {seed}, {} inputs, run twice",
        counts.inputs
    );
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let options = match parse(&args) {
        Ok(options) => options,
        Err(error) => {
            eprintln!("replay_link12: {error}");
            return std::process::ExitCode::FAILURE;
        }
    };
    if let Some(data) = &options.input {
        let o = compare(options.target, data);
        println!(
            "{:?}\n  tls-client {:?}\n  rustls     {:?}",
            o.scenario, o.ours, o.theirs
        );
        return std::process::ExitCode::SUCCESS;
    }
    if options.survey {
        survey(options.target, options.seed, options.inputs);
        return std::process::ExitCode::SUCCESS;
    }
    let first = run(options.target, options.seed, options.inputs);
    let second = run(options.target, options.seed, options.inputs);
    let decisions = |c: &Counts| {
        (
            c.inputs,
            c.both_connect,
            c.canary_armed,
            c.canary_fired,
            c.root_canary_armed,
        )
    };
    assert_eq!(
        decisions(&first),
        decisions(&second),
        "two runs of seed {} agree",
        options.seed
    );
    report(options.target, options.seed, &first);
    std::process::ExitCode::SUCCESS
}
