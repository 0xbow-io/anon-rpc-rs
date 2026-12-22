use std::{collections::BTreeMap, fs, path::Path, process::Command};

use xtask_fuzz::{Outcome, Rng, Verdict, check_semver, compare_rust, compare_toml, mutate_rust};

const EXAMPLES_MAX: usize = 20;

fn root() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
}

fn tracked(pattern: &str) -> Vec<String> {
    let output = Command::new("git")
        .args(["ls-files", "-z", "--", pattern])
        .current_dir(root())
        .output()
        .expect("git ls-files");
    String::from_utf8(output.stdout)
        .expect("utf-8 paths")
        .split('\0')
        .filter(|path| !path.is_empty())
        .map(str::to_owned)
        .collect()
}

#[derive(Default)]
struct Tally {
    both_refuse: u64,
    equal: u64,
    ours_only: BTreeMap<String, u64>,
    bad: u64,
}

impl Tally {
    fn add(&mut self, outcome: Outcome, label: &str, text: &str, save: Option<&Path>) {
        match outcome {
            Outcome::BothRefuse => self.both_refuse += 1,
            Outcome::Equal => self.equal += 1,
            Outcome::OursRefusesOnly(error) => {
                let reason = error
                    .split_once(": ")
                    .map_or(error.as_str(), |(_, reason)| reason)
                    .to_owned();
                let count = self.ours_only.entry(reason.clone()).or_default();
                *count += 1;
                if *count <= 3
                    && let Some(save) = save
                {
                    let dir = save.join("ours-only");
                    fs::create_dir_all(&dir).expect("a directory");
                    let name = reason.replace(|c: char| !c.is_ascii_alphanumeric(), "_");
                    fs::write(dir.join(format!("{name}-{count}.rs")), text).expect("a file");
                }
            }
            Outcome::TheirsRefusesOnly(error) => self.bad(
                &format!("{label}: ours accepts, syn refuses: {error}"),
                text,
                save,
            ),
            Outcome::Differ(difference) => self.bad(&format!("{label}: {difference}"), text, save),
        }
    }

    fn bad(&mut self, message: &str, text: &str, save: Option<&Path>) {
        self.bad += 1;
        if self.bad <= u64::try_from(EXAMPLES_MAX).unwrap_or(0) {
            println!("BAD {message}");
            if let Some(save) = save {
                let dir = save.join("bad");
                fs::create_dir_all(&dir).expect("a directory");
                fs::write(dir.join(format!("{}.rs", self.bad)), text).expect("a file");
            }
        }
    }

    fn report(&self, name: &str) {
        println!(
            "{name}: equal {}, both refuse {}, ours refuses only {}, bad {}",
            self.equal,
            self.both_refuse,
            self.ours_only.values().sum::<u64>(),
            self.bad
        );
        for (reason, count) in &self.ours_only {
            println!("  ours refuses only: {count} x {reason}");
        }
    }
}

fn rust(mutations: u64, seed: u64, save: Option<&Path>) -> bool {
    let files = tracked("*.rs");
    let mut tally = Tally::default();
    let mut texts = Vec::new();
    for path in &files {
        let text = fs::read_to_string(root().join(path)).expect("a tracked file");
        tally.add(compare_rust(&text), path, &text, save);
        texts.push((path, text));
    }
    tally.report(&format!("tracked Rust files ({})", files.len()));
    let clean = tally.bad == 0 && tally.ours_only.is_empty() && tally.both_refuse == 0;
    let mut mutated = Tally::default();
    let mut rng = Rng(seed);
    for (path, text) in &texts {
        for _ in 0..mutations {
            let input = mutate_rust(text, &mut rng);
            mutated.add(compare_rust(&input), path, &input, save);
        }
    }
    mutated.report(&format!("mutated Rust inputs ({mutations} per file)"));
    clean && mutated.bad == 0
}

fn toml(mutations: u64, seed: u64) -> bool {
    let files = tracked("*.toml");
    let mut counts = BTreeMap::<String, u64>::new();
    let mut rng = Rng(seed);
    let mut clean = true;
    for path in &files {
        let text = fs::read_to_string(root().join(path)).expect("a tracked file");
        let (verdict, detail) = compare_toml(&text);
        if verdict != Verdict::Equal {
            println!("tracked {path}: {verdict:?} {detail}");
            clean = false;
        }
        for _ in 0..mutations {
            let input = mutate_rust(&text, &mut rng);
            let (verdict, detail) = compare_toml(&input);
            *counts.entry(format!("{verdict:?}")).or_default() += 1;
            if verdict == Verdict::Bad {
                clean = false;
                println!("BAD mutated {path}: {detail}");
            }
        }
    }
    println!("tracked TOML files: {}; mutated: {counts:?}", files.len());
    clean
}

fn semver(inputs: u64, seed: u64) -> bool {
    let alphabet = b"0123456789012..--++aZz_ v";
    let mut rng = Rng(seed);
    let mut accepted = 0u64;
    let mut bad = 0u64;
    let mut previous = String::from("0.0.0");
    for _ in 0..inputs {
        let mut text = String::new();
        if rng.below(3) == 0 {
            text = format!("{}.{}.{}", rng.below(3), rng.below(12), rng.below(3));
        }
        for _ in 0..rng.below(18) {
            text.push(char::from(alphabet[rng.below(alphabet.len())]));
        }
        match check_semver(&previous, &text) {
            Ok(true) => accepted += 1,
            Ok(false) => {}
            Err(difference) => {
                bad += 1;
                println!("BAD {difference}");
            }
        }
        if !text.is_empty() {
            previous = text;
        }
    }
    println!("semver: {inputs} pairs, both accept {accepted}, bad {bad}");
    bad == 0
}

fn replay() -> bool {
    let corpus = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/corpus"));
    let mut clean = true;
    for target in ["rust", "toml", "semver"] {
        let mut paths = fs::read_dir(corpus.join(target))
            .expect("a corpus directory")
            .map(|entry| entry.expect("an entry").path())
            .collect::<Vec<_>>();
        paths.sort();
        for path in &paths {
            let data = fs::read(path).expect("a corpus input");
            let Ok(text) = std::str::from_utf8(&data) else {
                continue;
            };
            let failure = match target {
                "rust" => match compare_rust(text) {
                    Outcome::TheirsRefusesOnly(error) => Some(error),
                    Outcome::Differ(difference) => Some(difference),
                    _ => None,
                },
                "toml" => {
                    let (verdict, detail) = compare_toml(text);
                    (verdict == Verdict::Bad).then_some(detail)
                }
                _ => {
                    let (left, right) = text.split_once('\n').unwrap_or((text, ""));
                    check_semver(left, right).err()
                }
            };
            if let Some(failure) = failure {
                clean = false;
                println!("BAD {}: {failure}", path.display());
            }
        }
        println!("{target}: {} corpus inputs replayed", paths.len());
    }
    clean
}

fn main() {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let number = |flag: &str, default: u64| {
        args.iter()
            .position(|arg| arg == flag)
            .and_then(|index| args.get(index + 1))
            .map_or(default, |value| value.parse().expect("a number"))
    };
    let save = args
        .iter()
        .position(|arg| arg == "--save")
        .and_then(|index| args.get(index + 1))
        .map(Path::new);
    let seed = number("--seed", 1);
    let clean = match args.first().map(String::as_str) {
        Some("rust") => rust(number("--mutations", 0), seed, save),
        Some("toml") => toml(number("--mutations", 0), seed),
        Some("semver") => semver(number("--inputs", 1_000_000), seed),
        Some("replay") => replay(),
        Some("show") => args.iter().skip(1).all(|path| {
            let text = fs::read_to_string(path).expect("a file");
            let outcome = compare_rust(&text);
            println!("{path}: {outcome:?}");
            !matches!(outcome, Outcome::TheirsRefusesOnly(_) | Outcome::Differ(_))
        }),
        _ => {
            eprintln!(
                "usage: oracle rust|toml|semver|replay|show FILE... [--mutations N] [--inputs N] [--seed N] [--save DIR]"
            );
            std::process::exit(2);
        }
    };
    if !clean {
        std::process::exit(1);
    }
}
