use zstd_decoder_fuzz::generate::{self, LENGTHS, LEVELS, Rng, SHAPES};
use zstd_decoder_fuzz::{
    ALLOWED, CANARIES, CAPACITY, CHECKS, Counts, Input, Oracle, RESERVED_SIZE, WINDOW, check,
    comparator_self_test, craft, fill_self_test,
};

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 3_000;
const MAX_INPUTS: u64 = 1_000_000;
const TRAILING: [u8; 3] = [1, 2, 3];

fn seeds(oracle: &mut Oracle, counts: &mut Counts) {
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    let mut previous = Vec::new();
    let mut frames = Vec::new();
    for len in LENGTHS {
        for shape in 0..SHAPES {
            let data = generate::shaped(&mut rng, shape, len);
            for (at, level) in LEVELS.into_iter().enumerate() {
                let mut frame = generate::compressed(&data, level);
                if at % 2 == 1 {
                    frame.extend(TRAILING);
                }
                frames.push(frame);
            }
        }
    }
    for shape in 0..SHAPES {
        frames.push(generate::streamed(&generate::shaped(
            &mut rng, shape, 300_000,
        )));
    }
    for frame in frames {
        check(
            &Input {
                previous: &previous,
                frame: &frame,
            },
            oracle,
            counts,
        );
        previous = frame;
    }
    for (what, frame) in craft::found() {
        assert!(
            zstd::bulk::decompress(&frame, CAPACITY).is_err(),
            "libzstd decodes {what}"
        );
        let input = Input {
            previous: &[],
            frame: &frame,
        };
        check(&input, oracle, counts);
    }
    edges(&mut rng, oracle, counts);
    for (what, frame) in craft::unchecked() {
        assert!(
            zstd_decoder::decode(&frame, craft::UNCHECKED_LEN, WINDOW).is_ok(),
            "the decoder refuses {what}"
        );
        let input = Input {
            previous: &[],
            frame: &frame,
        };
        check(&input, oracle, counts);
    }
}

fn edges(rng: &mut Rng, oracle: &mut Oracle, counts: &mut Counts) {
    for (what, frame, decodes) in craft::edges(rng) {
        assert_eq!(
            zstd::bulk::decompress(&frame, CAPACITY).is_ok(),
            decodes,
            "libzstd's verdict on {what}"
        );
        let input = Input {
            previous: &[],
            frame: &frame,
        };
        check(&input, oracle, counts);
    }
    for frame in [
        generate::compressed(&generate::tailed(rng, 300_000), 1),
        generate::compressed(&generate::tailed(rng, 300_000), 19),
        generate::compressed(&generate::far(rng), 19),
    ] {
        let input = Input {
            previous: &[],
            frame: &frame,
        };
        check(&input, oracle, counts);
    }
    for (what, frame, decodes) in craft::reserved_sizes() {
        assert_eq!(
            zstd::bulk::decompress(&frame, CAPACITY).is_ok(),
            decodes,
            "libzstd's verdict on {what}"
        );
        assert_eq!(
            zstd_decoder::decode(&frame, 3, WINDOW).err(),
            Some(zstd_decoder::Error::Invalid(RESERVED_SIZE)),
            "{what}"
        );
        let input = Input {
            previous: &[],
            frame: &frame,
        };
        check(&input, oracle, counts);
    }
    let late = craft::late_literals(rng);
    let input = Input {
        previous: &[],
        frame: &late,
    };
    check(&input, oracle, counts);
    let bound = craft::LATE_LITERALS_AT + 10;
    assert_eq!(
        zstd_decoder::decode(&late, bound, WINDOW).err(),
        Some(zstd_decoder::Error::Longer {
            at_least: bound as u64 + 1
        }),
        "literals past a bound"
    );
    let (what, frame) = craft::long_offset();
    let bytes = zstd::bulk::decompress(&frame, craft::LONG_OFFSET_LEN).expect("libzstd decodes");
    let ours = zstd_decoder::decode(&frame, bytes.len(), WINDOW);
    assert!(
        matches!(&ours, Ok((out, rest)) if *out == bytes && rest.is_empty()),
        "the decoder differs from libzstd on {what}"
    );
}

fn run(seed: u64, inputs: u64, dump: Option<&str>) -> Counts {
    let mut oracle = Oracle::new();
    let mut counts = Counts::default();
    seeds(&mut oracle, &mut counts);
    let mut rng = Rng(seed);
    let mut previous = Vec::new();
    for _ in 0..inputs {
        let frame = generate::frame(&mut rng);
        if let Some(path) = dump {
            std::fs::write(path, Input::write(&previous, &frame)).expect("write the input");
        }
        check(
            &Input {
                previous: &previous,
                frame: &frame,
            },
            &mut oracle,
            &mut counts,
        );
        previous = frame;
    }
    counts
}

struct Options {
    seed: u64,
    inputs: u64,
    digest: Option<u64>,
    dump: Option<String>,
}

fn parse(args: &[String]) -> Result<Options, String> {
    let mut options = Options {
        seed: DEFAULT_SEED,
        inputs: DEFAULT_INPUTS,
        digest: None,
        dump: None,
    };
    let mut rest = args;
    while let [flag, value, tail @ ..] = rest {
        match flag.as_str() {
            "--seed" => options.seed = value.parse().map_err(|e| format!("--seed: {e}"))?,
            "--inputs" => options.inputs = value.parse().map_err(|e| format!("--inputs: {e}"))?,
            "--digest" => {
                let hex = value.trim_start_matches("0x");
                options.digest =
                    Some(u64::from_str_radix(hex, 16).map_err(|e| format!("--digest: {e}"))?);
            }
            "--dump" => options.dump = Some(value.clone()),
            _ => return Err(format!("unknown flag {flag}")),
        }
        rest = tail;
    }
    if let [flag] = rest {
        return Err(format!("{flag} needs a value"));
    }
    if options.inputs == 0 || options.inputs > MAX_INPUTS {
        return Err(format!("--inputs is from 1 to {MAX_INPUTS}"));
    }
    Ok(options)
}

fn require_reach(counts: &Counts) {
    for ((check, least), &evaluated) in CHECKS.iter().zip(&counts.evaluated) {
        assert!(
            evaluated >= *least,
            "{check} was reached on {evaluated} inputs, below its target of {least}"
        );
    }
    for ((name, _, least), &allowed) in ALLOWED.iter().zip(&counts.allowed) {
        assert!(
            allowed >= *least,
            "allowed difference {name} was reached on {allowed} inputs, below its target of {least}"
        );
    }
    for (at, canary) in CANARIES.iter().enumerate() {
        assert!(counts.armed[at] > 0, "canary {canary} was never armed");
        assert_eq!(
            counts.armed[at], counts.fired[at],
            "canary {canary} was armed and not fired"
        );
    }
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let options = match parse(&args) {
        Ok(options) => options,
        Err(error) => {
            eprintln!("error: {error}");
            return std::process::ExitCode::FAILURE;
        }
    };
    comparator_self_test();
    fill_self_test();
    let dump = options.dump.as_deref();
    let first = run(options.seed, options.inputs, dump);
    let second = run(options.seed, options.inputs, dump);
    assert_eq!(first, second, "two runs of seed {} differ", options.seed);
    if let Some(digest) = options.digest {
        assert_eq!(
            first.digest, digest,
            "the digest is {:016x}, not the expected {digest:016x}",
            first.digest
        );
    }
    println!(
        "{} inputs, seed {} with {} generated, twice: digest {:016x}",
        first.inputs, options.seed, options.inputs, first.digest
    );
    for ((check, least), evaluated) in CHECKS.iter().zip(&first.evaluated) {
        println!("  {check}: {evaluated} (target {least})");
    }
    for (at, canary) in CANARIES.iter().enumerate() {
        println!(
            "  canary {canary}: armed {}, fired {}",
            first.armed[at], first.fired[at]
        );
    }
    for ((name, _, least), allowed) in ALLOWED.iter().zip(&first.allowed) {
        println!("  allowed {name}: {allowed} (target {least})");
    }
    require_reach(&first);
    std::process::ExitCode::SUCCESS
}
