use ecc_p384_fuzz::common::{Counts, Names};

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 2_000;
const MAX_INPUTS: u64 = 1_000_000;
const MIN_REACH_THOUSANDTHS: u64 = 10;

struct Curve {
    name: &'static str,
    names: &'static Names,
    max_input_bytes: u64,
    check: fn(&[u8], &mut Counts),
}

const CURVES: [Curve; 6] = [
    Curve {
        name: "k256",
        names: &ecc_p384_fuzz::k256::NAMES,
        max_input_bytes: ecc_p384_fuzz::k256::HEADER as u64 + 80,
        check: ecc_p384_fuzz::k256::check,
    },
    Curve {
        name: "p256",
        names: &ecc_p384_fuzz::p256::NAMES,
        max_input_bytes: (ecc_p384_fuzz::p256::HEADER + ecc_p384_fuzz::p256::RAW_MAX) as u64,
        check: ecc_p384_fuzz::p256::check,
    },
    Curve {
        name: "p384-ecdsa",
        names: &ecc_p384_fuzz::p384_ecdsa::NAMES,
        max_input_bytes: (ecc_p384_fuzz::p384_ecdsa::HEADER + ecc_p384_fuzz::p384_ecdsa::RAW_MAX)
            as u64,
        check: ecc_p384_fuzz::p384_ecdsa::check,
    },
    Curve {
        name: "c25519",
        names: &ecc_p384_fuzz::c25519::NAMES,
        max_input_bytes: (ecc_p384_fuzz::c25519::HEADER + ecc_p384_fuzz::c25519::MESSAGE_MAX)
            as u64,
        check: ecc_p384_fuzz::c25519::check,
    },
    Curve {
        name: "x25519-batch",
        names: &ecc_p384_fuzz::x25519_batch::NAMES,
        max_input_bytes: (ecc_p384_fuzz::x25519_batch::SCALAR_BYTES
            + ecc_p384_fuzz::x25519_batch::POINTS_MAX * ecc_p384_fuzz::x25519_batch::POINT_BYTES)
            as u64,
        check: ecc_p384_fuzz::x25519_batch::check,
    },
    Curve {
        name: "x25519-unclamped",
        names: &ecc_p384_fuzz::x25519_unclamped::NAMES,
        max_input_bytes: ecc_p384_fuzz::x25519_unclamped::INPUT_BYTES as u64,
        check: ecc_p384_fuzz::x25519_unclamped::check,
    },
];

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

fn run(curve: &Curve, seed: u64, inputs: u64) -> Counts {
    let mut rng = Rng(seed);
    let mut counts = Counts::new(curve.names);
    let mut data = Vec::new();
    for _ in 0..inputs {
        let len =
            usize::try_from(rng.next_u64() % (curve.max_input_bytes + 1)).expect("fits usize");
        data.clear();
        data.extend((0..len).map(|_| rng.next_u64().to_le_bytes()[0]));
        (curve.check)(&data, &mut counts);
    }
    counts
}

struct Options {
    curve: &'static Curve,
    seed: u64,
    inputs: u64,
    digest: Option<u64>,
}

const USAGE: &str = "usage: curves --curve <name> [--seed <n>] [--inputs <n>] [--digest <hex>]";

fn parse(args: &[String]) -> Result<Options, String> {
    let mut curve = None;
    let (mut seed, mut inputs, mut digest) = (DEFAULT_SEED, DEFAULT_INPUTS, None);
    let mut rest = args;
    while let [flag, value, tail @ ..] = rest {
        let number = |radix| {
            u64::from_str_radix(value, radix).map_err(|_| format!("{flag} {value} is not a number"))
        };
        match flag.as_str() {
            "--curve" => {
                curve = Some(
                    CURVES
                        .iter()
                        .find(|curve| curve.name == value)
                        .ok_or_else(|| format!("unknown curve {value}"))?,
                );
            }
            "--seed" => seed = number(10)?,
            "--inputs" => inputs = number(10)?,
            "--digest" => digest = Some(number(16)?),
            _ => return Err(format!("unknown flag {flag}")),
        }
        rest = tail;
    }
    if !rest.is_empty() {
        return Err(USAGE.to_owned());
    }
    let curve = curve.ok_or_else(|| USAGE.to_owned())?;
    if inputs == 0 || inputs > MAX_INPUTS {
        return Err(format!(
            "--inputs {inputs} is outside 1 through {MAX_INPUTS}"
        ));
    }
    Ok(Options {
        curve,
        seed,
        inputs,
        digest,
    })
}

fn report(curve: &Curve, seed: u64, inputs: u64, counts: &Counts) {
    let names = counts.names();
    for (name, evaluated) in names.checks.iter().zip(&counts.evaluated) {
        assert!(
            1000 * evaluated >= MIN_REACH_THOUSANDTHS * inputs,
            "{name} ran on {evaluated} of {inputs} inputs"
        );
        println!("evaluated {name:<26} {evaluated}");
    }
    for (k, name) in names.canaries.iter().enumerate() {
        let (armed, fired) = (counts.armed[k], counts.fired[k]);
        assert!(armed > 0, "canary {name} was never armed");
        assert_eq!(armed, fired, "canary {name} fired on every arming");
        println!("canary    {name:<26} armed {armed} fired {fired}");
    }
    for (name, reached) in names.expected.iter().zip(&counts.expected) {
        assert!(*reached > 0, "the expected class {name} was never reached");
        println!("expected  {name:<26} {reached}");
    }
    println!(
        "replay ok: {} seed {seed}, {} inputs, digest {:016x}, run twice",
        curve.name, counts.inputs, counts.digest
    );
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Options {
        curve,
        seed,
        inputs,
        digest,
    } = match parse(&args) {
        Ok(options) => options,
        Err(error) => {
            eprintln!("curves: {error}");
            return std::process::ExitCode::FAILURE;
        }
    };
    let first = run(curve, seed, inputs);
    let second = run(curve, seed, inputs);
    assert_eq!(first, second, "two runs of seed {seed} agree");
    report(curve, seed, inputs, &first);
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
