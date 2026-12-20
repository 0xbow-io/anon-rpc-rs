use inflate_decoder::checksums::{adler32, adler32_portable, crc32, crc32_portable};
use inflate_decoder_fuzz::draws::Draws;

const DEFAULT_SEED: u64 = 1;
const DEFAULT_INPUTS: u64 = 2_000;
const MAX_INPUTS: u64 = 100_000;
const INPUT_MAX_BYTES: usize = 20_000;
const OFFSETS: usize = 4;
const ADLER_MODULUS: u32 = 65_521;
const CANARY_PERIOD: u64 = 7;

#[derive(Debug, Default, PartialEq, Eq)]
struct Counts {
    inputs: u64,
    compared: u64,
    armed: u64,
    fired: u64,
    digest: u64,
}

fn reduced(check: u32) -> u32 {
    (((check >> 16) % ADLER_MODULUS) << 16) | ((check & 0xffff) % ADLER_MODULUS)
}

fn run(seed: u64, inputs: u64) -> Counts {
    let mut draws = Draws::new(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let mut counts = Counts::default();
    for input in 0..inputs {
        let length = draws.below(INPUT_MAX_BYTES + 1);
        let data = draws.bytes(length);
        let check = draws.word().to_le_bytes();
        let check = u32::from_le_bytes([check[0], check[1], check[2], check[3]]);
        let bytes = &data[draws.below(OFFSETS).min(length)..];
        let adler = adler32(reduced(check), bytes);
        let crc = crc32(check, bytes);
        assert_eq!(
            adler,
            adler32_portable(reduced(check), bytes),
            "Adler-32 kernels agree on input {input} of seed {seed}"
        );
        assert_eq!(
            crc,
            crc32_portable(check, bytes),
            "CRC-32 kernels agree on input {input} of seed {seed}"
        );
        counts.compared += 2;
        if input % CANARY_PERIOD == 0 {
            counts.armed += 1;
            let planted = adler ^ 1;
            if planted != adler32_portable(reduced(check), bytes) {
                counts.fired += 1;
            }
        }
        counts.inputs += 1;
        counts.digest = (counts.digest.rotate_left(17) ^ (u64::from(adler) << 32 | u64::from(crc)))
            .wrapping_mul(0x0100_0000_01b3);
    }
    counts
}

fn parse(args: &[String]) -> Result<(u64, u64), String> {
    let (mut seed, mut inputs) = (DEFAULT_SEED, DEFAULT_INPUTS);
    let mut rest = args;
    while let [flag, value, tail @ ..] = rest {
        let number = value
            .parse::<u64>()
            .map_err(|_| format!("{flag} {value} is not a number"))?;
        match flag.as_str() {
            "--seed" => seed = number,
            "--inputs" => inputs = number,
            _ => return Err(format!("unknown flag {flag}")),
        }
        rest = tail;
    }
    if !rest.is_empty() {
        return Err("usage: checksums [--seed <n>] [--inputs <n>]".to_owned());
    }
    if inputs == 0 || inputs > MAX_INPUTS {
        return Err(format!(
            "--inputs {inputs} is outside 1 through {MAX_INPUTS}"
        ));
    }
    Ok((seed, inputs))
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (seed, inputs) = match parse(&args) {
        Ok(options) => options,
        Err(error) => {
            eprintln!("checksums: {error}");
            return std::process::ExitCode::FAILURE;
        }
    };
    let first = run(seed, inputs);
    let second = run(seed, inputs);
    assert_eq!(first, second, "two runs of seed {seed} agree");
    assert!(first.armed > 0, "the planted bug was armed");
    assert_eq!(
        first.armed, first.fired,
        "the planted bug fired on every arming"
    );
    println!(
        "canary    planted-bit-flip       armed {} fired {}",
        first.armed, first.fired
    );
    println!(
        "checksums ok: seed {seed}, {} inputs, {} comparisons, digest {:016x}, run twice",
        first.inputs, first.compared, first.digest
    );
    std::process::ExitCode::SUCCESS
}
