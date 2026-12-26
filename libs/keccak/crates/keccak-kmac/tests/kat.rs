use std::collections::BTreeMap;
use std::path::Path;

use keccak_kmac::{
    Absorbing, CShake128, CShake256, Domain, KECCAK_F1600_ROUNDS, Kmac128, Kmac256, LANES, State,
    keccak_p1600, keccak256, kmac128, kmac256, sha3_224, sha3_256, sha3_384, sha3_512, shake128,
    shake256,
};

const FILES: [&str; 10] = [
    "fips202-boundaries.txt",
    "fips202-keccak-p.txt",
    "fips202-rustcrypto-sha3.txt",
    "fips202-tiny-keccak.txt",
    "keccak256-boundaries.txt",
    "keccak256-ecosystem.txt",
    "rfc9861-turboshake.txt",
    "sp800-185-boundaries.txt",
    "sp800-185-rustcrypto-cshake.txt",
    "sp800-185-samples.txt",
];

const REACH: [(&str, usize); 16] = [
    ("cshake128", 261),
    ("cshake256", 260),
    ("keccak-c", 3),
    ("keccak-p", 2),
    ("keccak256", 20),
    ("kmac128", 30),
    ("kmac256", 30),
    ("kmacxof128", 30),
    ("kmacxof256", 30),
    ("sha3-224", 264),
    ("sha3-256", 268),
    ("sha3-384", 263),
    ("sha3-512", 265),
    ("shake128", 298),
    ("shake256", 296),
    ("turboshake", 23),
];

const SKIPPED_WIDTHS: usize = 6;

type Fields<'a> = BTreeMap<&'a str, &'a str>;

type Outcome = (Vec<u8>, Vec<u8>);

type KmacFn = fn(&[u8], &[u8], &[u8], &mut [u8]);

#[test]
fn known_answers() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/vectors");
    let mut reached: BTreeMap<String, usize> = BTreeMap::new();
    let mut skipped = 0;
    let mut failures = Vec::new();
    for file in FILES {
        let text = std::fs::read_to_string(dir.join(file)).expect("the vector file is readable");
        for (number, line) in text.lines().enumerate() {
            if line.starts_with('#') || line.trim().is_empty() {
                continue;
            }
            let mut words = line.split_whitespace();
            let function = words.next().expect("a line names its function");
            let fields: Fields<'_> = words
                .map(|word| word.split_once('=').expect("a field is key=value"))
                .collect();
            match evaluate(function, &fields) {
                Some((got, expected)) if got == expected => {}
                Some((got, expected)) => failures.push(format!(
                    "{file}:{}: {function}: got {}, expected {}",
                    number + 1,
                    hex(&got),
                    hex(&expected)
                )),
                None => {
                    skipped += 1;
                    continue;
                }
            }
            *reached.entry(function.to_owned()).or_default() += 1;
        }
    }
    assert!(
        failures.is_empty(),
        "{} vectors failed:\n{}",
        failures.len(),
        failures.join("\n")
    );
    assert_eq!(
        skipped, SKIPPED_WIDTHS,
        "only the narrow Keccak-f widths are skipped"
    );
    for (function, at_least) in REACH {
        let count = reached.get(function).copied().unwrap_or(0);
        assert!(
            count >= at_least,
            "{function}: {count} vectors, expected {at_least}"
        );
    }
    assert_eq!(
        reached.len(),
        REACH.len(),
        "no function outside the reach targets: {reached:?}"
    );
}

fn evaluate(function: &str, fields: &Fields<'_>) -> Option<Outcome> {
    let field = |key: &str| bytes(fields.get(key).unwrap_or_else(|| panic!("no field {key}")));
    let digest = |f: fn(&[u8]) -> Vec<u8>| (f(&field("msg")), field("md"));
    Some(match function {
        "sha3-224" => digest(|m| sha3_224(m).to_vec()),
        "sha3-256" => digest(|m| sha3_256(m).to_vec()),
        "sha3-384" => digest(|m| sha3_384(m).to_vec()),
        "sha3-512" => digest(|m| sha3_512(m).to_vec()),
        "keccak256" => digest(|m| keccak256(m).to_vec()),
        "shake128" => xof(fields, shake128),
        "shake256" => xof(fields, shake256),
        "keccak-c" => (keccak_c(fields), field("md")),
        "keccak-p" => return permutation(fields),
        "cshake128" => xof(fields, |m, out| {
            let mut h = CShake128::new(&field("n"), &field("s"));
            h.update(m);
            h.finalize().squeeze(out);
        }),
        "cshake256" => xof(fields, |m, out| {
            let mut h = CShake256::new(&field("n"), &field("s"));
            h.update(m);
            h.finalize().squeeze(out);
        }),
        "kmac128" => kmac(fields, kmac128),
        "kmac256" => kmac(fields, kmac256),
        "kmacxof128" => xof(fields, |m, out| {
            let mut h = Kmac128::new(&field("key"), &field("s"));
            h.update(m);
            h.finalize_xof().squeeze(out);
        }),
        "kmacxof256" => xof(fields, |m, out| {
            let mut h = Kmac256::new(&field("key"), &field("s"));
            h.update(m);
            h.finalize_xof().squeeze(out);
        }),
        "turboshake" => xof(fields, |m, out| turboshake(fields, m, out)),
        other => panic!("unknown function {other}"),
    })
}

fn xof(fields: &Fields<'_>, f: impl Fn(&[u8], &mut [u8])) -> Outcome {
    let expected = bytes(fields["out"]);
    let skip: usize = fields
        .get("skip")
        .map_or(0, |s| s.parse().expect("skip is a number"));
    let mut out = vec![0u8; skip + expected.len()];
    f(&bytes(fields["msg"]), &mut out);
    (out[skip..].to_vec(), expected)
}

fn kmac(fields: &Fields<'_>, f: KmacFn) -> Outcome {
    let expected = bytes(fields["out"]);
    let mut out = vec![0u8; expected.len()];
    f(
        &bytes(fields["key"]),
        &bytes(fields["msg"]),
        &bytes(fields["s"]),
        &mut out,
    );
    (out, expected)
}

fn keccak_c(fields: &Fields<'_>) -> Vec<u8> {
    fn run<const RATE: usize>(msg: &[u8], len: usize) -> Vec<u8> {
        let mut sponge = Absorbing::<RATE>::new();
        sponge.absorb(msg);
        let mut out = vec![0u8; len];
        sponge.finalize(Domain::KECCAK).squeeze(&mut out);
        out
    }
    let msg = bytes(fields["msg"]);
    let len = bytes(fields["md"]).len();
    match fields["c"] {
        "448" => run::<144>(&msg, len),
        "512" => run::<136>(&msg, len),
        "768" => run::<104>(&msg, len),
        "1024" => run::<72>(&msg, len),
        other => panic!("no Keccak[c] with c = {other}"),
    }
}

fn permutation(fields: &Fields<'_>) -> Option<Outcome> {
    if fields["l"] != "6" {
        return None;
    }
    let rounds = fields.get("rounds").map_or(KECCAK_F1600_ROUNDS, |r| {
        r.parse().expect("rounds is a number")
    });
    let mut state = state_of(&bytes(fields["in"]));
    keccak_p1600(&mut state, rounds);
    Some((bytes_of(&state), bytes(fields["out"])))
}

fn turboshake(fields: &Fields<'_>, msg: &[u8], out: &mut [u8]) {
    const ROUNDS: usize = 12;
    let rate = match fields["c"] {
        "256" => 168,
        "512" => 136,
        other => panic!("no TurboSHAKE with c = {other}"),
    };
    let domain = bytes(fields["d"]);
    let mut state = [0u8; 200];
    for block in msg.chunks(rate) {
        xor_into(&mut state, block);
        if block.len() == rate {
            permute(&mut state, ROUNDS);
        }
    }
    let pos = msg.len() % rate;
    state[pos] ^= domain[0];
    state[rate - 1] ^= 0x80;
    for chunk in out.chunks_mut(rate) {
        permute(&mut state, ROUNDS);
        chunk.copy_from_slice(&state[..chunk.len()]);
    }
}

fn xor_into(state: &mut [u8; 200], block: &[u8]) {
    for (s, b) in state.iter_mut().zip(block) {
        *s ^= b;
    }
}

fn permute(bytes: &mut [u8; 200], rounds: usize) {
    let mut state = state_of(bytes);
    keccak_p1600(&mut state, rounds);
    bytes.copy_from_slice(&bytes_of(&state));
}

fn state_of(bytes: &[u8]) -> State {
    assert_eq!(
        bytes.len(),
        8 * LANES,
        "a Keccak-f[1600] state is 200 bytes"
    );
    let mut state = [0u64; LANES];
    for (lane, chunk) in state.iter_mut().zip(bytes.as_chunks::<8>().0) {
        *lane = u64::from_le_bytes(*chunk);
    }
    state
}

fn bytes_of(state: &State) -> Vec<u8> {
    state.iter().flat_map(|lane| lane.to_le_bytes()).collect()
}

fn bytes(field: &str) -> Vec<u8> {
    if let Some(n) = field.strip_prefix("ptn:") {
        let n: usize = n.parse().expect("ptn length");
        return (0..n)
            .map(|i| u8::try_from(i % 251).expect("below 251"))
            .collect();
    }
    if let Some(rest) = field.strip_prefix("rep:") {
        let (count, hex) = rest.split_once(':').expect("rep:<count>:<hex>");
        return parse_hex(hex).repeat(count.parse().expect("rep count"));
    }
    parse_hex(field)
}

fn parse_hex(text: &str) -> Vec<u8> {
    assert!(
        text.len().is_multiple_of(2),
        "hex has an even number of digits"
    );
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).expect("hex digits"))
        .collect()
}

fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    bytes.iter().fold(String::new(), |mut text, b| {
        write!(text, "{b:02x}").expect("writing to a String");
        text
    })
}
