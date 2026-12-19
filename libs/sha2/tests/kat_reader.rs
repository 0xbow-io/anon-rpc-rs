use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

pub const FILES: [&str; 8] = [
    "boundaries-mac.txt",
    "boundaries-sha2.txt",
    "fips180-examples.txt",
    "fips180-text.txt",
    "go-stdlib.txt",
    "refusals.txt",
    "rfc7914.txt",
    "rustcrypto.txt",
];

pub type Fields<'a> = BTreeMap<&'a str, &'a str>;

pub type Outcome = (Option<Vec<u8>>, Option<Vec<u8>>);

pub enum Verdict {
    Checked(Outcome),
    Unchecked,
    PastUsize,
    Elsewhere,
}

pub struct PastUsize;

pub fn known_answers(
    reach: &[(&str, usize)],
    skipped_expected: usize,
    evaluate: fn(&str, &Fields<'_>) -> Verdict,
) {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/vectors");
    let mut listed: Vec<String> = std::fs::read_dir(&dir)
        .expect("the vector directory is readable")
        .map(|entry| entry.expect("a directory entry").file_name())
        .map(|name| name.into_string().expect("a UTF-8 file name"))
        .filter(|name| Path::new(name).extension().is_some_and(|ext| ext == "txt"))
        .collect();
    listed.sort();
    assert_eq!(listed, FILES, "every vector file is read, and only those");
    let mut reached: BTreeMap<String, usize> = BTreeMap::new();
    let mut skipped = 0;
    let mut past_usize: BTreeMap<String, usize> = BTreeMap::new();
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
                Verdict::Checked((got, expected)) if got == expected => {}
                Verdict::Checked((got, expected)) => failures.push(format!(
                    "{file}:{}: {function}: got {}, expected {}",
                    number + 1,
                    show(got.as_deref()),
                    show(expected.as_deref())
                )),
                Verdict::Unchecked => {
                    skipped += 1;
                    continue;
                }
                Verdict::PastUsize => {
                    *past_usize.entry(function.to_owned()).or_default() += 1;
                    continue;
                }
                Verdict::Elsewhere => continue,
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
        skipped, skipped_expected,
        "only the lines the API doesn't expose skip"
    );
    assert_reach(reach, &reached, &past_usize);
}

fn assert_reach(
    reach: &[(&str, usize)],
    reached: &BTreeMap<String, usize>,
    past_usize: &BTreeMap<String, usize>,
) {
    if !past_usize.is_empty() {
        let total: usize = past_usize.values().sum();
        println!(
            "skipped {total} vectors whose output lengths are past usize::MAX ({} bits): {past_usize:?}",
            usize::BITS
        );
    }
    assert!(
        usize::BITS < 64 || past_usize.is_empty(),
        "a 64-bit target allocates every length: {past_usize:?}"
    );
    for &(function, at_least) in reach {
        let count = reached.get(function).copied().unwrap_or(0)
            + past_usize.get(function).copied().unwrap_or(0);
        assert!(
            count >= at_least,
            "{function}: {count} vectors, expected {at_least}"
        );
    }
    assert_eq!(
        reached.len(),
        reach.len(),
        "no function outside the reach targets: {reached:?}"
    );
}

macro_rules! by_hash {
    ($fields:expr, $h:ident => $body:expr) => {
        match *$fields.get("hash").expect("the line names its hash") {
            "sha224" => {
                type $h = sha2_hmac::Sha224;
                $body
            }
            "sha256" => {
                type $h = sha2_hmac::Sha256;
                $body
            }
            "sha384" => {
                type $h = sha2_hmac::Sha384;
                $body
            }
            "sha512" => {
                type $h = sha2_hmac::Sha512;
                $body
            }
            "sha512-224" => {
                type $h = sha2_hmac::Sha512_224;
                $body
            }
            "sha512-256" => {
                type $h = sha2_hmac::Sha512_256;
                $body
            }
            other => panic!("unknown hash {other}"),
        }
    };
}
pub(crate) use by_hash;

pub fn sized(
    fields: &Fields<'_>,
    result: Result<Option<Vec<u8>>, PastUsize>,
    key: &str,
) -> Verdict {
    match result {
        Ok(got) => Verdict::Checked((got, expected(fields, key))),
        Err(PastUsize) => Verdict::PastUsize,
    }
}

pub fn length(fields: &Fields<'_>) -> Result<usize, PastUsize> {
    let len: u64 = fields["len"].parse().expect("a length");
    usize::try_from(len).map_err(|_| PastUsize)
}

pub fn expected(fields: &Fields<'_>, key: &str) -> Option<Vec<u8>> {
    match fields[key] {
        "error" => None,
        hex => Some(bytes(hex)),
    }
}

pub fn bytes(field: &str) -> Vec<u8> {
    if let Some(rest) = field.strip_prefix("rep:") {
        let (count, unit) = rest.split_once(':').expect("rep:<count>:<hex>");
        return bytes(unit).repeat(count.parse().expect("a repeat count"));
    }
    ct_hex::decode(field.as_bytes(), ct_hex::Alphabet::Either).expect("hex digits")
}

fn show(bytes: Option<&[u8]>) -> String {
    bytes.map_or_else(
        || "a refusal".to_owned(),
        |b| {
            b.iter()
                .fold(String::with_capacity(2 * b.len()), |mut out, x| {
                    write!(out, "{x:02x}").expect("writing to a String succeeds");
                    out
                })
        },
    )
}
