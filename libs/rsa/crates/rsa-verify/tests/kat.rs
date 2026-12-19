use std::collections::BTreeMap;

use rsa_verify::asn1::{
    AlgorithmIdentifier, AlgorithmParameters, HashAlgorithm, Integer, MaskGenAlgorithm,
    MaskGenParameters, Oid, RsassaPssParams, SimpleParameters,
};
use rsa_verify::x509::{
    AlgorithmError, KeyAlgorithm, ParamsError, PssParamsId, SignatureAlgorithm, UseError,
    key_algorithm, signature_algorithm, signature_allowed,
};
use rsa_verify::{
    DIGEST_PARTS, HashId, Hashes, Inconsistent, KeyError, PssParams, PublicKey, Refusal, Sha2, tls,
    verify_pkcs1v15, verify_pkcs1v15_unprefixed, verify_pss,
};

const SUITES: [(&str, usize); 16] = [
    ("digest-info.txt", 7),
    ("sha1.txt", 134),
    ("keys.txt", 28),
    ("pss-vect.txt", 60),
    ("ring-pss-verify.txt", 54),
    ("ring-pss-sign.txt", 20),
    ("ring-pkcs1-verify.txt", 217),
    ("ring-pkcs1-sign.txt", 74),
    ("ring-primitive.txt", 9),
    ("rustcrypto-rsa.txt", 14),
    ("chromium.txt", 25),
    ("crafted-pss.txt", 628),
    ("crafted-pkcs1.txt", 328),
    ("crafted-tls.txt", 120),
    ("crafted-x509.txt", 488),
    ("tor-unprefixed.txt", 112),
];

const HASH_NAMES: [(&str, HashId); 7] = [
    ("sha1", HashId::Sha1),
    ("sha224", HashId::Sha224),
    ("sha256", HashId::Sha256),
    ("sha384", HashId::Sha384),
    ("sha512", HashId::Sha512),
    ("sha512-224", HashId::Sha512_224),
    ("sha512-256", HashId::Sha512_256),
];

type Fields = BTreeMap<String, String>;
type Outcome = (String, String, Option<String>);

#[expect(
    clippy::many_single_char_names,
    reason = "FIPS 180-4 names the working variables a to e"
)]
fn sha1(message: &[u8]) -> [u8; 20] {
    let mut h: [u32; 5] = [
        0x6745_2301,
        0xefcd_ab89,
        0x98ba_dcfe,
        0x1032_5476,
        0xc3d2_e1f0,
    ];
    let mut padded = message.to_vec();
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&(8 * message.len() as u64).to_be_bytes());
    for block in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 80];
        for t in 0..16 {
            w[t] = u32::from_be_bytes(block[4 * t..4 * t + 4].try_into().unwrap());
        }
        for t in 16..80 {
            w[t] = (w[t - 3] ^ w[t - 8] ^ w[t - 14] ^ w[t - 16]).rotate_left(1);
        }
        let [mut a, mut b, mut c, mut d, mut e] = h;
        for (t, &word) in w.iter().enumerate() {
            let (f, k) = match t {
                0..=19 => ((b & c) | (!b & d), 0x5a82_7999),
                20..=39 => (b ^ c ^ d, 0x6ed9_eba1),
                40..=59 => ((b & c) | (b & d) | (c & d), 0x8f1b_bcdc),
                _ => (b ^ c ^ d, 0xca62_c1d6),
            };
            let temp = a
                .rotate_left(5)
                .wrapping_add(f)
                .wrapping_add(e)
                .wrapping_add(k)
                .wrapping_add(word);
            (e, d, c, b, a) = (d, c, b.rotate_left(30), a, temp);
        }
        for (x, y) in h.iter_mut().zip([a, b, c, d, e]) {
            *x = x.wrapping_add(y);
        }
    }
    let mut out = [0u8; 20];
    for (i, word) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

struct KatHashes;

impl Hashes for KatHashes {
    fn supports(&self, _id: HashId) -> bool {
        true
    }

    fn digest(&self, id: HashId, parts: [&[u8]; DIGEST_PARTS], out: &mut [u8]) {
        if id == HashId::Sha1 {
            out.copy_from_slice(&sha1(&parts.concat()));
        } else {
            Sha2.digest(id, parts, out);
        }
    }
}

fn plain_hex(text: &str) -> Result<Vec<u8>, String> {
    if text == "-" {
        return Ok(Vec::new());
    }
    ct_hex::decode(text.as_bytes(), ct_hex::Alphabet::Either)
        .map_err(|error| format!("{error} in '{text}'"))
}

fn parse_hex(text: &str) -> Result<Vec<u8>, String> {
    let parts: Vec<&str> = text.split(':').collect();
    match parts.as_slice() {
        ["rep", count, hex] => {
            let n: usize = count
                .parse()
                .map_err(|_| format!("bad repeat count in '{text}'"))?;
            Ok(plain_hex(hex)?.repeat(n))
        }
        _ => plain_hex(text),
    }
}

fn hex(bytes: &[u8]) -> String {
    ct_hex::encode(bytes, ct_hex::Case::Lower)
}

fn field<'f>(fields: &'f Fields, key: &str) -> Result<&'f str, String> {
    fields
        .get(key)
        .map(String::as_str)
        .ok_or_else(|| format!("missing field '{key}'"))
}

fn hash_named(name: &str) -> Result<HashId, String> {
    HASH_NAMES
        .iter()
        .find(|(n, _)| *n == name)
        .map(|(_, id)| *id)
        .ok_or_else(|| format!("unknown hash '{name}'"))
}

fn hash_name(id: HashId) -> &'static str {
    HASH_NAMES
        .iter()
        .find(|(_, h)| *h == id)
        .map_or("?", |(n, _)| n)
}

fn key_error_name(error: KeyError) -> &'static str {
    match error {
        KeyError::ModulusEven => "modulus-even",
        KeyError::ExponentTooSmall => "exponent-too-small",
        KeyError::ExponentTooLarge => "exponent-too-large",
        KeyError::ExponentEven => "exponent-even",
    }
}

fn inconsistent_name(step: Inconsistent) -> &'static str {
    match step {
        Inconsistent::MessageTooLong => "pss:message-too-long",
        Inconsistent::EmLenTooShort => "pss:em-len",
        Inconsistent::Trailer => "pss:trailer",
        Inconsistent::MaskedDbTopBits => "pss:top-bits",
        Inconsistent::MaskTooLong => "pss:mask-too-long",
        Inconsistent::PaddingNonzero => "pss:padding",
        Inconsistent::Separator => "pss:separator",
        Inconsistent::HashMismatch => "pss:hash",
    }
}

fn refusal_name(refusal: Refusal) -> &'static str {
    match refusal {
        Refusal::UnsupportedHash => "unsupported-hash",
        Refusal::SignatureLength => "signature-length",
        Refusal::ModulusTooLarge => "modulus-too-large",
        Refusal::RepresentativeOutOfRange => "out-of-range",
        Refusal::IntegerTooLarge => "integer-too-large",
        Refusal::Inconsistent(step) => inconsistent_name(step),
        Refusal::MessageTooLong => "message-too-long",
        Refusal::ModulusTooShort => "modulus-too-short",
        Refusal::EncodingMismatch => "mismatch",
    }
}

fn verdict(result: Result<Result<(), Refusal>, KeyError>) -> String {
    match result {
        Ok(Ok(())) => "valid".to_owned(),
        Ok(Err(refusal)) => refusal_name(refusal).to_owned(),
        Err(error) => format!("invalid-key:{}", key_error_name(error)),
    }
}

fn check(kind: &str, expected: &str, got: &str) -> Outcome {
    if expected == got {
        (kind.to_owned(), "match".to_owned(), None)
    } else {
        (
            kind.to_owned(),
            "mismatch".to_owned(),
            Some(format!("expected {expected}, got {got}")),
        )
    }
}

fn check_verify(kind: &str, expected: &str, got: &str) -> Outcome {
    let matches = expected == got || (expected == "reject" && got != "valid");
    let failure = (!matches).then(|| format!("expected {expected}, got {got}"));
    (kind.to_owned(), got.to_owned(), failure)
}

fn oid_der(dotted: &str) -> Result<Vec<u8>, String> {
    let arcs = dotted
        .split('.')
        .map(|a| a.parse::<u128>().map_err(|_| format!("bad OID '{dotted}'")))
        .collect::<Result<Vec<_>, _>>()?;
    if arcs.len() < 2 {
        return Err(format!("bad OID '{dotted}'"));
    }
    let mut out = Vec::new();
    for arc in std::iter::once(40 * arcs[0] + arcs[1]).chain(arcs[2..].iter().copied()) {
        let mut groups = vec![(arc & 0x7f) as u8];
        let mut rest = arc >> 7;
        while rest != 0 {
            groups.push((rest & 0x7f) as u8 | 0x80);
            rest >>= 7;
        }
        out.extend(groups.iter().rev());
    }
    Ok(out)
}

fn integer_der(text: &str) -> Result<Vec<u8>, String> {
    let value: i128 = text.parse().map_err(|_| format!("bad integer '{text}'"))?;
    let mut bytes = value.to_be_bytes().to_vec();
    while bytes.len() > 1
        && ((bytes[0] == 0 && bytes[1] & 0x80 == 0) || (bytes[0] == 0xff && bytes[1] & 0x80 != 0))
    {
        bytes.remove(0);
    }
    Ok(bytes)
}

#[derive(Default)]
struct Arena(Vec<Vec<u8>>);

impl Arena {
    fn oid(&mut self, dotted: &str) -> Result<usize, String> {
        self.0.push(oid_der(dotted)?);
        Ok(self.0.len() - 1)
    }

    fn integer(&mut self, text: &str) -> Result<usize, String> {
        self.0.push(integer_der(text)?);
        Ok(self.0.len() - 1)
    }
}

enum Aid {
    Plain(usize, &'static str),
    Pss(usize, PssText),
}

struct PssText {
    hash: Option<(usize, &'static str)>,
    mask_gen: Option<MaskGenText>,
    salt: Option<usize>,
    trailer: Option<usize>,
}

enum MaskGenText {
    Absent(usize),
    Other(usize),
    Hash(usize, (usize, &'static str)),
}

fn parse_hash_alg(text: &str, arena: &mut Arena) -> Result<(usize, &'static str), String> {
    match text.split(':').collect::<Vec<_>>().as_slice() {
        [o] => Ok((arena.oid(o)?, "absent")),
        [o, "null"] => Ok((arena.oid(o)?, "null")),
        [o, "other"] => Ok((arena.oid(o)?, "other")),
        _ => Err(format!("bad hash algorithm '{text}'")),
    }
}

fn parse_mask_gen(text: &str, arena: &mut Arena) -> Result<MaskGenText, String> {
    match text.split('/').collect::<Vec<_>>().as_slice() {
        [o, "-"] => Ok(MaskGenText::Absent(arena.oid(o)?)),
        [o, "other"] => Ok(MaskGenText::Other(arena.oid(o)?)),
        [o, h] => {
            let oid = arena.oid(o)?;
            Ok(MaskGenText::Hash(oid, parse_hash_alg(h, arena)?))
        }
        _ => Err(format!("bad mask generation algorithm '{text}'")),
    }
}

fn optional<T>(
    text: &str,
    arena: &mut Arena,
    parse: impl FnOnce(&str, &mut Arena) -> Result<T, String>,
) -> Result<Option<T>, String> {
    if text == "-" {
        Ok(None)
    } else {
        parse(text, arena).map(Some)
    }
}

fn parse_aid(text: &str, arena: &mut Arena) -> Result<Aid, String> {
    let (oid_text, params) = text.split_once(':').unwrap_or((text, ""));
    let oid = arena.oid(oid_text)?;
    match params {
        "" => return Ok(Aid::Plain(oid, "absent")),
        "null" => return Ok(Aid::Plain(oid, "null")),
        "other" => return Ok(Aid::Plain(oid, "other")),
        _ => {}
    }
    let inner = params
        .strip_prefix("pss{")
        .and_then(|p| p.strip_suffix('}'))
        .ok_or_else(|| format!("bad parameters '{params}'"))?;
    let [h, m, s, t] = inner.split(';').collect::<Vec<_>>()[..] else {
        return Err(format!("bad RSASSA-PSS-params '{params}'"));
    };
    let pss = PssText {
        hash: optional(h, arena, parse_hash_alg)?,
        mask_gen: optional(m, arena, parse_mask_gen)?,
        salt: optional(s, arena, |x, a| a.integer(x))?,
        trailer: optional(t, arena, |x, a| a.integer(x))?,
    };
    Ok(Aid::Pss(oid, pss))
}

const OTHER_HASH_PARAMS: [u8; 3] = [0x05, 0x01, 0x00];
const OTHER_MGF_PARAMS: [u8; 2] = [0x05, 0x00];
const OTHER_AID_PARAMS: [u8; 2] = [0x04, 0x00];

fn simple(kind: &str, other: &'static [u8]) -> SimpleParameters<'static> {
    match kind {
        "absent" => SimpleParameters::Absent,
        "null" => SimpleParameters::Null,
        _ => SimpleParameters::Other(other),
    }
}

fn hash_algorithm<'a>(arena: &'a Arena, (oid, kind): (usize, &str)) -> HashAlgorithm<'a> {
    HashAlgorithm {
        algorithm: Oid(&arena.0[oid]),
        parameters: simple(kind, &OTHER_HASH_PARAMS),
    }
}

fn mask_gen<'a>(arena: &'a Arena, text: &MaskGenText) -> MaskGenAlgorithm<'a> {
    let (oid, parameters) = match text {
        MaskGenText::Absent(o) => (*o, MaskGenParameters::Absent),
        MaskGenText::Other(o) => (*o, MaskGenParameters::Other(&OTHER_MGF_PARAMS)),
        MaskGenText::Hash(o, h) => (
            *o,
            MaskGenParameters::HashAlgorithm(hash_algorithm(arena, *h)),
        ),
    };
    MaskGenAlgorithm {
        algorithm: Oid(&arena.0[oid]),
        parameters,
    }
}

fn identifier<'a>(arena: &'a Arena, aid: &Aid) -> AlgorithmIdentifier<'a> {
    match aid {
        Aid::Plain(oid, kind) => AlgorithmIdentifier {
            algorithm: Oid(&arena.0[*oid]),
            parameters: match *kind {
                "absent" => AlgorithmParameters::Absent,
                "null" => AlgorithmParameters::Null,
                _ => AlgorithmParameters::Other(&OTHER_AID_PARAMS),
            },
        },
        Aid::Pss(oid, pss) => AlgorithmIdentifier {
            algorithm: Oid(&arena.0[*oid]),
            parameters: AlgorithmParameters::RsassaPss(RsassaPssParams {
                hash_algorithm: pss.hash.map(|h| hash_algorithm(arena, h)),
                mask_gen_algorithm: pss.mask_gen.as_ref().map(|m| mask_gen(arena, m)),
                salt_length: pss.salt.map(|s| Integer(&arena.0[s])),
                trailer_field: pss.trailer.map(|t| Integer(&arena.0[t])),
            }),
        },
    }
}

fn params_error_name(error: ParamsError) -> &'static str {
    match error {
        ParamsError::HashUnknown => "hash-unknown",
        ParamsError::HashParameters => "hash-parameters",
        ParamsError::MaskGenUnknown => "mgf-unknown",
        ParamsError::MaskGenParameters => "mgf-parameters",
        ParamsError::SaltLengthNegative => "salt-negative",
        ParamsError::TrailerField => "trailer-field",
    }
}

fn algorithm_error_name(error: AlgorithmError) -> String {
    match error {
        AlgorithmError::UnknownAlgorithm => "error:unknown-algorithm".to_owned(),
        AlgorithmError::Parameters => "error:parameters".to_owned(),
        AlgorithmError::Pss(e) => format!("error:{}", params_error_name(e)),
    }
}

fn integer_text(value: Integer<'_>) -> String {
    let mut n: u128 = 0;
    for &b in value.0 {
        n = (n << 8) | u128::from(b);
    }
    n.to_string()
}

fn pss_id_name(p: &PssParamsId<'_>) -> String {
    format!(
        "pss:{},{},{}",
        hash_name(p.hash),
        hash_name(p.mgf_hash),
        integer_text(p.salt_length)
    )
}

fn key_algorithm_name(result: &Result<KeyAlgorithm<'_>, AlgorithmError>) -> String {
    match result {
        Ok(KeyAlgorithm::RsaEncryption) => "rsaEncryption".to_owned(),
        Ok(KeyAlgorithm::RsassaPss(None)) => "pss".to_owned(),
        Ok(KeyAlgorithm::RsassaPss(Some(p))) => pss_id_name(p),
        Err(e) => algorithm_error_name(*e),
    }
}

fn signature_algorithm_name(result: &Result<SignatureAlgorithm<'_>, AlgorithmError>) -> String {
    match result {
        Ok(SignatureAlgorithm::Pss(p)) => pss_id_name(p),
        Ok(SignatureAlgorithm::Pkcs1v15(h)) => format!("pkcs1:{}", hash_name(*h)),
        Err(e) => algorithm_error_name(*e),
    }
}

fn use_error_name(error: UseError) -> &'static str {
    match error {
        UseError::PssKeyOnly => "pss-key-only",
        UseError::HashDiffers => "hash-differs",
        UseError::MgfHashDiffers => "mgf-hash-differs",
        UseError::SaltLengthShorter => "salt-shorter",
    }
}

fn key_check(fields: &Fields) -> Result<Result<(), KeyError>, String> {
    let (n, e) = (
        parse_hex(field(fields, "n")?)?,
        parse_hex(field(fields, "e")?)?,
    );
    Ok(PublicKey::new(&n, &e).map(|_| ()))
}

fn verify_line(
    fields: &Fields,
    run: impl FnOnce(&PublicKey<'_>, &[u8], &[u8]) -> Result<(), Refusal>,
) -> Result<String, String> {
    let (n, e) = (
        parse_hex(field(fields, "n")?)?,
        parse_hex(field(fields, "e")?)?,
    );
    let message = parse_hex(field(fields, "msg")?)?;
    let signature = parse_hex(field(fields, "sig")?)?;
    Ok(verdict(
        PublicKey::new(&n, &e).map(|key| run(&key, &message, &signature)),
    ))
}

fn x509_line(fields: &Fields) -> Result<Outcome, String> {
    let mut arena = Arena::default();
    let key_text = parse_aid(field(fields, "key")?, &mut arena)?;
    let sig_text = parse_aid(field(fields, "sig-alg")?, &mut arena)?;
    let (key_aid, sig_aid) = (identifier(&arena, &key_text), identifier(&arena, &sig_text));
    let ka = key_algorithm(&key_aid);
    let sa = signature_algorithm(&sig_aid);
    let usage = match (&ka, &sa) {
        (Ok(k), Ok(s)) => signature_allowed(k, s).map_or_else(use_error_name, |()| "ok"),
        _ => "-",
    };
    let got = format!(
        "{} {} {usage}",
        key_algorithm_name(&ka),
        signature_algorithm_name(&sa)
    );
    let expected = format!(
        "{} {} {}",
        field(fields, "key-result")?,
        field(fields, "sig-result")?,
        field(fields, "use")?
    );
    if expected != got {
        let failure = format!("constraints: expected {expected}, got {got}");
        return Ok(("x509".to_owned(), "constraints".to_owned(), Some(failure)));
    }
    let Some(expected_result) = fields.get("result") else {
        return Ok(("x509".to_owned(), "constraints".to_owned(), None));
    };
    let Ok(algorithm) = sa else {
        return Err("a signature line needs a usable signature algorithm".to_owned());
    };
    let got = verify_line(fields, |k, m, s| algorithm.verify(&KatHashes, k, m, s))?;
    Ok(check_verify("x509-verify", expected_result, &got))
}

fn tlskey_line(fields: &Fields) -> Result<Outcome, String> {
    let name = field(fields, "scheme")?;
    let scheme = tls::PSS_SCHEMES
        .iter()
        .find(|s| s.name == name)
        .ok_or_else(|| format!("unknown scheme '{name}'"))?;
    let mut arena = Arena::default();
    let text = parse_aid(field(fields, "key")?, &mut arena)?;
    let got = match key_algorithm(&identifier(&arena, &text)) {
        Ok(k) => {
            if scheme.key_allowed(&k) {
                "1"
            } else {
                "0"
            }
        }
        Err(_) => "key-error",
    };
    Ok(check("tlskey", field(fields, "allowed")?, got))
}

fn tls_line(fields: &Fields) -> Result<Outcome, String> {
    let name = field(fields, "scheme")?;
    let got = if let Some(s) = tls::PSS_SCHEMES.iter().find(|s| s.name == name) {
        verify_line(fields, |k, m, sig| s.verify(k, m, sig))?
    } else if let Some(s) = tls::PKCS1_SCHEMES.iter().find(|s| s.name == name) {
        verify_line(fields, |k, m, sig| s.verify(k, m, sig))?
    } else {
        return Err(format!("unknown scheme '{name}'"));
    };
    Ok(check_verify("tls", field(fields, "result")?, &got))
}

fn signature_line(kind: &str, fields: &Fields) -> Result<Outcome, String> {
    let hash = hash_named(field(fields, "hash")?)?;
    let got = if kind == "pss" {
        let salt_len = field(fields, "slen")?
            .parse()
            .map_err(|_| "bad slen".to_owned())?;
        let params = PssParams {
            hash,
            mgf_hash: hash_named(field(fields, "mgf")?)?,
            salt_len,
        };
        verify_line(fields, |k, m, s| verify_pss(&KatHashes, &params, k, m, s))?
    } else {
        verify_line(fields, |k, m, s| verify_pkcs1v15(&KatHashes, hash, k, m, s))?
    };
    Ok(check_verify(kind, field(fields, "result")?, &got))
}

fn eval_line(line: &str) -> Result<Option<Outcome>, String> {
    let line = line.trim();
    if line.is_empty() || line.starts_with('#') {
        return Ok(None);
    }
    let mut words = line.split(' ');
    let kind = words.next().unwrap_or_default();
    let mut fields = Fields::new();
    for word in words {
        let [k, v] = word.split('=').collect::<Vec<_>>()[..] else {
            return Err(format!("bad field '{word}'"));
        };
        fields.insert(k.to_owned(), v.to_owned());
    }
    let outcome = match kind {
        "sha1" => {
            let got = hex(&sha1(&parse_hex(field(&fields, "msg")?)?));
            check(kind, field(&fields, "md")?, &got)
        }
        "key" => {
            let got = match key_check(&fields)? {
                Ok(()) => "ok",
                Err(e) => key_error_name(e),
            };
            check(kind, field(&fields, "result")?, got)
        }
        "prefix" => {
            let id = hash_named(field(&fields, "hash")?)?;
            check(kind, field(&fields, "der")?, &hex(id.digest_info_prefix()))
        }
        "pss" | "pkcs1" => signature_line(kind, &fields)?,
        "unprefixed" => {
            let got = verify_line(&fields, verify_pkcs1v15_unprefixed)?;
            check_verify(kind, field(&fields, "result")?, &got)
        }
        "tls" => tls_line(&fields)?,
        "x509" => x509_line(&fields)?,
        "tlskey" => tlskey_line(&fields)?,
        _ => return Err(format!("unknown kind '{kind}'")),
    };
    Ok(Some(outcome))
}

fn run_suite(dir: &std::path::Path, file: &str, expected: usize) -> Vec<String> {
    let path = dir.join(file);
    let Ok(text) = std::fs::read_to_string(&path) else {
        return vec![format!("{file}: missing")];
    };
    let mut failures = Vec::new();
    let mut tally: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = 0;
    for (i, line) in text.lines().enumerate() {
        match eval_line(line) {
            Err(e) => failures.push(format!("{file}:{}: unreadable: {e}", i + 1)),
            Ok(None) => {}
            Ok(Some((kind, got, failure))) => {
                cases += 1;
                *tally.entry(format!("{kind} {got}")).or_default() += 1;
                if let Some(f) = failure {
                    failures.push(format!("{file}:{}: {kind}: {f}", i + 1));
                }
            }
        }
    }
    if cases != expected {
        failures.push(format!("{file}: {cases} cases, expected {expected}"));
    }
    let verdict = if failures.is_empty() { "PASS" } else { "FAIL" };
    println!(
        "{verdict} {file}: {cases} cases, {} failures",
        failures.len()
    );
    for (key, n) in &tally {
        println!("    {key}: {n}");
    }
    failures
}

#[test]
fn every_lean_vector() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/vectors");
    let mut failures = Vec::new();
    for (file, expected) in SUITES {
        failures.extend(run_suite(&dir, file, expected));
    }
    for f in failures.iter().take(40) {
        println!("  {f}");
    }
    assert!(failures.is_empty(), "{} vector failures", failures.len());
}
