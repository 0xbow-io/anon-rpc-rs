use std::path::{Path, PathBuf};

use x509_verify::cert::{self, Certificate};
use x509_verify::der::{self, BitString, Class, DateTime, Tag};
use x509_verify::error::Error;
use x509_verify::extensions::{self, GeneralName, NameConstraints};
use x509_verify::generic::{self, Primitive, Visitor};
use x509_verify::mtc::{self, Cosigner, CosignerPolicy, HASH_SIZE, Hash, MtcCa, TrustedSubtree};
use x509_verify::names;
use x509_verify::path::{self, Parsed, ReferenceId, TrustAnchor};
use x509_verify::reader::{self, Reader};
use x509_verify::signature::{self, PublicKey};

const SUITES: [(&str, usize); 13] = [
    ("der.txt", 118),
    ("mtc-merkle.txt", 19),
    ("chromium-signed-data.txt", 37),
    ("webpki.txt", 6),
    ("platform-verifier.txt", 26),
    ("rustls-names.txt", 191),
    ("rfc9881.txt", 18),
    ("pkits.txt", 72),
    ("generated-certs.txt", 84),
    ("generated-chains.txt", 125),
    ("generated-bounds.txt", 10),
    ("generated-mtc.txt", 32),
    ("fuzz-differential.txt", 13),
];

fn vectors_dir() -> PathBuf {
    Path::new(LIBRARY).join("lean/vectors")
}

struct Fields<'a>(Vec<(&'a str, &'a str)>);

impl<'a> Fields<'a> {
    fn get(&self, k: &str) -> Option<&'a str> {
        self.0.iter().find(|(key, _)| *key == k).map(|(_, v)| *v)
    }

    fn str(&self, k: &str) -> &'a str {
        self.get(k).unwrap_or_else(|| panic!("missing field {k}"))
    }

    fn hex(&self, k: &str) -> Vec<u8> {
        hex(self.str(k))
    }

    fn nat(&self, k: &str) -> u64 {
        self.str(k).parse().expect("a number")
    }
}

fn hex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    ct_hex::decode(s.as_bytes(), ct_hex::Alphabet::Either).expect("hex digits")
}

fn hex_list(s: &str) -> Vec<Vec<u8>> {
    if s == "-" {
        Vec::new()
    } else {
        s.split(',').map(hex).collect()
    }
}

fn to_hex(b: &[u8]) -> String {
    ct_hex::encode(b, ct_hex::Case::Lower)
}

fn parse_time(s: &str) -> DateTime {
    der::decode_generalized_time(format!("{s}Z").as_bytes()).expect("a time")
}

fn error_name(e: Error) -> String {
    let mut s = e.name().to_owned();
    let (a, b) = e.detail();
    for d in [a, b].into_iter().flatten() {
        s.push('.');
        s.push_str(d);
    }
    s
}

fn verdict<T>(r: &Result<T, Error>) -> String {
    match r {
        Ok(_) => "ok".to_owned(),
        Err(e) => error_name(*e),
    }
}

fn judge(expected: &str, got: &str) -> Option<String> {
    let ok = expected == got || (expected == "refuse" && got != "ok");
    (!ok).then(|| format!("expected {expected}, got {got}"))
}

fn encode_tag(t: Tag) -> Vec<u8> {
    let class = match t.class {
        Class::Universal => 0,
        Class::Application => 0x40,
        Class::ContextSpecific => 0x80,
        Class::Private => 0xc0,
    };
    let first = class | if t.constructed { 0x20 } else { 0 };
    if t.number < 31 {
        return vec![first | u8::try_from(t.number).unwrap()];
    }
    let mut digits = Vec::new();
    let mut n = t.number;
    loop {
        digits.push(u8::try_from(n % 128).unwrap());
        n /= 128;
        if n == 0 {
            break;
        }
    }
    let last = digits.len() - 1;
    let mut out = vec![first | 31];
    out.extend(
        digits
            .iter()
            .rev()
            .enumerate()
            .map(|(i, d)| if i < last { d | 0x80 } else { *d }),
    );
    out
}

fn encode_tlv(t: Tag, c: &[u8]) -> Vec<u8> {
    let mut out = encode_tag(t);
    if c.len() < 128 {
        out.push(u8::try_from(c.len()).unwrap());
    } else {
        let len = c.len().to_be_bytes();
        let skip = len.iter().take_while(|&&b| b == 0).count();
        out.push(0x80 | u8::try_from(len.len() - skip).unwrap());
        out.extend(&len[skip..]);
    }
    out.extend(c);
    out
}

fn subidentifier(v: u128) -> Vec<u8> {
    let mut digits = Vec::new();
    let mut n = v;
    loop {
        digits.push(u8::try_from(n % 128).unwrap());
        n /= 128;
        if n == 0 {
            break;
        }
    }
    let last = digits.len() - 1;
    digits
        .iter()
        .rev()
        .enumerate()
        .map(|(i, d)| if i < last { d | 0x80 } else { *d })
        .collect()
}

fn two_digits(v: u16) -> [u8; 2] {
    [
        b'0' + u8::try_from(v / 10 % 10).unwrap(),
        b'0' + u8::try_from(v % 10).unwrap(),
    ]
}

fn time_tail(t: DateTime) -> Vec<u8> {
    let mut out = Vec::new();
    for v in [t.month, t.day, t.hour, t.minute, t.second] {
        out.extend(two_digits(u16::from(v)));
    }
    out.push(b'Z');
    out
}

fn encode_string(n: u32, contents: &[u8]) -> Vec<u8> {
    let mut cps = Vec::new();
    let mut pos = 0;
    while pos < contents.len() {
        let (cp, len) = der::code_point_at(n, contents, pos).expect("checked string");
        cps.push(cp);
        pos += len;
    }
    let mut out = Vec::new();
    for cp in cps {
        match n {
            12 => out.extend(char::from_u32(cp).unwrap().to_string().as_bytes()),
            28 => out.extend(cp.to_be_bytes()),
            30 => out.extend(u16::try_from(cp).unwrap().to_be_bytes()),
            _ => out.push(u8::try_from(cp).unwrap()),
        }
    }
    out
}

fn encode_primitive(tag: Tag, v: Primitive<'_>) -> Vec<u8> {
    let contents = match v {
        Primitive::Boolean(b) => vec![if b { 0xff } else { 0 }],
        Primitive::Integer(c) | Primitive::OctetString(c) | Primitive::Other(c) => c.to_vec(),
        Primitive::BitString(BitString { unused, bytes }) => {
            let mut c = vec![unused];
            c.extend(bytes);
            c
        }
        Primitive::Null => Vec::new(),
        Primitive::Oid(c) | Primitive::RelativeOid(c) => {
            let mut out = Vec::new();
            let mut pos = 0;
            while pos < c.len() {
                let (v, next) = der::subidentifier_at(c, pos).unwrap();
                out.extend(subidentifier(v));
                pos = next;
            }
            out
        }
        Primitive::UtcTime(t) => {
            let mut out = two_digits(t.year % 100).to_vec();
            out.extend(time_tail(t));
            out
        }
        Primitive::GeneralizedTime(t) => {
            let mut out = two_digits(t.year / 100).to_vec();
            out.extend(two_digits(t.year % 100));
            out.extend(time_tail(t));
            out
        }
        Primitive::String(n, c) => encode_string(n, c),
    };
    encode_tlv(tag, &contents)
}

struct Encoder {
    stack: Vec<(Tag, Vec<u8>)>,
    out: Vec<u8>,
}

impl Encoder {
    fn emit(&mut self, b: Vec<u8>) {
        match self.stack.last_mut() {
            Some((_, c)) => c.extend(b),
            None => self.out.extend(b),
        }
    }
}

impl Visitor for Encoder {
    fn primitive(&mut self, tag: Tag, value: Primitive<'_>) {
        let b = encode_primitive(tag, value);
        self.emit(b);
    }

    fn open(&mut self, tag: Tag) {
        self.stack.push((tag, Vec::new()));
    }

    fn close(&mut self) {
        let (tag, c) = self.stack.pop().expect("balanced");
        let b = encode_tlv(tag, &c);
        self.emit(b);
    }
}

fn eval_der(fs: &Fields<'_>) -> String {
    let b = fs.hex("in");
    let mut enc = Encoder {
        stack: Vec::new(),
        out: Vec::new(),
    };
    match generic::decode_with(&b, &mut enc) {
        Ok(()) if enc.out == b => "ok".to_owned(),
        Ok(()) => format!("re-encoded as {}", to_hex(&enc.out)),
        Err(e) => error_name(Error::Der(e)),
    }
}

fn parse_all<'a, T>(
    b: &'a [u8],
    f: impl FnOnce(&mut Reader<'a>) -> Result<T, Error>,
) -> Result<T, Error> {
    let mut r = Reader::new(b);
    let v = f(&mut r)?;
    r.finish()?;
    Ok(v)
}

fn decode_anchor(b: &[u8]) -> Result<TrustAnchor<'_>, Error> {
    TrustAnchor::from_certificate(&Certificate::decode(b)?)
}

fn eval_sig(fs: &Fields<'_>) -> String {
    let (s, a, d, g) = (fs.hex("spki"), fs.hex("alg"), fs.hex("data"), fs.hex("sig"));
    verdict(&(|| {
        let key = PublicKey::decode(&parse_all(&s, cert::spki)?)?;
        let alg = parse_all(&a, cert::algorithm_identifier)?;
        let sig = parse_all(&g, reader::bit_string)?;
        signature::verify_signature(&VERIFIER, &key, &alg, &d, &sig)
    })())
}

fn eval_self_signed(fs: &Fields<'_>) -> String {
    let b = fs.hex("in");
    verdict(&(|| {
        let c = Certificate::decode(&b)?;
        let key = PublicKey::decode(&c.tbs.spki)?;
        signature::verify_signature(
            &VERIFIER,
            &key,
            &c.signature_algorithm,
            c.tbs.encoding,
            &c.signature_value,
        )
    })())
}

fn eval_path(fs: &Fields<'_>) -> String {
    let time = parse_time(fs.str("time"));
    let anchor = fs.hex("anchor");
    let certs = hex_list(fs.str("certs"));
    verdict(&(|| {
        let a = decode_anchor(&anchor)?;
        let parsed = certs
            .iter()
            .map(|c| Parsed::decode(c))
            .collect::<Result<Vec<_>, _>>()?;
        let path: Vec<usize> = (0..parsed.len()).collect();
        path::validate_path(&VERIFIER, &a, &parsed, &path, time)
    })())
}

struct MtcConfig {
    ca: Vec<u8>,
    cosigners: Vec<(Vec<u8>, Vec<u8>, Vec<u8>)>,
    required: Option<Vec<Vec<u8>>>,
    quorum: Option<usize>,
    quorum_of: Option<Vec<Vec<u8>>>,
    subtrees: Vec<TrustedSubtree>,
    revoked: Vec<(u128, u128)>,
}

fn items<'a>(fs: &Fields<'a>, k: &str) -> Vec<&'a str> {
    match fs.get(k) {
        None | Some("-") => Vec::new(),
        Some(v) => v.split(',').collect(),
    }
}

fn ids(s: &str) -> Vec<Vec<u8>> {
    if s == "-" {
        Vec::new()
    } else {
        s.split('+').map(hex).collect()
    }
}

fn parse_mtc(fs: &Fields<'_>) -> Option<MtcConfig> {
    let ca = hex(fs.get("mtc")?);
    let cosigners = items(fs, "cosigners")
        .iter()
        .map(|c| {
            let p: Vec<&str> = c.split(':').collect();
            assert_eq!(p.len(), 3, "bad cosigner");
            (hex(p[0]), hex(p[1]), hex(p[2]))
        })
        .collect();
    let subtrees = items(fs, "subtrees")
        .iter()
        .map(|c| {
            let p: Vec<&str> = c.split(':').collect();
            assert_eq!(p.len(), 4, "bad subtree");
            let h = hex(p[3]);
            TrustedSubtree {
                log_number: p[0].parse().unwrap(),
                start: p[1].parse().unwrap(),
                end: p[2].parse().unwrap(),
                hash: h.try_into().expect("a 32-octet subtree hash"),
            }
        })
        .collect();
    let revoked = items(fs, "revoked")
        .iter()
        .map(|c| {
            let (lo, hi) = c.split_once(':').expect("lo:hi");
            (lo.parse().unwrap(), hi.parse().unwrap())
        })
        .collect();
    Some(MtcConfig {
        ca,
        cosigners,
        required: fs.get("required").map(ids),
        quorum: fs.get("quorum").map(|q| q.parse().unwrap()),
        quorum_of: fs.get("quorumof").map(ids),
        subtrees,
        revoked,
    })
}

fn eval_server(fs: &Fields<'_>) -> String {
    let time = parse_time(fs.str("time"));
    let ee = fs.hex("ee");
    let inter = hex_list(fs.get("inter").unwrap_or("-"));
    let anchors = hex_list(fs.get("anchors").unwrap_or("-"));
    let reference = match (fs.get("dns"), fs.get("ip")) {
        (Some(d), None) => (true, hex(d)),
        (None, Some(i)) => (false, hex(i)),
        _ => panic!("one of dns and ip"),
    };
    let reference = if reference.0 {
        ReferenceId::Dns(&reference.1)
    } else {
        ReferenceId::Ip(&reference.1)
    };
    let m = parse_mtc(fs);
    let applied = fs.get("applied").map(hex);
    let inter_refs: Vec<&[u8]> = inter.iter().map(Vec::as_slice).collect();
    verdict(&(|| {
        let applied = applied
            .as_deref()
            .map(NameConstraints::decode)
            .transpose()?;
        let mut tas = anchors
            .iter()
            .map(|a| {
                let anchor = decode_anchor(a)?;
                Ok(match applied {
                    Some(nc) => anchor.with_applied_constraints(nc),
                    None => anchor,
                })
            })
            .collect::<Result<Vec<_>, Error>>()?;
        let required: Option<Vec<&[u8]>>;
        let quorum_of: Vec<&[u8]>;
        let extra: Vec<Cosigner<'_>>;
        let ca: MtcCa<'_>;
        if let Some(m) = &m {
            let mut c = MtcCa::from_certificate(&Certificate::decode(&m.ca)?)?;
            extra = m
                .cosigners
                .iter()
                .map(|(i, s, a)| {
                    Ok(Cosigner {
                        id: i,
                        key: parse_all(s, cert::spki)?,
                        algorithm: parse_all(a, cert::algorithm_identifier)?,
                    })
                })
                .collect::<Result<_, Error>>()?;
            required = m
                .required
                .as_ref()
                .map(|r| r.iter().map(Vec::as_slice).collect());
            quorum_of = m.quorum_of.iter().flatten().map(Vec::as_slice).collect();
            c.cosigners = &extra;
            c.policy = CosignerPolicy {
                required: required.as_deref(),
                quorum: m.quorum.unwrap_or(0),
                quorum_of: &quorum_of,
            };
            c.trusted_subtrees = &m.subtrees;
            c.revoked = &m.revoked;
            ca = c;
            tas.push(TrustAnchor::from_mtc_ca(&ca));
        }
        path::verify_server(&VERIFIER, &tas, &ee, &inter_refs, time, reference)
    })())
}

fn eval_dns_ref(fs: &Fields<'_>) -> String {
    let (p, r) = (fs.hex("presented"), fs.hex("reference"));
    match names::reference_dns_name(&r) {
        None => "malformed".to_owned(),
        Some(r) if !names::valid_presented_dns(&p) => if names::dns_matches(&p, r) {
            "invalid presented name matched"
        } else {
            "malformed"
        }
        .to_owned(),
        Some(r) => names::dns_matches(&p, r).to_string(),
    }
}

fn eval_dns_constraint(fs: &Fields<'_>) -> String {
    let permitted = match fs.str("role") {
        "permitted" => true,
        "excluded" => false,
        r => panic!("bad role {r}"),
    };
    let (n, b) = (fs.hex("name"), fs.hex("base"));
    match path::within(permitted, &GeneralName::Dns(&n), &GeneralName::Dns(&b)) {
        Err(Error::DnsConstraintMalformed) => "malformed".to_owned(),
        Err(e) => error_name(e),
        Ok(None) => "unsupported".to_owned(),
        Ok(Some(v)) if !names::valid_presented_dns(&n) => {
            let conservative = v != permitted;
            String::from(if conservative {
                "malformed"
            } else {
                "invalid name not refused"
            })
        }
        Ok(Some(v)) => v.to_string(),
    }
}

fn eval_ip_constraint(fs: &Fields<'_>) -> String {
    let (a, b) = (fs.hex("addr"), fs.hex("base"));
    let subtree = encode_tlv(der::SEQUENCE, &encode_tlv(Tag::context(7), &b));
    match parse_all(&subtree, extensions::general_subtree) {
        Err(Error::IpMask | Error::IpAddressLength) => "malformed".to_owned(),
        Err(e) => error_name(e),
        Ok(GeneralName::Ip(base)) => names::ip_within(&a, base).to_string(),
        Ok(_) => "not an iPAddress".to_owned(),
    }
}

fn sha256(parts: &[&[u8]]) -> Hash {
    let mut h = sha2_hmac::Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize()
}

fn split_point(n: u64) -> u64 {
    1 << (n - 1).ilog2()
}

struct Nodes(Vec<Vec<Hash>>);

impl Nodes {
    fn new(max: u64) -> Self {
        let max = usize::try_from(max).unwrap();
        let mut t: Vec<Vec<Hash>> = (0..=max).map(|a| vec![[0; 32]; max + 1 - a]).collect();
        for len in 0..=max {
            for a in 0..=max - len {
                t[a][len] = match len {
                    0 => sha256(&[]),
                    1 => sha256(&[&[0], &[u8::try_from(a).unwrap()]]),
                    _ => {
                        let k = usize::try_from(split_point(len as u64)).unwrap();
                        sha256(&[&[1], &t[a][k], &t[a + k][len - k]])
                    }
                };
            }
        }
        Self(t)
    }

    fn node(&self, a: u64, b: u64) -> Hash {
        self.0[usize::try_from(a).unwrap()][usize::try_from(b - a).unwrap()]
    }
}

fn inclusion_path(nodes: &Nodes, index: u64, lo: u64, hi: u64, out: &mut Vec<Hash>) {
    if hi <= lo + 1 {
        return;
    }
    let mid = lo + split_point(hi - lo);
    if index < mid {
        inclusion_path(nodes, index, lo, mid, out);
        out.push(nodes.node(mid, hi));
    } else {
        inclusion_path(nodes, index, mid, hi, out);
        out.push(nodes.node(lo, mid));
    }
}

fn subtree_subproof(
    t: &Nodes,
    start: u64,
    end: u64,
    lo: u64,
    hi: u64,
    b: bool,
    out: &mut Vec<Hash>,
) {
    let n = hi - lo;
    if start == 0 && end == n {
        if !b {
            out.push(t.node(lo, hi));
        }
        return;
    }
    let k = split_point(n);
    if end <= k {
        subtree_subproof(t, start, end, lo, lo + k, b, out);
        out.push(t.node(lo + k, hi));
    } else if k <= start {
        subtree_subproof(t, start - k, end - k, lo + k, hi, b, out);
        out.push(t.node(lo, lo + k));
    } else {
        subtree_subproof(t, 0, end - k, lo + k, hi, false, out);
        out.push(t.node(lo, lo + k));
    }
}

fn flat(proof: &[Hash]) -> Vec<u8> {
    proof.concat()
}

fn mangled(proof: &[Hash]) -> Vec<Vec<u8>> {
    let f = flat(proof);
    let mut out = Vec::new();
    if !f.is_empty() {
        out.push(f[..f.len() - 1].to_vec());
        out.push(f[..f.len() - HASH_SIZE].to_vec());
    }
    let mut a = f.clone();
    a.push(0x42);
    out.push(a);
    let mut b = f;
    b.extend([0x42; HASH_SIZE]);
    out.push(b);
    out.into_iter()
        .filter(|m| m.len() % HASH_SIZE == 0)
        .collect()
}

fn flip(h: &Hash) -> Hash {
    let mut f = *h;
    f[0] ^= 1;
    f
}

fn hex_line(s: String, proof: &[Hash]) -> String {
    proof
        .iter()
        .fold(s, |acc, p| format!("{acc} {}", to_hex(p)))
}

fn inclusion_case(
    t: &Nodes,
    start: u64,
    end: u64,
    index: u64,
    failures: &mut Vec<String>,
) -> String {
    let mut proof = Vec::new();
    inclusion_path(t, index, start, end, &mut proof);
    let entry = sha256(&[&[0], &[u8::try_from(index).unwrap()]]);
    for m in mangled(&proof) {
        if mtc::evaluate_inclusion_proof(start, end, index, &entry, &m).is_some() {
            failures.push(format!(
                "mangled inclusion proof for {index} [{start}, {end}) evaluated"
            ));
        }
    }
    if mtc::evaluate_inclusion_proof(start, end, index, &entry, &flat(&proof))
        != Some(t.node(start, end))
    {
        failures.push(format!(
            "inclusion proof for {index} [{start}, {end}) did not evaluate"
        ));
    }
    hex_line(format!("{index} [{start}, {end})"), &proof) + "\n"
}

fn consistency_case(t: &Nodes, n: u64, start: u64, end: u64, failures: &mut Vec<String>) -> String {
    let mut proof = Vec::new();
    if start != end {
        subtree_subproof(t, start, end, 0, n, true, &mut proof);
    }
    let (sub, root) = (t.node(start, end), t.node(0, n));
    let check =
        |p: &[u8], s: &Hash, r: &Hash| mtc::verify_consistency_proof(n, start, end, p, s, r);
    let tag = format!("[{start}, {end}) {n}");
    for m in mangled(&proof) {
        if check(&m, &sub, &root) {
            failures.push(format!("{tag}: mangled proof verified"));
        }
    }
    let p = flat(&proof);
    if check(&p, &flip(&sub), &root) {
        failures.push(format!("{tag}: flipped subtree hash verified"));
    }
    if start < end && check(&p, &sub, &flip(&root)) {
        failures.push(format!("{tag}: flipped tree hash verified"));
    }
    if !check(&p, &sub, &root) {
        failures.push(format!("{tag}: proof did not verify"));
    }
    hex_line(tag, &proof) + "\n"
}

fn eval_accumulated(fs: &Fields<'_>) -> (String, Vec<String>) {
    let which = fs.str("which");
    let max = fs.nat("max");
    let t = Nodes::new(max);
    let subtrees: Vec<(u64, u64)> = (0..=max)
        .flat_map(|end| (0..=end).map(move |start| (start, end)))
        .filter(|&(s, e)| mtc::valid_subtree(s, e))
        .collect();
    let mut failures = Vec::new();
    let mut h = sha2_hmac::Sha256::new();
    let mut line = |l: String| h.update(l.as_bytes());
    match which {
        "hashes" => {
            for &(s, e) in &subtrees {
                line(format!("[{s}, {e}) {}\n", to_hex(&t.node(s, e))));
            }
        }
        "inclusion" => {
            for &(s, e) in &subtrees {
                for i in s..e {
                    line(inclusion_case(&t, s, e, i, &mut failures));
                }
            }
        }
        "consistency" => {
            for n in 0..=max {
                for &(s, e) in subtrees.iter().filter(|&&(_, e)| e <= n) {
                    line(consistency_case(&t, n, s, e, &mut failures));
                }
            }
        }
        "covering" => {
            for end in 0..=max {
                for start in 0..=end {
                    let ((ls, le), (rs, re)) = mtc::covering_subtrees(start, end);
                    line(format!("[{ls}, {le}) [{rs}, {re})\n"));
                }
            }
        }
        w => panic!("unknown accumulated vector {w}"),
    }
    (to_hex(&h.finalize()), failures)
}

fn eval_line(line: &str) -> Option<(String, Option<String>)> {
    let line = line.trim();
    if line.is_empty() || line.starts_with('#') {
        return None;
    }
    let mut words = line.split_whitespace();
    let kind = words.next()?;
    let fs = Fields(
        words
            .map(|w| w.split_once('=').expect("key=value"))
            .collect(),
    );
    let simple = |f: &dyn Fn(&[u8]) -> Result<(), Error>| verdict(&f(&fs.hex("in")));
    let (got, expected) = match kind {
        "der" => (eval_der(&fs), fs.str("result").to_owned()),
        "cert" => (
            simple(&|b| Parsed::decode(b).map(|_| ())),
            fs.str("result").to_owned(),
        ),
        "anchor" => (
            simple(&|b| decode_anchor(b).map(|_| ())),
            fs.str("result").to_owned(),
        ),
        "spki" => (
            simple(&|b| PublicKey::decode(&parse_all(b, cert::spki)?).map(|_| ())),
            fs.str("result").to_owned(),
        ),
        "sig" => (eval_sig(&fs), fs.str("result").to_owned()),
        "selfsigned" => (eval_self_signed(&fs), fs.str("result").to_owned()),
        "path" => (eval_path(&fs), fs.str("result").to_owned()),
        "server" => (eval_server(&fs), fs.str("result").to_owned()),
        "dnsref" => (eval_dns_ref(&fs), fs.str("result").to_owned()),
        "dnsconstraint" => (eval_dns_constraint(&fs), fs.str("result").to_owned()),
        "ipconstraint" => (eval_ip_constraint(&fs), fs.str("result").to_owned()),
        "mtcvalid" => (
            mtc::valid_subtree(fs.nat("start"), fs.nat("end")).to_string(),
            fs.str("result").to_owned(),
        ),
        "mtccover" => {
            let ((ls, le), (rs, re)) = mtc::covering_subtrees(fs.nat("start"), fs.nat("end"));
            (
                format!("{ls}:{le} {rs}:{re}"),
                format!("{} {}", fs.str("left"), fs.str("right")),
            )
        }
        "mtcaccumulated" => {
            let (got, failures) = eval_accumulated(&fs);
            let mut f = judge(fs.str("digest"), &got);
            if let Some(first) = failures.first() {
                f = Some(format!("{} checks failed, first: {first}", failures.len()));
            }
            return Some((kind.to_owned(), f));
        }
        k => panic!("unknown kind {k}"),
    };
    Some((kind.to_owned(), judge(&expected, &got)))
}

#[test]
fn every_vector_file() {
    let dir = vectors_dir();
    let only: Vec<String> = std::env::var("X509_KAT_ONLY")
        .map(|s| s.split(',').map(str::to_owned).collect())
        .unwrap_or_default();
    let mut report = Vec::new();
    let mut failed = false;
    for (file, expected) in SUITES {
        if !only.is_empty() && !only.iter().any(|o| file.starts_with(o.as_str())) {
            continue;
        }
        let text =
            std::fs::read_to_string(dir.join(file)).unwrap_or_else(|e| panic!("{file}: {e}"));
        let mut cases = 0;
        let mut failures = Vec::new();
        let trace = std::env::var_os("X509_KAT_TRACE").is_some();
        for (i, line) in text.lines().enumerate() {
            if trace {
                eprintln!("{file}:{}", i + 1);
            }
            if let Some((kind, f)) = eval_line(line) {
                cases += 1;
                if let Some(f) = f {
                    failures.push(format!("{file}:{}: {kind}: {f}", i + 1));
                }
            }
        }
        let ok = failures.is_empty() && cases == expected;
        failed |= !ok;
        report.push(format!(
            "{} {file}: {cases} cases (source holds {expected}), {} failures",
            if ok { "PASS" } else { "FAIL" },
            failures.len()
        ));
        report.extend(failures.into_iter().take(40).map(|f| format!("  {f}")));
    }
    println!("{}", report.join("\n"));
    assert!(!failed, "{}", report.join("\n"));
}

const LIMBO: [(&str, usize, usize); 2] = [("vectors-official", 79, 13), ("vectors-full", 9661, 24)];

fn limbo_scope() -> Vec<(String, String)> {
    let path = vectors_dir().join("../X509OfficialVectors.lean");
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let start = text.find("def scopeList").expect("scopeList");
    let end = start + text[start..].find("\n\n").expect("the end of scopeList");
    let list: Vec<(String, String)> = text[start..end]
        .split('(')
        .skip(1)
        .filter_map(|item| {
            let mut quoted = item.split('"').skip(1).step_by(2);
            Some((quoted.next()?.to_owned(), quoted.next()?.to_owned()))
        })
        .collect();
    assert_eq!(list.len(), 37, "scopeList: {list:?}");
    list
}

const LIMBO_DOS: [&str; 7] = [
    "pathological::nc-dos-1",
    "pathological::nc-dos-2",
    "pathological::nc-dos-3",
    "pathological::pathological-chain-distinct-subject-distinct-key",
    "pathological::pathological-chain-same-subject-distinct-key",
    "pathological::pathological-chain-distinct-subject-same-key",
    "pathological::pathological-chain-same-subject-same-key",
];

fn limbo_id(line: &str) -> &str {
    line.split_whitespace()
        .find_map(|f| f.strip_prefix("id="))
        .unwrap_or("?")
}

#[test]
fn limbo() {
    let scope = limbo_scope();
    let full = std::env::var_os("X509_KAT_LIMBO_FULL").is_some();
    let mut report = Vec::new();
    let mut failed = false;
    for (dir, expected_cases, expected_listed) in LIMBO {
        if dir == "vectors-full" && !full {
            continue;
        }
        let path = vectors_dir().join("..").join(dir).join("limbo-server.txt");
        let text =
            std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let (mut cases, mut listed) = (0, 0);
        let mut failures = Vec::new();
        for (i, line) in text.lines().enumerate() {
            let Some((_, failure)) = eval_line(line) else {
                continue;
            };
            cases += 1;
            let id = limbo_id(line);
            let at = format!("{dir}/limbo-server.txt:{} {id}", i + 1);
            if LIMBO_DOS.contains(&id) {
                failures.push(format!(
                    "{at}: a denial-of-service case, run by denial_of_service"
                ));
            }
            match (scope.iter().find(|(s, _)| s == id), failure) {
                (Some((_, class)), Some(f)) => {
                    listed += 1;
                    report.push(format!("  scope {class} {at}: {f}"));
                }
                (Some((_, class)), None) => {
                    failures.push(format!(
                        "{at}: listed in scopeList ({class}) but matches limbo"
                    ));
                }
                (None, Some(f)) => failures.push(format!("{at}: {f}")),
                (None, None) => {}
            }
        }
        let ok = failures.is_empty() && cases == expected_cases && listed == expected_listed;
        failed |= !ok;
        report.push(format!(
            "{} {dir}: {cases} cases (expected {expected_cases}), {listed} scope mismatches \
             (expected {expected_listed}), {} failures",
            if ok { "PASS" } else { "FAIL" },
            failures.len()
        ));
        report.extend(failures.into_iter().take(40).map(|f| format!("  {f}")));
    }
    println!("{}", report.join("\n"));
    assert!(!failed, "{}", report.join("\n"));
}

const MAX_DOS_MILLIS: u128 = 1_000;

#[test]
fn denial_of_service() {
    let path = Path::new(LIBRARY).join("crates/x509-verify/tests/limbo/dos.txt");
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let mut cases = 0;
    let mut report = Vec::new();
    let mut failed = false;
    for line in text.lines() {
        #[expect(clippy::disallowed_methods, reason = "the test bounds the time")]
        let started = std::time::Instant::now();
        let Some((_, failure)) = eval_line(line) else {
            continue;
        };
        let millis = started.elapsed().as_millis();
        cases += 1;
        let id = limbo_id(line);
        assert!(
            LIMBO_DOS.contains(&id),
            "{id}: not a listed denial-of-service case"
        );
        let slow = millis > MAX_DOS_MILLIS;
        failed |= failure.is_some() || slow;
        report.push(format!(
            "{id}: {millis} ms, {}",
            failure.as_deref().unwrap_or("verdict ok")
        ));
    }
    println!("{}", report.join("\n"));
    assert!(
        !failed && cases == 7,
        "{cases} cases:\n{}",
        report.join("\n")
    );
}
