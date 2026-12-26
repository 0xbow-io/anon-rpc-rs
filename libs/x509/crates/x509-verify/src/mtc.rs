use sha2_hmac::Sha256;

use crate::cert::{
    AlgorithmIdentifier, Certificate, Name, Spki, TbsCertificate, algorithm_identifier,
};
use crate::der::{self, BitString};
use crate::error::Error;
use crate::reader::{Element, Elements, Reader, integer};
use crate::scan::{Test, count, position};
use crate::signature::{PublicKey, Verifier, verify_signature};

pub const HASH_SIZE: usize = 32;
pub type Hash = [u8; HASH_SIZE];

pub const ID_ALG_MTC_PROOF: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x06, 0x43];
pub const ID_PE_MTC_CA_SHA256: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x01, 0x26];
pub const ID_RDNA_TRUST_ANCHOR_ID: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x19, 0x03];
pub const MAX_TRUST_ANCHOR_ID_OCTETS: usize = 32;
pub const MAX_LOG_ENTRY_OCTETS: usize = 65535;

fn node(a: &[u8], b: &[u8]) -> Hash {
    let mut h = Sha256::new();
    h.update(&[0x01]);
    h.update(a);
    h.update(b);
    h.finalize()
}

pub const fn bit_ceil(n: u64) -> Option<u64> {
    n.checked_next_power_of_two()
}

pub const fn bit_width(n: u64) -> u32 {
    u64::BITS - n.leading_zeros()
}

pub const fn valid_subtree(start: u64, end: u64) -> bool {
    if start > end {
        return false;
    }
    match bit_ceil(end - start) {
        Some(c) => start.is_multiple_of(c),
        None => start == 0,
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `evaluate_inclusion_proof_spec` proves every index in range"
)]
pub fn evaluate_inclusion_proof(
    start: u64,
    end: u64,
    index: u64,
    entry_hash: &Hash,
    proof: &[u8],
) -> Option<Hash> {
    if !valid_subtree(start, end) || index < start || end <= index {
        return None;
    }
    if !proof.len().is_multiple_of(HASH_SIZE) {
        return None;
    }
    let mut f = index - start;
    let mut s = end - start - 1;
    let mut r = *entry_hash;
    let mut pos = 0;
    // Bound: one pass per proof hash.
    while pos < proof.len() {
        let p = &proof[pos..pos + HASH_SIZE];
        if s == 0 {
            return None;
        }
        if f & 1 == 1 || f == s {
            r = node(p, &r);
            (f, s) = shift_until_odd(f, s);
        } else {
            r = node(&r, p);
        }
        f >>= 1;
        s >>= 1;
        pos += HASH_SIZE;
    }
    if s == 0 { Some(r) } else { None }
}

fn shift_until_odd(mut f: u64, mut s: u64) -> (u64, u64) {
    let mut i = 0;
    // Bound: `f` is nonzero where the step runs, so it has a set bit within 64 shifts.
    while i < u64::BITS {
        if f & 1 == 1 {
            break;
        }
        f >>= 1;
        s >>= 1;
        i += 1;
    }
    (f, s)
}

fn align(until_equal_only: bool, mut f: u64, mut s: u64, mut t: u64) -> (u64, u64, u64) {
    let mut i = 0;
    // Bound: `f` and `s` are equal after at most 64 shifts.
    while i <= u64::BITS {
        if f == s || (!until_equal_only && s & 1 == 0) {
            break;
        }
        f >>= 1;
        s >>= 1;
        t >>= 1;
        i += 1;
    }
    (f, s, t)
}

fn shift_until_s_odd(mut f: u64, mut s: u64, mut t: u64) -> (u64, u64, u64) {
    let mut i = 0;
    // Bound: `s` is nonzero where the step runs, so it has a set bit within 64 shifts.
    while i < u64::BITS {
        if s & 1 == 1 {
            break;
        }
        f >>= 1;
        s >>= 1;
        t >>= 1;
        i += 1;
    }
    (f, s, t)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `verify_consistency_proof_spec` proves every index in range"
)]
fn hash_at(proof: &[u8], pos: usize) -> Hash {
    let mut h = [0; HASH_SIZE];
    h.copy_from_slice(&proof[pos..pos + HASH_SIZE]);
    h
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `verify_consistency_proof_spec` proves every index in range"
)]
pub fn verify_consistency_proof(
    n: u64,
    start: u64,
    end: u64,
    proof: &[u8],
    node_hash: &Hash,
    root_hash: &Hash,
) -> bool {
    if !valid_subtree(start, end) || n < end || !proof.len().is_multiple_of(HASH_SIZE) {
        return false;
    }
    if start == end {
        return proof.is_empty() && *node_hash == Sha256::new().finalize();
    }
    let (mut f, mut s, mut t) = align(end == n, start, end - 1, n - 1);
    let mut pos = 0;
    let mut fr = *node_hash;
    if f != s {
        if proof.is_empty() {
            return false;
        }
        fr = hash_at(proof, 0);
        pos = HASH_SIZE;
    }
    let mut sr = fr;
    // Bound: one pass per proof hash.
    while pos < proof.len() {
        let hash = &proof[pos..pos + HASH_SIZE];
        if t == 0 {
            return false;
        }
        if s & 1 == 1 || s == t {
            if f < s {
                fr = node(hash, &fr);
            }
            sr = node(hash, &sr);
            (f, s, t) = shift_until_s_odd(f, s, t);
        } else {
            sr = node(&sr, hash);
        }
        f >>= 1;
        s >>= 1;
        t >>= 1;
        pos += HASH_SIZE;
    }
    t == 0 && fr == *node_hash && sr == *root_hash
}

pub const fn covering_subtrees(start: u64, end: u64) -> ((u64, u64), (u64, u64)) {
    if end.saturating_sub(start) <= 1 {
        return ((start, end), (end, end));
    }
    let last = end - 1;
    let split = bit_width(start ^ last) - 1;
    let mask = (1u64 << split) - 1;
    let mid = last & !mask;
    let left_split = bit_width(mask - (start & mask));
    let left_start = start & !((1u64 << left_split) - 1);
    ((left_start, mid), (mid, end))
}

fn valid_trust_anchor_id(id: &[u8]) -> bool {
    id.len() <= MAX_TRUST_ANCHOR_ID_OCTETS && der::check_relative_oid(id).is_ok()
}

pub fn ca_id_of_name<'a>(n: &Name<'a>) -> Option<&'a [u8]> {
    let rdn = only_element(n.rdns)?;
    let atv = only_element(rdn.contents)?;
    let mut fields = Elements::of(atv.contents);
    let kind = fields.read()?;
    let value = fields.read()?;
    if kind.contents == ID_RDNA_TRUST_ANCHOR_ID && value.tag == der::RELATIVE_OID {
        Some(value.contents)
    } else {
        None
    }
}

fn only_element(list: &[u8]) -> Option<Element<'_>> {
    let mut elements = Elements::of(list);
    let e = elements.read()?;
    if elements.read().is_some() {
        return None;
    }
    Some(e)
}

struct Message {
    octets: [u8; MAX_COSIGNED_SUBTREE],
    len: usize,
}

impl Message {
    const fn new() -> Self {
        Self {
            octets: [0; MAX_COSIGNED_SUBTREE],
            len: 0,
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `push_spec` proves every index in range"
    )]
    fn push(&mut self, octet: u8) {
        self.octets[self.len] = octet;
        self.len += 1;
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `extend_spec` proves every index in range"
    )]
    fn extend(&mut self, octets: &[u8]) {
        let mut i = 0;
        // Bound: one step per octet.
        while i < octets.len() {
            self.push(octets[i]);
            i += 1;
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `decimal_spec` proves every index in range"
    )]
    fn decimal(&mut self, v: u128) {
        let mut digits = [0u8; MAX_DECIMAL_DIGITS];
        let mut rest = v;
        let mut start = MAX_DECIMAL_DIGITS;
        // Bound: a u128 has at most MAX_DECIMAL_DIGITS decimal digits.
        while start > 0 {
            start -= 1;
            digits[start] = b'0' + (rest % 10) as u8;
            rest /= 10;
            if rest == 0 {
                break;
            }
        }
        self.extend(&digits[start..]);
    }

    fn arcs(&mut self, id: &[u8]) {
        let mut pos = 0;
        // Bound: each arc takes at least one octet of `id`, at most MAX_TRUST_ANCHOR_ID_OCTETS.
        while pos < id.len() {
            let Ok((arc, next)) = der::subidentifier_at(id, pos) else {
                return;
            };
            if pos > 0 {
                self.push(b'.');
            }
            self.decimal(arc);
            pos = next;
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `origin_name_spec` proves every index in range"
    )]
    fn origin_name(&mut self, id: &[u8], log_number: Option<u64>) {
        let length_at = self.len;
        self.push(0);
        self.extend(ORIGIN_PREFIX);
        self.arcs(id);
        if let Some(n) = log_number {
            self.extend(b".0.");
            self.decimal(u128::from(n));
        }
        let len = self.len - length_at - 1;
        assert!(
            len <= 255,
            "a checked trust anchor ID's name fits a u8 length"
        );
        #[expect(
            clippy::cast_possible_truncation,
            reason = "the assertion bounds the length"
        )]
        let len = len as u8;
        self.octets[length_at] = len;
    }
}

const MAX_DECIMAL_DIGITS: usize = 39;

const ORIGIN_PREFIX: &[u8] = b"oid/1.3.6.1.4.1.";

const MAX_COSIGNED_SUBTREE: usize = 12 + 2 * 256 + 3 * 8 + HASH_SIZE;

fn cosigned_subtree(
    cosigner_id: &[u8],
    ca_id: &[u8],
    log_number: u64,
    start: u64,
    end: u64,
    subtree_hash: &Hash,
) -> Message {
    let mut m = Message::new();
    m.extend(b"subtree/v1\n\0");
    m.origin_name(cosigner_id, None);
    m.extend(&[0; 8]);
    m.origin_name(ca_id, Some(log_number));
    m.extend(&start.to_be_bytes());
    m.extend(&end.to_be_bytes());
    m.extend(subtree_hash);
    m
}

#[derive(Clone, Copy, Debug)]
struct Tls<'a> {
    input: &'a [u8],
    pos: usize,
}

impl<'a> Tls<'a> {
    const fn new(input: &'a [u8]) -> Self {
        Self { input, pos: 0 }
    }

    const fn is_empty(&self) -> bool {
        self.pos == self.input.len()
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `uint_spec` proves every index in range"
    )]
    fn uint(&mut self, n: usize) -> Option<u64> {
        if self.input.len() - self.pos < n {
            return None;
        }
        let mut v = 0;
        let mut i = 0;
        // Bound: `n` octets.
        while i < n {
            v = v << 8 | u64::from(self.input[self.pos + i]);
            i += 1;
        }
        self.pos += n;
        Some(v)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `vector_spec` proves every index in range"
    )]
    fn vector(&mut self, n: usize, lo: usize, hi: usize) -> Option<&'a [u8]> {
        let len = usize::try_from(self.uint(n)?).ok()?;
        if len < lo || len > hi || self.input.len() - self.pos < len {
            return None;
        }
        let start = self.pos;
        self.pos += len;
        Some(&self.input[start..self.pos])
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cosignature<'a> {
    pub cosigner_id: &'a [u8],
    pub signature: &'a [u8],
}

fn cosignature<'a>(t: &mut Tls<'a>) -> Option<Cosignature<'a>> {
    Some(Cosignature {
        cosigner_id: t.vector(1, 1, 255)?,
        signature: t.vector(2, 0, 65535)?,
    })
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `id_before_spec` proves every index in range"
)]
fn id_before(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return a.len() < b.len();
    }
    let mut i = 0;
    // Bound: one step per octet.
    while i < a.len() {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
    false
}

fn check_entry_extensions(ext: &[u8]) -> Option<()> {
    let mut items = Tls::new(ext);
    // Bound: each item consumes at least four octets of a 65535-octet list.
    while !items.is_empty() {
        items.uint(2)?;
        items.vector(2, 0, 65535)?;
    }
    Some(())
}

fn cosignature_at(signatures: &[u8], pos: usize) -> Option<(Cosignature<'_>, usize)> {
    let mut at = Tls {
        input: signatures,
        pos,
    };
    let c = cosignature(&mut at)?;
    Some((c, at.pos))
}

fn in_order(signatures: &[u8], previous: Option<usize>, id: &[u8]) -> bool {
    match previous {
        None => true,
        Some(pos) => match cosignature_at(signatures, pos) {
            Some((c, _)) => id_before(c.cosigner_id, id),
            None => false,
        },
    }
}

fn next_cosignature(signatures: &[u8], previous: Option<usize>, pos: usize) -> Option<usize> {
    let (c, next) = cosignature_at(signatures, pos)?;
    if in_order(signatures, previous, c.cosigner_id) {
        Some(next)
    } else {
        None
    }
}

fn check_cosignatures(signatures: &[u8]) -> Option<()> {
    let mut previous = None;
    let mut pos = 0;
    // Bound: each item consumes at least four octets.
    while pos < signatures.len() {
        let next = next_cosignature(signatures, previous, pos)?;
        previous = Some(pos);
        pos = next;
    }
    Some(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MtcProof<'a> {
    pub extensions: &'a [u8],
    pub start: u64,
    pub end: u64,
    pub inclusion_proof: &'a [u8],
    signatures: &'a [u8],
}

impl<'a> MtcProof<'a> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `mtc_proof_decode_spec` proves every index in range"
    )]
    pub fn decode(input: &'a [u8]) -> Option<Self> {
        let mut proof = Tls::new(input);
        let ext = proof.vector(2, 0, 65535)?;
        check_entry_extensions(ext)?;
        let start = proof.uint(6)?;
        let end = proof.uint(6)?;
        let inclusion_proof = proof.vector(2, 0, 65535)?;
        let signatures = proof.vector(3, 0, (1 << 24) - 1)?;
        if !proof.is_empty() {
            return None;
        }
        check_cosignatures(signatures)?;
        Some(Self {
            extensions: &input[..2 + ext.len()],
            start,
            end,
            inclusion_proof,
            signatures,
        })
    }

    pub fn signature_of(&self, id: &[u8]) -> Option<&'a [u8]> {
        let pos = cosignature_position(self.signatures, id)?;
        let (c, _) = cosignature_at(self.signatures, pos)?;
        Some(c.signature)
    }
}

fn cosignature_position(signatures: &[u8], id: &[u8]) -> Option<usize> {
    let mut sigs = Tls::new(signatures);
    // Bound: each item consumes at least four octets.
    while !sigs.is_empty() {
        let pos = sigs.pos;
        if cosignature(&mut sigs)?.cosigner_id == id {
            return Some(pos);
        }
    }
    None
}

#[derive(Clone, Copy, Debug)]
pub struct Cosigner<'a> {
    pub id: &'a [u8],
    pub key: Spki<'a>,
    pub algorithm: AlgorithmIdentifier<'a>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TrustedSubtree {
    pub log_number: u64,
    pub start: u64,
    pub end: u64,
    pub hash: Hash,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct CosignerPolicy<'a> {
    pub required: Option<&'a [&'a [u8]]>,
    pub quorum: usize,
    pub quorum_of: &'a [&'a [u8]],
}

#[derive(Clone, Copy, Debug)]
pub struct MtcCa<'a> {
    name: Name<'a>,
    ca_id: &'a [u8],
    ca_cosigner: Cosigner<'a>,
    min_serial: u64,
    max_serial: u64,
    pub cosigners: &'a [Cosigner<'a>],
    pub policy: CosignerPolicy<'a>,
    pub trusted_subtrees: &'a [TrustedSubtree],
    pub revoked: &'a [(u128, u128)],
}

impl<'a> MtcCa<'a> {
    pub fn from_certificate(ca: &Certificate<'a>) -> Result<Self, Error> {
        let t = &ca.tbs;
        let Some(ca_id) = ca_id_of_name(&t.subject) else {
            return Err(Error::MtcIssuer);
        };
        let Some(ext) = t.extensions.find(ID_PE_MTC_CA_SHA256)? else {
            return Err(Error::MtcIssuer);
        };
        if !ext.critical {
            return Err(Error::MtcIssuer);
        }
        let (algorithm, min, max) = ca_extension(ext.value)?;
        let min = logged_serial(min)?;
        let max = logged_serial(max)?;
        Ok(Self {
            name: t.subject,
            ca_id,
            ca_cosigner: Cosigner {
                id: ca_id,
                key: t.spki,
                algorithm,
            },
            min_serial: min,
            max_serial: max,
            cosigners: &[],
            policy: CosignerPolicy {
                required: None,
                quorum: 0,
                quorum_of: &[],
            },
            trusted_subtrees: &[],
            revoked: &[],
        })
    }

    pub const fn name(&self) -> Name<'a> {
        self.name
    }

    pub const fn ca_id(&self) -> &'a [u8] {
        self.ca_id
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `cosigner_spec` proves every index in range"
    )]
    fn cosigner(&self, id: &[u8]) -> Option<Cosigner<'a>> {
        if self.ca_cosigner.id == id {
            return Some(self.ca_cosigner);
        }
        let named = HasId {
            cosigners: self.cosigners,
            id,
        };
        let i = position(&named, self.cosigners.len())?;
        Some(self.cosigners[i])
    }

    fn revoked(&self, serial: u64) -> bool {
        serial < self.min_serial
            || serial > self.max_serial
            || in_ranges(self.revoked, u128::from(serial))
    }
}

type CaFields<'a> = (AlgorithmIdentifier<'a>, &'a [u8], &'a [u8]);

fn ca_fields(contents: &[u8]) -> Result<CaFields<'_>, Error> {
    let mut r = Reader::new(contents);
    let algorithm = algorithm_identifier(&mut r)?;
    let min = integer(&mut r)?;
    let max = integer(&mut r)?;
    r.finish()?;
    Ok((algorithm, min, max))
}

fn ca_extension(value: &[u8]) -> Result<CaFields<'_>, Error> {
    let mut r = Reader::new(value);
    let seq = r.element(der::SEQUENCE)?;
    let fields = ca_fields(seq.contents)?;
    r.finish()?;
    Ok(fields)
}

struct HasId<'s, 'a> {
    cosigners: &'s [Cosigner<'a>],
    id: &'s [u8],
}

impl Test for HasId<'_, '_> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `cosigner_spec` proves every index in range"
    )]
    fn at(&self, i: usize) -> bool {
        self.cosigners[i].id == self.id
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `in_ranges_spec` proves every index in range"
)]
fn in_ranges(ranges: &[(u128, u128)], v: u128) -> bool {
    let mut i = 0;
    // Bound: one pass over the configured ranges.
    while i < ranges.len() {
        let (low, high) = ranges[i];
        if low <= v && v < high {
            return true;
        }
        i += 1;
    }
    false
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `trusted_subtree_spec` proves every index in range"
)]
fn trusted_subtree(
    subtrees: &[TrustedSubtree],
    log_number: u64,
    start: u64,
    end: u64,
) -> Option<usize> {
    let mut i = 0;
    // Bound: one pass over the configured subtrees.
    while i < subtrees.len() {
        let s = &subtrees[i];
        if s.log_number == log_number && s.start == start && s.end == end {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn logged_serial(contents: &[u8]) -> Result<u64, Error> {
    match serial_number(contents) {
        Some(v) if v >= 1 << 48 => Ok(v),
        _ => Err(Error::MtcIssuer),
    }
}

fn serial_number(contents: &[u8]) -> Option<u64> {
    let v = der::integer_to_u128(contents)?;
    u64::try_from(v).ok()
}

const TBS_CERT_ENTRY: [u8; 2] = [0, 1];
const SPKI_HASH_HEADER: [u8; 2] = [0x04, 0x20];

fn entry_hash(t: &TbsCertificate<'_>, extensions: &[u8]) -> Result<Hash, Error> {
    let len = extensions.len()
        + TBS_CERT_ENTRY.len()
        + t.version_encoding.len()
        + t.issuer.encoding.len()
        + t.validity.encoding.len()
        + t.subject.encoding.len()
        + t.spki.algorithm.encoding.len()
        + SPKI_HASH_HEADER.len()
        + HASH_SIZE
        + t.after_spki.len();
    if len > MAX_LOG_ENTRY_OCTETS {
        return Err(Error::MtcEntryTooLarge);
    }
    let mut spki = Sha256::new();
    spki.update(t.spki.encoding);
    let mut h = Sha256::new();
    h.update(&[0x00]);
    h.update(extensions);
    h.update(&TBS_CERT_ENTRY);
    h.update(t.version_encoding);
    h.update(t.issuer.encoding);
    h.update(t.validity.encoding);
    h.update(t.subject.encoding);
    h.update(t.spki.algorithm.encoding);
    h.update(&SPKI_HASH_HEADER);
    h.update(&spki.finalize());
    h.update(t.after_spki);
    Ok(h.finalize())
}

struct CosignedBy<'s, 'a, V: Verifier + ?Sized> {
    verifier: &'s V,
    ca: &'s MtcCa<'a>,
    proof: &'s MtcProof<'s>,
    log_number: u64,
    expected: &'s Hash,
}

impl<V: Verifier + ?Sized> CosignedBy<'_, '_, V> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `cosigned_spec` proves every index in range"
    )]
    fn cosigned(&self, id: &[u8]) -> bool {
        let Some(octets) = self.proof.signature_of(id) else {
            return false;
        };
        let Some(co) = self.ca.cosigner(id) else {
            return false;
        };
        if !valid_trust_anchor_id(id) {
            return false;
        }
        let m = cosigned_subtree(
            id,
            self.ca.ca_id,
            self.log_number,
            self.proof.start,
            self.proof.end,
            self.expected,
        );
        let value = BitString {
            unused: 0,
            bytes: octets,
        };
        match PublicKey::decode(&co.key) {
            Ok(key) => {
                let message = &m.octets[..m.len];
                verify_signature(self.verifier, &key, &co.algorithm, message, &value).is_ok()
            }
            Err(_) => false,
        }
    }

    fn policy_satisfied(&self) -> bool {
        let policy = self.ca.policy;
        let required_ok = match policy.required {
            None => self.cosigned(self.ca.ca_id),
            Some(ids) => position(&Missing { subtree: self, ids }, ids.len()).is_none(),
        };
        if !required_ok {
            return false;
        }
        if policy.quorum == 0 {
            return true;
        }
        let ids = policy.quorum_of;
        count(&Cosigned { subtree: self, ids }, ids.len()) >= policy.quorum
    }
}

struct Cosigned<'s, 'a, V: Verifier + ?Sized> {
    subtree: &'s CosignedBy<'s, 'a, V>,
    ids: &'s [&'s [u8]],
}

impl<V: Verifier + ?Sized> Test for Cosigned<'_, '_, V> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `quorum_spec` proves every index in range"
    )]
    fn at(&self, i: usize) -> bool {
        self.subtree.cosigned(self.ids[i])
    }
}

struct Missing<'s, 'a, V: Verifier + ?Sized> {
    subtree: &'s CosignedBy<'s, 'a, V>,
    ids: &'s [&'s [u8]],
}

impl<V: Verifier + ?Sized> Test for Missing<'_, '_, V> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `policy_satisfied_spec` proves every index in range"
    )]
    fn at(&self, i: usize) -> bool {
        !self.subtree.cosigned(self.ids[i])
    }
}

fn log_position(ca: &MtcCa<'_>, serial: &[u8]) -> Result<(u64, u64), Error> {
    let Some(serial) = serial_number(serial) else {
        return Err(Error::MtcSerial);
    };
    if ca.revoked(serial) {
        return Err(Error::MtcRevoked);
    }
    let log_number = serial >> 48;
    if log_number == 0 {
        return Err(Error::MtcSerial);
    }
    Ok((log_number, serial & ((1 << 48) - 1)))
}

fn issued_by(t: &TbsCertificate<'_>, ca_id: &[u8]) -> bool {
    match ca_id_of_name(&t.issuer) {
        Some(id) => der::same_octets(id, ca_id),
        None => false,
    }
}

fn proof_of<'a>(c: &Certificate<'a>) -> Result<MtcProof<'a>, Error> {
    if !c.tbs.signature.is(ID_ALG_MTC_PROOF) || c.tbs.signature.parameters.is_some() {
        return Err(Error::MtcAlgorithm);
    }
    let Some(octets) = c.signature_value.octets() else {
        return Err(Error::MtcProofEncoding);
    };
    match MtcProof::decode(octets) {
        Some(proof) => Ok(proof),
        None => Err(Error::MtcProofEncoding),
    }
}

fn subtree_hash(
    ca: &MtcCa<'_>,
    t: &TbsCertificate<'_>,
    proof: &MtcProof<'_>,
    index: u64,
) -> Result<Hash, Error> {
    if !valid_trust_anchor_id(ca.ca_id) || !issued_by(t, ca.ca_id) {
        return Err(Error::MtcIssuer);
    }
    let entry = entry_hash(t, proof.extensions)?;
    match evaluate_inclusion_proof(proof.start, proof.end, index, &entry, proof.inclusion_proof) {
        Some(hash) => Ok(hash),
        None => Err(Error::MtcInclusionProof),
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `check_subtree_spec` proves every index in range"
)]
fn check_subtree<V: Verifier + ?Sized>(s: &CosignedBy<'_, '_, V>) -> Result<(), Error> {
    let trusted = s.ca.trusted_subtrees;
    if let Some(i) = trusted_subtree(trusted, s.log_number, s.proof.start, s.proof.end) {
        return if trusted[i].hash == *s.expected {
            Ok(())
        } else {
            Err(Error::MtcSubtreeHash)
        };
    }
    if s.policy_satisfied() {
        Ok(())
    } else {
        Err(Error::MtcCosigners)
    }
}

pub fn verify_mtc_signature<V: Verifier + ?Sized>(
    verifier: &V,
    ca: &MtcCa<'_>,
    c: &Certificate<'_>,
) -> Result<(), Error> {
    let proof = proof_of(c)?;
    let (log_number, index) = log_position(ca, c.tbs.serial)?;
    let expected = subtree_hash(ca, &c.tbs, &proof, index)?;
    check_subtree(&CosignedBy {
        verifier,
        ca,
        proof: &proof,
        log_number,
        expected: &expected,
    })
}
