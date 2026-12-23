use crate::cert::{Certificate, Name, Spki};
use crate::der::{BitString, DateTime, same_octets};
use crate::error::Error;
use crate::extensions::{
    self, BasicConstraints, Decoded, GeneralName, KEY_USAGE_DIGITAL_SIGNATURE,
    KEY_USAGE_KEY_CERT_SIGN, NameConstraints, checked_base, checked_general_name,
};
use crate::mtc::{self, MtcCa};
use crate::names;
use crate::reader::Element;
use crate::scan::{
    ElementStep, ElementTest, Step, Test, any_element, each, each_element, position,
};
use crate::signature::{PublicKey, Verifier, verify_signature};

#[derive(Clone, Copy, Debug)]
pub enum AnchorKey<'a> {
    Spki(Spki<'a>),
    Mtc(&'a MtcCa<'a>),
}

#[derive(Clone, Copy, Debug)]
pub struct TrustAnchor<'a> {
    pub subject: Name<'a>,
    pub key: AnchorKey<'a>,
    pub name_constraints: Option<NameConstraints<'a>>,
    pub applied_constraints: Option<NameConstraints<'a>>,
}

impl<'a> TrustAnchor<'a> {
    pub fn from_certificate(c: &Certificate<'a>) -> Result<Self, Error> {
        let e = Decoded::decode(&c.tbs)?;
        Ok(Self {
            subject: c.tbs.subject,
            key: AnchorKey::Spki(c.tbs.spki),
            name_constraints: e.name_constraints,
            applied_constraints: None,
        })
    }

    pub const fn from_mtc_ca(ca: &'a MtcCa<'a>) -> Self {
        Self {
            subject: ca.name(),
            key: AnchorKey::Mtc(ca),
            name_constraints: None,
            applied_constraints: None,
        }
    }

    const fn unconstrained(&self) -> bool {
        self.name_constraints.is_none() && self.applied_constraints.is_none()
    }

    #[must_use]
    pub const fn with_applied_constraints(self, applied: NameConstraints<'a>) -> Self {
        Self {
            applied_constraints: Some(applied),
            ..self
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Parsed<'a> {
    pub cert: Certificate<'a>,
    pub ext: Decoded<'a>,
}

impl<'a> Parsed<'a> {
    pub fn decode(input: &'a [u8]) -> Result<Self, Error> {
        let (cert, values) = Certificate::decode_values(input)?;
        let ext = Decoded::of(&values)?;
        Ok(Self { cert, ext })
    }

    pub fn self_issued(&self) -> bool {
        self.cert.tbs.subject.matches(&self.cert.tbs.issuer)
    }
}

pub fn within(
    permitted_role: bool,
    n: &GeneralName<'_>,
    base: &GeneralName<'_>,
) -> Result<Option<bool>, Error> {
    let pair = (*n, *base);
    match pair {
        (GeneralName::Dns(x), GeneralName::Dns(b)) => {
            if !names::valid_dns_constraint(b) {
                return Err(Error::DnsConstraintMalformed);
            }
            if names::valid_presented_dns(x) {
                Ok(Some(names::dns_within(permitted_role, x, b)))
            } else {
                Ok(Some(!permitted_role))
            }
        }
        (GeneralName::Ip(x), GeneralName::Ip(b)) => Ok(Some(names::ip_within(x, b))),
        (GeneralName::Directory(x), GeneralName::Directory(b)) => Ok(Some(x.within(&b))),
        _ => Ok(None),
    }
}

fn compare(
    permitted_role: bool,
    n: &GeneralName<'_>,
    base: &GeneralName<'_>,
    checks: &mut usize,
) -> Result<Option<bool>, Error> {
    if *checks == 0 {
        return Err(Error::NameConstraintBudget);
    }
    *checks -= 1;
    if base.form() != n.form() {
        return Ok(None);
    }
    match within(permitted_role, n, base)? {
        Some(v) => Ok(Some(v)),
        None => Err(Error::UnsupportedNameConstraint),
    }
}

struct Permit<'s, 'a>(&'s GeneralName<'a>);

struct Permitted {
    checks: usize,
    same_form: bool,
    found: bool,
}

impl<'a> ElementStep<'a, Permitted> for Permit<'_, '_> {
    fn element(&self, e: &Element<'a>, state: &mut Permitted) -> Result<(), Error> {
        if let Some(v) = compare(true, self.0, &checked_base(e)?, &mut state.checks)? {
            state.same_form = true;
            state.found = state.found || v;
        }
        Ok(())
    }
}

fn check_permitted(
    constraints: Option<NameConstraints<'_>>,
    n: &GeneralName<'_>,
    checks: &mut usize,
) -> Result<(), Error> {
    let Some(NameConstraints {
        permitted: Some(set),
        ..
    }) = constraints
    else {
        return Ok(());
    };
    let mut state = Permitted {
        checks: *checks,
        same_form: false,
        found: false,
    };
    let compared = each_element(set, &Permit(n), &mut state);
    *checks = state.checks;
    compared?;
    if state.same_form && !state.found {
        return Err(Error::NameNotPermitted);
    }
    Ok(())
}

struct Exclude<'s, 'a>(&'s GeneralName<'a>);

impl<'a> ElementStep<'a, usize> for Exclude<'_, '_> {
    fn element(&self, e: &Element<'a>, checks: &mut usize) -> Result<(), Error> {
        match compare(false, self.0, &checked_base(e)?, checks)? {
            Some(true) => Err(Error::NameExcluded),
            _ => Ok(()),
        }
    }
}

fn check_excluded(
    constraints: Option<NameConstraints<'_>>,
    n: &GeneralName<'_>,
    checks: &mut usize,
) -> Result<(), Error> {
    match constraints {
        Some(NameConstraints {
            excluded: Some(set),
            ..
        }) => each_element(set, &Exclude(n), checks),
        _ => Ok(()),
    }
}

struct PermitBy<'s, 'a, 'n> {
    certs: &'s [Parsed<'a>],
    issuers: &'s [usize],
    n: &'s GeneralName<'n>,
}

impl Step<usize> for PermitBy<'_, '_, '_> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `check_name_spec` proves every index in range"
    )]
    fn at(&self, i: usize, checks: &mut usize) -> Result<(), Error> {
        check_permitted(
            self.certs[self.issuers[i]].ext.name_constraints,
            self.n,
            checks,
        )
    }
}

struct ExcludeBy<'s, 'a, 'n> {
    certs: &'s [Parsed<'a>],
    issuers: &'s [usize],
    n: &'s GeneralName<'n>,
}

impl Step<usize> for ExcludeBy<'_, '_, '_> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `check_name_spec` proves every index in range"
    )]
    fn at(&self, i: usize, checks: &mut usize) -> Result<(), Error> {
        check_excluded(
            self.certs[self.issuers[i]].ext.name_constraints,
            self.n,
            checks,
        )
    }
}

fn check_name(
    anchor: Option<NameConstraints<'_>>,
    applied: Option<NameConstraints<'_>>,
    certs: &[Parsed<'_>],
    issuers: &[usize],
    n: &GeneralName<'_>,
    checks: &mut usize,
) -> Result<(), Error> {
    check_permitted(anchor, n, checks)?;
    check_permitted(applied, n, checks)?;
    each(&PermitBy { certs, issuers, n }, 0, issuers.len(), checks)?;
    check_excluded(anchor, n, checks)?;
    check_excluded(applied, n, checks)?;
    each(&ExcludeBy { certs, issuers, n }, 0, issuers.len(), checks)
}

struct CheckNames<'s, 'a> {
    anchor: Option<NameConstraints<'a>>,
    applied: Option<NameConstraints<'a>>,
    certs: &'s [Parsed<'a>],
    issuers: &'s [usize],
}

impl<'n> ElementStep<'n, usize> for CheckNames<'_, '_> {
    fn element(&self, e: &Element<'n>, checks: &mut usize) -> Result<(), Error> {
        check_name(
            self.anchor,
            self.applied,
            self.certs,
            self.issuers,
            &checked_general_name(e)?,
            checks,
        )
    }
}

struct Constrained<'s, 'a> {
    certs: &'s [Parsed<'a>],
    issuers: &'s [usize],
}

impl Test for Constrained<'_, '_> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `constrained_spec` proves every index in range"
    )]
    fn at(&self, i: usize) -> bool {
        self.certs[self.issuers[i]].ext.name_constraints.is_some()
    }
}

fn check_constraints(
    anchor: &TrustAnchor<'_>,
    certs: &[Parsed<'_>],
    issuers: &[usize],
    p: &Parsed<'_>,
    checks: &mut usize,
) -> Result<(), Error> {
    let nc = anchor.name_constraints;
    let applied = anchor.applied_constraints;
    if anchor.unconstrained() && position(&Constrained { certs, issuers }, issuers.len()).is_none()
    {
        return Ok(());
    }
    let subject = p.cert.tbs.subject;
    if !subject.is_empty() {
        check_name(
            nc,
            applied,
            certs,
            issuers,
            &GeneralName::Directory(subject),
            checks,
        )?;
    }
    let san = p.ext.subject_alt_name;
    match san {
        Some(san) => each_element(
            san,
            &CheckNames {
                anchor: nc,
                applied,
                certs,
                issuers,
            },
            checks,
        ),
        None => Ok(()),
    }
}

fn verify_issued<V: Verifier + ?Sized>(
    verifier: &V,
    key: &Spki<'_>,
    c: &Certificate<'_>,
) -> Result<(), Error> {
    let key = PublicKey::decode(key)?;
    verify_signature(
        verifier,
        &key,
        &c.signature_algorithm,
        c.tbs.encoding,
        &c.signature_value,
    )
}

fn verify_anchored<V: Verifier + ?Sized>(
    verifier: &V,
    key: AnchorKey<'_>,
    c: &Certificate<'_>,
) -> Result<(), Error> {
    match key {
        AnchorKey::Mtc(ca) => mtc::verify_mtc_signature(verifier, ca, c),
        AnchorKey::Spki(s) => verify_issued(verifier, &s, c),
    }
}

impl<V: Verifier + ?Sized> Validate<'_, '_, V> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `verify_working_spec` proves every index in range"
    )]
    fn verify_working(&self, issuers: &[usize], p: &Parsed<'_>) -> Result<(), Error> {
        if issuers.is_empty() {
            verify_anchored(self.verifier, self.anchor.key, &p.cert)
        } else {
            let last = &self.certs[issuers[issuers.len() - 1]];
            verify_issued(self.verifier, &last.cert.tbs.spki, &p.cert)
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `issuer_matches_spec` proves every index in range"
    )]
    fn issuer_matches(&self, issuers: &[usize], p: &Parsed<'_>) -> bool {
        let issuer = &p.cert.tbs.issuer;
        if issuers.is_empty() {
            issuer.matches(&self.anchor.subject)
        } else {
            let last = &self.certs[issuers[issuers.len() - 1]];
            issuer.matches(&last.cert.tbs.subject)
        }
    }
}

fn check_validity(p: &Parsed<'_>, time: DateTime) -> Result<(), Error> {
    let v = &p.cert.tbs.validity;
    let now = time.seconds();
    if now < v.not_before.seconds() {
        return Err(Error::NotYetValid);
    }
    if now > v.not_after.seconds() {
        return Err(Error::Expired);
    }
    Ok(())
}

fn basic_processing<V: Verifier + ?Sized>(
    v: &Validate<'_, '_, V>,
    issuers: &[usize],
    last: bool,
    p: &Parsed<'_>,
    checks: &mut usize,
) -> Result<(), Error> {
    v.verify_working(issuers, p)?;
    check_validity(p, v.time)?;
    if !v.issuer_matches(issuers, p) {
        return Err(Error::IssuerMismatch);
    }
    if last || !p.self_issued() {
        check_constraints(v.anchor, v.certs, issuers, p, checks)?;
    }
    Ok(())
}

fn limited_path_len(max_len: usize, constraint: Option<u64>) -> usize {
    match constraint {
        Some(l) => match usize::try_from(l) {
            Ok(l) if l < max_len => l,
            _ => max_len,
        },
        None => max_len,
    }
}

fn usage_lacks(key_usage: Option<BitString<'_>>, bit: usize) -> bool {
    match key_usage {
        Some(ku) => !ku.bit(bit),
        None => false,
    }
}

fn prepare_next(max_path_length: usize, p: &Parsed<'_>) -> Result<usize, Error> {
    if p.cert.tbs.version != 2 {
        return Err(Error::NotCa);
    }
    let basic_constraints = p.ext.basic_constraints;
    let Some(BasicConstraints { ca: true, path_len }) = basic_constraints else {
        return Err(Error::NotCa);
    };
    let mut max_len = max_path_length;
    if !p.self_issued() {
        if max_len == 0 {
            return Err(Error::PathLenExceeded);
        }
        max_len -= 1;
    }
    max_len = limited_path_len(max_len, path_len);
    if usage_lacks(p.ext.key_usage, KEY_USAGE_KEY_CERT_SIGN) {
        return Err(Error::KeyCertSignMissing);
    }
    if p.ext.unknown_critical {
        return Err(Error::UnknownCriticalExtension);
    }
    Ok(max_len)
}

pub fn validate_path<'a, V: Verifier + ?Sized>(
    verifier: &V,
    anchor: &TrustAnchor<'a>,
    certs: &[Parsed<'a>],
    indices: &[usize],
    time: DateTime,
) -> Result<(), Error> {
    let validation = Validate {
        verifier,
        anchor,
        certs,
        path: indices,
        time,
    };
    validation.run(&mut { MAX_NAME_CONSTRAINT_CHECKS })
}

struct Validate<'s, 'a, V: Verifier + ?Sized> {
    verifier: &'s V,
    anchor: &'s TrustAnchor<'a>,
    certs: &'s [Parsed<'a>],
    path: &'s [usize],
    time: DateTime,
}

struct PathState {
    max_path_length: usize,
    checks: usize,
}

impl<V: Verifier + ?Sized> Step<PathState> for Validate<'_, '_, V> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `validate_at_spec` proves every index in range"
    )]
    fn at(&self, i: usize, state: &mut PathState) -> Result<(), Error> {
        let p = &self.certs[self.path[i]];
        let issuers = &self.path[..i];
        let last = i + 1 == self.path.len();
        basic_processing(self, issuers, last, p, &mut state.checks)?;
        if last {
            if p.ext.unknown_critical {
                return Err(Error::UnknownCriticalExtension);
            }
        } else {
            state.max_path_length = prepare_next(state.max_path_length, p)?;
        }
        Ok(())
    }
}

impl<V: Verifier + ?Sized> Validate<'_, '_, V> {
    fn run(&self, checks: &mut usize) -> Result<(), Error> {
        let mut state = PathState {
            max_path_length: self.path.len(),
            checks: *checks,
        };
        let validated = each(self, 0, self.path.len(), &mut state);
        *checks = state.checks;
        validated
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReferenceId<'a> {
    Dns(&'a [u8]),
    Ip(&'a [u8]),
}

fn matches_reference(san: Option<&[u8]>, reference: ReferenceId<'_>) -> Result<bool, Error> {
    let reference = match reference {
        ReferenceId::Dns(name) => match names::reference_dns_name(name) {
            Some(r) => ReferenceId::Dns(r),
            None => return Err(Error::ReferenceIdentifier),
        },
        ReferenceId::Ip(octets) => {
            if octets.len() != 4 && octets.len() != 16 {
                return Err(Error::ReferenceIdentifier);
            }
            reference
        }
    };
    let Some(san) = san else {
        return Ok(false);
    };
    any_element(san, &Presents(reference))
}

struct Presents<'a>(ReferenceId<'a>);

impl ElementTest for Presents<'_> {
    fn holds(&self, e: &Element<'_>) -> Result<bool, Error> {
        let pair = (checked_general_name(e)?, self.0);
        Ok(match pair {
            (GeneralName::Dns(p), ReferenceId::Dns(r)) => names::dns_matches(p, r),
            (GeneralName::Ip(p), ReferenceId::Ip(r)) => same_octets(p, r),
            _ => false,
        })
    }
}

pub fn check_end_entity(p: &Parsed<'_>, reference: ReferenceId<'_>) -> Result<(), Error> {
    if p.cert.tbs.version != 2 {
        return Err(Error::VersionNotV3);
    }
    let basic_constraints = p.ext.basic_constraints;
    if let Some(BasicConstraints { ca: true, .. }) = basic_constraints {
        return Err(Error::CaUsedAsEndEntity);
    }
    if usage_lacks(p.ext.key_usage, KEY_USAGE_DIGITAL_SIGNATURE) {
        return Err(Error::DigitalSignatureMissing);
    }
    check_issuer_eku(p)?;
    if !matches_reference(p.ext.subject_alt_name, reference)? {
        return Err(Error::HostnameMismatch);
    }
    Ok(())
}

fn check_issuer_eku(p: &Parsed<'_>) -> Result<(), Error> {
    let eku = p.ext.ext_key_usage;
    match eku {
        Some(eku) => {
            if extensions::allows_server_auth(eku) {
                Ok(())
            } else {
                Err(Error::ServerAuthMissing)
            }
        }
        None => Ok(()),
    }
}

pub const MAX_PATH_INTERMEDIATES: usize = 6;
pub const MAX_CANDIDATE_PATHS: usize = 32;
pub const MAX_PRESENTED_INTERMEDIATES: usize = 16;
pub const MAX_SEARCH_NODES: usize = 1 << 16;
pub const MAX_NAME_CONSTRAINT_CHECKS: usize = 250_000;

const MAX_CERTS: usize = 1 + MAX_PRESENTED_INTERMEDIATES;
const CERTS_ONE_INTERMEDIATE: usize = 2;
const CERTS_THREE_INTERMEDIATES: usize = 4;
const MAX_CHAIN: usize = 1 + MAX_PATH_INTERMEDIATES;

struct Certs<'a, const N: usize> {
    list: [Parsed<'a>; N],
    len: usize,
}

struct Intermediates<'s, 'a>(&'s [&'a [u8]]);

impl<'a, const N: usize> Step<Certs<'a, N>> for Intermediates<'_, 'a> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `certs_spec` proves every index in range"
    )]
    fn at(&self, i: usize, certs: &mut Certs<'a, N>) -> Result<(), Error> {
        if let Ok(p) = Parsed::decode(self.0[i]) {
            if certs.len == N {
                return Err(Error::PathBudget);
            }
            certs.list[certs.len] = p;
            certs.len += 1;
        }
        Ok(())
    }
}

struct Graph {
    len: usize,
    issues: [u32; MAX_CERTS],
    canonical: [usize; MAX_CERTS],
    anchored: [bool; MAX_CERTS],
}

struct Anchors<'s, 'a, 'b> {
    anchors: &'s [TrustAnchor<'a>],
    issuer: &'s Name<'b>,
}

impl Test for Anchors<'_, '_, '_> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `anchored_by_spec` proves every index in range"
    )]
    fn at(&self, i: usize) -> bool {
        self.anchors[i].subject.matches(self.issuer)
    }
}

struct Issues<'s, 'a> {
    certs: &'s [Parsed<'a>],
    issuer: &'s Name<'a>,
}

impl Step<u32> for Issues<'_, '_> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `issues_spec` proves every index in range"
    )]
    fn at(&self, j: usize, bits: &mut u32) -> Result<(), Error> {
        if self.certs[j].cert.tbs.subject.matches(self.issuer) {
            *bits |= 1 << j;
        }
        Ok(())
    }
}

struct Encoded<'s, 'a> {
    certs: &'s [Parsed<'a>],
    encoding: &'s [u8],
}

impl Test for Encoded<'_, '_> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `first_spec` proves every index in range"
    )]
    fn at(&self, i: usize) -> bool {
        self.certs[i].cert.encoding == self.encoding
    }
}

struct Relate<'s, 'a> {
    certs: &'s [Parsed<'a>],
    anchors: &'s [TrustAnchor<'a>],
}

impl Step<Graph> for Relate<'_, '_> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `graph_spec` proves every index in range"
    )]
    fn at(&self, c: usize, g: &mut Graph) -> Result<(), Error> {
        let certs = self.certs;
        let anchors = self.anchors;
        let cert = &certs[c].cert;
        let issuer = &cert.tbs.issuer;
        g.anchored[c] = position(&Anchors { anchors, issuer }, anchors.len()).is_some();
        let mut bits = 0;
        each(&Issues { certs, issuer }, 1, certs.len(), &mut bits)?;
        g.issues[c] = bits;
        let encoding = cert.encoding;
        if let Some(d) = position(&Encoded { certs, encoding }, c) {
            g.canonical[c] = d;
        } else {
            g.canonical[c] = c;
        }
        Ok(())
    }
}

impl Graph {
    fn of<'a>(certs: &[Parsed<'a>], anchors: &[TrustAnchor<'a>]) -> Result<Self, Error> {
        assert!(
            certs.len() <= MAX_CERTS,
            "the caller bounds the certificates"
        );
        let mut g = Self {
            len: certs.len(),
            issues: [0; MAX_CERTS],
            canonical: [0; MAX_CERTS],
            anchored: [false; MAX_CERTS],
        };
        each(&Relate { certs, anchors }, 0, certs.len(), &mut g)?;
        Ok(g)
    }
}

#[derive(Clone, Copy)]
struct Frame {
    cert: usize,
    next: usize,
}

struct Chain {
    frames: [Frame; MAX_CHAIN],
    len: usize,
    used: u32,
}

impl Chain {
    const fn new() -> Self {
        Self {
            frames: [Frame { cert: 0, next: 1 }; MAX_CHAIN],
            len: 1,
            used: 1,
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `chain_push_spec` proves every index in range"
    )]
    #[inline]
    fn push(&mut self, g: &Graph, cert: usize) {
        self.frames[self.len] = Frame { cert, next: 1 };
        self.len += 1;
        self.used |= 1 << g.canonical[cert];
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `chain_pop_spec` proves every index in range"
    )]
    #[inline]
    fn pop(&mut self, g: &Graph) {
        self.len -= 1;
        self.used &= !(1 << g.canonical[self.frames[self.len].cert]);
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `chain_path_spec` proves every index in range"
    )]
    fn path(&self) -> [usize; MAX_CHAIN] {
        let mut order = [0; MAX_CHAIN];
        let mut i = 0;
        // Bound: one pass over at most MAX_CHAIN certificates.
        while i < self.len {
            order[self.len - 1 - i] = self.frames[i].cert;
            i += 1;
        }
        order
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `next_issuer_spec` proves every index in range"
    )]
    #[inline]
    fn next_issuer(&mut self, g: &Graph) -> Option<usize> {
        if self.len == MAX_CHAIN {
            return None;
        }
        let last = self.len - 1;
        let Frame { cert, next } = self.frames[last];
        let issues = g.issues[cert];
        let mut j = next;
        // Bound: one pass over at most MAX_CERTS certificates.
        while j < g.len {
            if issues >> j & 1 == 1 && self.used >> g.canonical[j] & 1 == 0 {
                self.frames[last].next = j + 1;
                return Some(j);
            }
            j += 1;
        }
        None
    }
}

struct Search<'s, 'a, V: Verifier + ?Sized> {
    verifier: &'s V,
    anchors: &'s [TrustAnchor<'a>],
    certs: &'s [Parsed<'a>],
    time: DateTime,
    reference: ReferenceId<'s>,
}

struct Left {
    paths: usize,
    checks: usize,
    first_error: Option<Error>,
}

impl Left {
    fn note(&mut self, e: Error) {
        if self.first_error.is_none() {
            self.first_error = Some(e);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Tried {
    Valid,
    None,
    Exhausted,
}

struct IssuerEku<'s, 'a> {
    certs: &'s [Parsed<'a>],
    chain: &'s Chain,
}

impl Step<()> for IssuerEku<'_, '_> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `issuer_ekus_spec` proves every index in range"
    )]
    fn at(&self, i: usize, (): &mut ()) -> Result<(), Error> {
        check_issuer_eku(&self.certs[self.chain.frames[i].cert])
    }
}

impl<V: Verifier + ?Sized> Search<'_, '_, V> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `try_path_spec` proves every index in range"
    )]
    fn try_path(&self, anchor: usize, chain: &Chain, checks: &mut usize) -> Result<(), Error> {
        let certs = self.certs;
        let order = chain.path();
        let validation = Validate {
            verifier: self.verifier,
            anchor: &self.anchors[anchor],
            certs,
            path: &order[..chain.len],
            time: self.time,
        };
        validation.run(checks)?;
        each(&IssuerEku { certs, chain }, 1, chain.len, &mut ())?;
        check_end_entity(&certs[0], self.reference)
    }
}

trait TryAnchor {
    fn try_anchor(&self, i: usize, left: &mut Left) -> Tried;
}

fn try_each<T: TryAnchor>(anchors: &T, count: usize, left: &mut Left) -> Tried {
    let mut i = 0;
    // Bound: one pass over the trust anchors.
    while i < count {
        match anchors.try_anchor(i, left) {
            Tried::None => i += 1,
            ended => return ended,
        }
    }
    Tried::None
}

struct Reached<'s, 'a, V: Verifier + ?Sized> {
    search: &'s Search<'s, 'a, V>,
    chain: &'s Chain,
}

impl<V: Verifier + ?Sized> Reached<'_, '_, V> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `try_anchors_spec` proves every index in range"
    )]
    fn is_issuer(&self, i: usize) -> bool {
        let last = &self.search.certs[self.chain.frames[self.chain.len - 1].cert];
        self.search.anchors[i]
            .subject
            .matches(&last.cert.tbs.issuer)
    }
}

impl<V: Verifier + ?Sized> TryAnchor for Reached<'_, '_, V> {
    fn try_anchor(&self, i: usize, left: &mut Left) -> Tried {
        if !self.is_issuer(i) {
            return Tried::None;
        }
        if left.paths == 0 {
            left.note(Error::PathBudget);
            return Tried::Exhausted;
        }
        left.paths -= 1;
        match self.search.try_path(i, self.chain, &mut left.checks) {
            Ok(()) => Tried::Valid,
            Err(e) => {
                left.note(e);
                Tried::None
            }
        }
    }
}

trait TryAnchors {
    fn try_anchors(&self, chain: &Chain, left: &mut Left) -> Tried;
}

impl<V: Verifier + ?Sized> TryAnchors for Search<'_, '_, V> {
    fn try_anchors(&self, chain: &Chain, left: &mut Left) -> Tried {
        let reached = Reached {
            search: self,
            chain,
        };
        try_each(&reached, self.anchors.len(), left)
    }
}

struct Position {
    chain: Chain,
    tried: Tried,
    nodes: usize,
    left: Left,
}

impl Position {
    const fn new() -> Self {
        Self {
            chain: Chain::new(),
            tried: Tried::None,
            nodes: 1,
            left: Left {
                paths: MAX_CANDIDATE_PATHS,
                checks: MAX_NAME_CONSTRAINT_CHECKS,
                first_error: None,
            },
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `search_spec` proves every index in range"
    )]
    fn try_last<T: TryAnchors>(&mut self, s: &T, g: &Graph) {
        if g.anchored[self.chain.frames[self.chain.len - 1].cert] {
            self.tried = s.try_anchors(&self.chain, &mut self.left);
        }
    }

    fn goes_on(&self) -> bool {
        match self.tried {
            Tried::None => self.chain.len > 0,
            _ => false,
        }
    }

    fn result(self) -> Result<(), Error> {
        match self.tried {
            Tried::Valid => Ok(()),
            _ => match self.left.first_error {
                Some(e) => Err(e),
                None => Err(Error::UnknownIssuer),
            },
        }
    }

    fn step<T: TryAnchors>(&mut self, s: &T, g: &Graph) {
        match self.chain.next_issuer(g) {
            None => self.chain.pop(g),
            Some(j) => {
                self.nodes += 1;
                if self.nodes > MAX_SEARCH_NODES {
                    self.left.note(Error::PathBudget);
                    self.tried = Tried::Exhausted;
                } else {
                    self.chain.push(g, j);
                    self.try_last(s, g);
                }
            }
        }
    }
}

fn search<T: TryAnchors>(s: &T, g: &Graph) -> Result<(), Error> {
    let mut at = Position::new();
    at.try_last(s, g);
    // Bound: each step puts a certificate on the chain, which MAX_SEARCH_NODES bounds, or takes
    // one off. With no candidate path left none can validate, and the first refusal is already
    // noted, so the rest of the search can't change the result.
    while at.goes_on() {
        at.step(s, g);
    }
    at.result()
}

#[inline(never)]
fn verify_with<V: Verifier + ?Sized, const N: usize>(
    verifier: &V,
    anchors: &[TrustAnchor<'_>],
    end_entity: &[u8],
    intermediates: &[&[u8]],
    time: DateTime,
    reference: ReferenceId<'_>,
) -> Result<(), Error> {
    let mut certs = Certs {
        list: [Parsed::decode(end_entity)?; N],
        len: 1,
    };
    each(
        &Intermediates(intermediates),
        0,
        intermediates.len(),
        &mut certs,
    )?;
    let certs = &certs.list[..certs.len];
    let g = Graph::of(certs, anchors)?;
    let s = Search {
        verifier,
        anchors,
        certs,
        time,
        reference,
    };
    search(&s, &g)
}

pub fn verify_server<V: Verifier + ?Sized>(
    verifier: &V,
    anchors: &[TrustAnchor<'_>],
    end_entity: &[u8],
    intermediates: &[&[u8]],
    time: DateTime,
    reference: ReferenceId<'_>,
) -> Result<(), Error> {
    let (ee, i) = (end_entity, intermediates);
    if i.len() < CERTS_ONE_INTERMEDIATE {
        verify_with::<V, CERTS_ONE_INTERMEDIATE>(verifier, anchors, ee, i, time, reference)
    } else if i.len() < CERTS_THREE_INTERMEDIATES {
        verify_with::<V, CERTS_THREE_INTERMEDIATES>(verifier, anchors, ee, i, time, reference)
    } else {
        verify_with::<V, MAX_CERTS>(verifier, anchors, ee, i, time, reference)
    }
}
