use crate::der::{self, BitString, DateTime, DerError, Tag};
use crate::error::Error;
use crate::extensions::{Values, id_ce_arc};
use crate::generic;
use crate::reader::{Element, Elements, Reader, bit_string, integer, oid};
use crate::scan::{Component, ElementStep, Test, components, each_element, position};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AlgorithmIdentifier<'a> {
    pub algorithm: &'a [u8],
    pub parameters: Option<Element<'a>>,
    pub encoding: &'a [u8],
}

impl AlgorithmIdentifier<'_> {
    pub fn is(&self, id: &[u8]) -> bool {
        self.algorithm == id
    }
}

pub fn algorithm_identifier<'a>(r: &mut Reader<'a>) -> Result<AlgorithmIdentifier<'a>, Error> {
    let e = r.element(der::SEQUENCE)?;
    let mut inner = Reader::new(e.contents);
    let algorithm = oid(&mut inner)?;
    let parameters = if inner.is_empty() {
        None
    } else {
        Some(inner.any()?)
    };
    inner.finish()?;
    if let Some(p) = parameters {
        generic::decode_element(&p)?;
    }
    Ok(AlgorithmIdentifier {
        algorithm,
        parameters,
        encoding: e.encoding,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Attribute<'a> {
    pub kind: &'a [u8],
    pub value: Element<'a>,
    pub encoding: &'a [u8],
}

pub fn attribute<'a>(r: &mut Reader<'a>) -> Result<Attribute<'a>, Error> {
    let e = r.element(der::SEQUENCE)?;
    let mut inner = Reader::new(e.contents);
    let kind = oid(&mut inner)?;
    let value = inner.any()?;
    generic::decode_element(&value)?;
    inner.finish()?;
    Ok(Attribute {
        kind,
        value,
        encoding: e.encoding,
    })
}

pub(crate) fn checked_attribute<'a>(e: &Element<'a>) -> Result<Attribute<'a>, Error> {
    let mut inner = Reader::new(e.contents);
    let kind = inner.any()?.contents;
    let value = inner.any()?;
    Ok(Attribute {
        kind,
        value,
        encoding: e.encoding,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Name<'a> {
    pub rdns: &'a [u8],
    pub encoding: &'a [u8],
}

struct SetOrder<'a> {
    previous: &'a [u8],
    sorted: bool,
}

struct RdnAttribute;

impl<'a> Component<'a, SetOrder<'a>> for RdnAttribute {
    fn read(
        &self,
        r: &mut Reader<'a>,
        _count: usize,
        order: &mut SetOrder<'a>,
    ) -> Result<(), Error> {
        let current = attribute(r)?.encoding;
        if !der::padded_le(order.previous, current) {
            order.sorted = false;
        }
        order.previous = current;
        Ok(())
    }
}

fn rdn(r: &mut Reader<'_>) -> Result<(), Error> {
    let set = r.element(der::SET)?;
    let mut order = SetOrder {
        previous: &[],
        sorted: true,
    };
    if components(set.contents, &RdnAttribute, &mut order)? == 0 {
        return Err(Error::EmptyRdn);
    }
    if !order.sorted {
        return Err(Error::Der(DerError::SetOfUnsorted));
    }
    Ok(())
}

struct Rdn;

impl Component<'_, ()> for Rdn {
    fn read(&self, r: &mut Reader<'_>, _count: usize, (): &mut ()) -> Result<(), Error> {
        rdn(r)
    }
}

pub fn name<'a>(r: &mut Reader<'a>) -> Result<Name<'a>, Error> {
    let e = r.element(der::SEQUENCE)?;
    components(e.contents, &Rdn, &mut ())?;
    Ok(Name {
        rdns: e.contents,
        encoding: e.encoding,
    })
}

impl<'a> Name<'a> {
    pub fn rdns(&self) -> Elements<'a> {
        Elements::of(self.rdns)
    }

    pub const fn is_empty(&self) -> bool {
        self.rdns.is_empty()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Validity<'a> {
    pub not_before: DateTime,
    pub not_after: DateTime,
    pub encoding: &'a [u8],
}

fn time(r: &mut Reader<'_>) -> Result<DateTime, Error> {
    match r.peek_tag()? {
        None => Err(Error::Der(DerError::Truncated)),
        Some(t) if t == der::UTC_TIME => {
            Ok(der::decode_utc_time(r.element(der::UTC_TIME)?.contents)?)
        }
        Some(_) => Ok(der::decode_generalized_time(
            r.element(der::GENERALIZED_TIME)?.contents,
        )?),
    }
}

fn validity<'a>(r: &mut Reader<'a>) -> Result<Validity<'a>, Error> {
    let e = r.element(der::SEQUENCE)?;
    let mut inner = Reader::new(e.contents);
    let not_before = time(&mut inner)?;
    let not_after = time(&mut inner)?;
    inner.finish()?;
    Ok(Validity {
        not_before,
        not_after,
        encoding: e.encoding,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Spki<'a> {
    pub algorithm: AlgorithmIdentifier<'a>,
    pub public_key: BitString<'a>,
    pub encoding: &'a [u8],
}

pub fn spki<'a>(r: &mut Reader<'a>) -> Result<Spki<'a>, Error> {
    let e = r.element(der::SEQUENCE)?;
    let mut inner = Reader::new(e.contents);
    let algorithm = algorithm_identifier(&mut inner)?;
    let public_key = bit_string(&mut inner)?;
    inner.finish()?;
    Ok(Spki {
        algorithm,
        public_key,
        encoding: e.encoding,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Extension<'a> {
    pub id: &'a [u8],
    pub critical: bool,
    pub value: &'a [u8],
}

pub fn extension<'a>(r: &mut Reader<'a>) -> Result<Extension<'a>, Error> {
    let e = r.element(der::SEQUENCE)?;
    let mut inner = Reader::new(e.contents);
    let id = oid(&mut inner)?;
    let critical = match inner.optional(der::BOOLEAN)? {
        None => false,
        Some(b) => {
            if !der::decode_boolean(b.contents)? {
                return Err(Error::Der(DerError::ExplicitDefault));
            }
            true
        }
    };
    let value = inner.element(der::OCTET_STRING)?.contents;
    inner.finish()?;
    Ok(Extension {
        id,
        critical,
        value,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Extensions<'a>(pub &'a [u8]);

struct KeepExtension<'i>(&'i [u8]);

impl<'a> ElementStep<'a, Option<Extension<'a>>> for KeepExtension<'_> {
    fn element(&self, e: &Element<'a>, kept: &mut Option<Extension<'a>>) -> Result<(), Error> {
        let extension = checked_extension(e.contents)?;
        if extension.id == self.0 {
            *kept = Some(extension);
        }
        Ok(())
    }
}

impl<'a> Extensions<'a> {
    pub fn find(&self, id: &[u8]) -> Result<Option<Extension<'a>>, Error> {
        let mut kept = None;
        each_element(self.0, &KeepExtension(id), &mut kept)?;
        Ok(kept)
    }

    pub const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

pub(crate) fn checked_extension(contents: &[u8]) -> Result<Extension<'_>, Error> {
    let mut r = Reader::new(contents);
    let id = r.any()?.contents;
    let second = r.any()?;
    if second.tag == der::BOOLEAN {
        let value = r.any()?.contents;
        Ok(Extension {
            id,
            critical: true,
            value,
        })
    } else {
        Ok(Extension {
            id,
            critical: false,
            value: second.contents,
        })
    }
}

fn repeated(contents: &[u8], count: usize, id: &[u8]) -> bool {
    let mut earlier = Elements::of(contents);
    let mut i = 0;
    // Bound: `count` is at most MAX_ELEMENTS.
    while i < count {
        if let Some(e) = earlier.read()
            && has_id(e.contents, id)
        {
            return true;
        }
        i += 1;
    }
    false
}

fn has_id(contents: &[u8], id: &[u8]) -> bool {
    match Elements::of(contents).read() {
        Some(first) => first.contents == id,
        None => false,
    }
}

const REMEMBERED_IDS: usize = 16;

struct Seen<'a> {
    ids: [&'a [u8]; REMEMBERED_IDS],
    len: usize,
}

impl<'a> Seen<'a> {
    fn contains(&self, id: &[u8]) -> bool {
        position(&KeptId { ids: &self.ids, id }, self.len).is_some()
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `keep_spec` proves every index in range"
    )]
    fn keep(&mut self, id: &'a [u8]) {
        if self.len < REMEMBERED_IDS {
            self.ids[self.len] = id;
            self.len += 1;
        }
    }
}

struct KeptId<'s> {
    ids: &'s [&'s [u8]],
    id: &'s [u8],
}

impl Test for KeptId<'_> {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `contains_spec` proves every index in range"
    )]
    fn at(&self, i: usize) -> bool {
        self.ids[i] == self.id
    }
}

struct Identifiers<'a> {
    seen: Seen<'a>,
    /// Bit `a` is set once an identifier of id-ce arc `a` (`id_ce_arc`) has been read.
    ce_arcs: u64,
    duplicate: bool,
    values: Values<'a>,
}

struct ListedExtension<'a> {
    contents: &'a [u8],
}

impl ListedExtension<'_> {
    fn repeats(&self, seen: &Seen<'_>, count: usize, id: &[u8]) -> bool {
        seen.contains(id) || (count > REMEMBERED_IDS && repeated(self.contents, count, id))
    }

    /// Whether an earlier extension names `id`: an id-ce identifier of arc `a` by bit `a` of
    /// `ce_arcs`, which one test reads, and any other identifier by `repeats`.
    fn names_earlier(
        &self,
        ids: &Identifiers<'_>,
        count: usize,
        id: &[u8],
        arc: Option<u8>,
    ) -> bool {
        match arc {
            Some(a) => (ids.ce_arcs >> a) & 1 == 1,
            None => self.repeats(&ids.seen, count, id),
        }
    }
}

/// `arcs` with the bit of `arc` set, if `arc` is an id-ce arc.
fn with_arc(arcs: u64, arc: Option<u8>) -> u64 {
    match arc {
        Some(a) => arcs | (1 << a),
        None => arcs,
    }
}

impl<'a> Component<'a, Identifiers<'a>> for ListedExtension<'_> {
    fn read(
        &self,
        r: &mut Reader<'a>,
        count: usize,
        ids: &mut Identifiers<'a>,
    ) -> Result<(), Error> {
        let e = extension(r)?;
        let arc = id_ce_arc(e.id);
        if self.names_earlier(ids, count, e.id, arc) {
            ids.duplicate = true;
        }
        ids.ce_arcs = with_arc(ids.ce_arcs, arc);
        ids.seen.keep(e.id);
        ids.values.add(&e, arc);
        Ok(())
    }
}

fn extensions<'a>(r: &mut Reader<'a>) -> Result<(Extensions<'a>, Values<'a>), Error> {
    let Some(outer) = r.optional(Tag::context_constructed(3))? else {
        return Ok((Extensions(&[]), Values::empty()));
    };
    let mut inner = Reader::new(outer.contents);
    let seq = inner.element(der::SEQUENCE)?;
    let mut ids = Identifiers {
        seen: Seen {
            ids: [&[]; REMEMBERED_IDS],
            len: 0,
        },
        ce_arcs: 0,
        duplicate: false,
        values: Values::empty(),
    };
    let listed = ListedExtension {
        contents: seq.contents,
    };
    let count = components(seq.contents, &listed, &mut ids)?;
    inner.finish()?;
    if count == 0 {
        return Err(Error::EmptyList);
    }
    if ids.duplicate {
        return Err(Error::DuplicateExtension);
    }
    Ok((Extensions(seq.contents), ids.values))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TbsCertificate<'a> {
    pub version: u8,
    pub version_encoding: &'a [u8],
    pub serial: &'a [u8],
    pub signature: AlgorithmIdentifier<'a>,
    pub issuer: Name<'a>,
    pub validity: Validity<'a>,
    pub subject: Name<'a>,
    pub spki: Spki<'a>,
    pub issuer_unique_id: Option<BitString<'a>>,
    pub subject_unique_id: Option<BitString<'a>>,
    pub extensions: Extensions<'a>,
    pub after_spki: &'a [u8],
    pub encoding: &'a [u8],
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `version_spec` proves every index in range"
)]
fn version<'a>(r: &mut Reader<'a>) -> Result<(u8, &'a [u8]), Error> {
    let Some(e) = r.optional(Tag::context_constructed(0))? else {
        return Ok((0, &[]));
    };
    let mut inner = Reader::new(e.contents);
    let v = integer(&mut inner)?;
    inner.finish()?;
    if v.len() != 1 {
        return Err(Error::Version);
    }
    match v[0] {
        0 => Err(Error::Der(DerError::ExplicitDefault)),
        1 => Ok((1, e.encoding)),
        2 => Ok((2, e.encoding)),
        _ => Err(Error::Version),
    }
}

fn unique_id<'a>(r: &mut Reader<'a>, n: u32) -> Result<Option<BitString<'a>>, Error> {
    match r.optional(Tag::context(n))? {
        None => Ok(None),
        Some(e) => Ok(Some(der::decode_bit_string(e.contents)?)),
    }
}

#[expect(
    clippy::inline_always,
    reason = "inlined into `Certificate::decode_values`, the decode's temporaries share one frame; \
              the x509 bench's path stack is smaller than without"
)]
#[inline(always)]
fn tbs_certificate<'a>(r: &mut Reader<'a>) -> Result<(TbsCertificate<'a>, Values<'a>), Error> {
    let e = r.element(der::SEQUENCE)?;
    let mut inner = Reader::new(e.contents);
    let (version, version_encoding) = version(&mut inner)?;
    let serial = integer(&mut inner)?;
    let signature = algorithm_identifier(&mut inner)?;
    let issuer = name(&mut inner)?;
    let validity = validity(&mut inner)?;
    let subject = name(&mut inner)?;
    let spki = spki(&mut inner)?;
    let after_spki = inner.rest();
    let issuer_unique_id = unique_id(&mut inner, 1)?;
    let subject_unique_id = unique_id(&mut inner, 2)?;
    let (extensions, values) = extensions(&mut inner)?;
    if (issuer_unique_id.is_some() || subject_unique_id.is_some()) && version == 0 {
        return Err(Error::Version);
    }
    if !extensions.is_empty() && version != 2 {
        return Err(Error::Version);
    }
    inner.finish()?;
    let tbs = TbsCertificate {
        version,
        version_encoding,
        serial,
        signature,
        issuer,
        validity,
        subject,
        spki,
        issuer_unique_id,
        subject_unique_id,
        extensions,
        after_spki,
        encoding: e.encoding,
    };
    Ok((tbs, values))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Certificate<'a> {
    pub tbs: TbsCertificate<'a>,
    pub signature_algorithm: AlgorithmIdentifier<'a>,
    pub signature_value: BitString<'a>,
    pub encoding: &'a [u8],
}

impl<'a> Certificate<'a> {
    pub fn decode(input: &'a [u8]) -> Result<Self, Error> {
        Ok(Self::decode_values(input)?.0)
    }

    /// Decodes the certificate and the values of the extensions this profile processes, which
    /// the extension list's one reading collects.
    #[expect(
        clippy::inline_always,
        reason = "inlined into `Parsed::decode`, the decode's temporaries share one frame; the \
                  x509 bench's path stack is smaller than without"
    )]
    #[inline(always)]
    pub(crate) fn decode_values(input: &'a [u8]) -> Result<(Self, Values<'a>), Error> {
        let mut outer = Reader::new(input);
        let e = outer.element(der::SEQUENCE)?;
        let mut inner = Reader::new(e.contents);
        let (tbs, values) = tbs_certificate(&mut inner)?;
        let signature_algorithm = algorithm_identifier(&mut inner)?;
        let signature_value = bit_string(&mut inner)?;
        inner.finish()?;
        if signature_algorithm.encoding != tbs.signature.encoding {
            return Err(Error::SignatureAlgorithmMismatch);
        }
        if signature_value.unused != 0 {
            return Err(Error::BadSignature);
        }
        outer.finish()?;
        let c = Self {
            tbs,
            signature_algorithm,
            signature_value,
            encoding: e.encoding,
        };
        Ok((c, values))
    }
}
