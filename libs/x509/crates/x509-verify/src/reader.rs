use crate::der::{self, DerError, Tag};
use crate::error::Error;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Element<'a> {
    pub tag: Tag,
    pub contents: &'a [u8],
    pub encoding: &'a [u8],
}

#[derive(Clone, Copy, Debug)]
pub struct Reader<'a> {
    input: &'a [u8],
    pos: usize,
}

#[expect(
    clippy::inline_always,
    reason = "a call per element costs more than the read it makes; inlined, the x509 bench's decode \
              and path rows run fewer instructions"
)]
impl<'a> Reader<'a> {
    #[inline(always)]
    pub const fn new(input: &'a [u8]) -> Self {
        Self { input, pos: 0 }
    }

    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.pos == self.input.len()
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `rest_spec` proves every index in range"
    )]
    #[inline(always)]
    pub fn rest(&self) -> &'a [u8] {
        &self.input[self.pos..]
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `any_spec` proves every index in range"
    )]
    #[inline(always)]
    pub fn any(&mut self) -> Result<Element<'a>, Error> {
        let tlv = der::read_tlv(self.input, self.pos)?;
        self.pos = tlv.end;
        Ok(Element {
            tag: tlv.tag,
            contents: &self.input[tlv.contents..tlv.end],
            encoding: &self.input[tlv.start..tlv.end],
        })
    }

    #[inline(always)]
    pub fn element(&mut self, tag: Tag) -> Result<Element<'a>, Error> {
        let e = self.any()?;
        if e.tag != tag {
            return Err(Error::Der(DerError::UnexpectedTag));
        }
        Ok(e)
    }

    #[inline(always)]
    pub fn peek_tag(&self) -> Result<Option<Tag>, Error> {
        if self.is_empty() {
            return Ok(None);
        }
        Ok(Some(der::decode_tag(self.input, self.pos)?.0))
    }

    #[inline(always)]
    pub fn optional(&mut self, tag: Tag) -> Result<Option<Element<'a>>, Error> {
        match self.peek_tag()? {
            Some(t) if t == tag => Ok(Some(self.element(tag)?)),
            _ => Ok(None),
        }
    }

    #[inline(always)]
    pub fn finish(&self) -> Result<(), Error> {
        if self.is_empty() {
            Ok(())
        } else {
            Err(Error::Der(DerError::TrailingData))
        }
    }

    #[inline(always)]
    pub fn only(input: &'a [u8], tag: Tag) -> Result<Element<'a>, Error> {
        let mut r = Self::new(input);
        let e = r.element(tag)?;
        r.finish()?;
        Ok(e)
    }
}

#[expect(
    clippy::inline_always,
    reason = "a call per element costs more than the read it makes; inlined, the x509 bench's decode \
              and path rows run fewer instructions"
)]
#[inline(always)]
pub fn integer<'a>(r: &mut Reader<'a>) -> Result<&'a [u8], Error> {
    let e = r.element(der::INTEGER)?;
    der::check_integer(e.contents)?;
    Ok(e.contents)
}

#[expect(
    clippy::inline_always,
    reason = "a call per element costs more than the read it makes; inlined, the x509 bench's decode \
              and path rows run fewer instructions"
)]
#[inline(always)]
pub fn oid<'a>(r: &mut Reader<'a>) -> Result<&'a [u8], Error> {
    let e = r.element(der::OID)?;
    der::check_oid(e.contents)?;
    Ok(e.contents)
}

#[expect(
    clippy::inline_always,
    reason = "a call per element costs more than the read it makes; inlined, the x509 bench's decode \
              and path rows run fewer instructions"
)]
#[inline(always)]
pub fn bit_string<'a>(r: &mut Reader<'a>) -> Result<der::BitString<'a>, Error> {
    let e = r.element(der::BIT_STRING)?;
    Ok(der::decode_bit_string(e.contents)?)
}

#[derive(Clone, Copy, Debug)]
pub struct Elements<'a>(pub(crate) Reader<'a>);

#[expect(
    clippy::inline_always,
    reason = "a call per element costs more than the read it makes; inlined, the x509 bench's decode \
              and path rows run fewer instructions"
)]
impl<'a> Elements<'a> {
    #[inline(always)]
    pub const fn of(contents: &'a [u8]) -> Self {
        Self(Reader::new(contents))
    }

    #[inline(always)]
    pub fn read(&mut self) -> Option<Element<'a>> {
        if self.0.is_empty() {
            return None;
        }
        let e = self.0.any();
        assert!(e.is_ok(), "a list is read again only after it decoded");
        e.ok()
    }
}
