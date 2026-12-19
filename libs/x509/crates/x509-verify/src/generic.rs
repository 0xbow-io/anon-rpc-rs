use crate::der::{
    BitString, Class, DateTime, DerError, MAX_DEPTH, MAX_ELEMENTS, Tag, check_integer, check_oid,
    check_relative_oid, check_string, decode_bit_string, decode_boolean, decode_generalized_time,
    decode_null, decode_utc_time, is_string_type, padded_le, read_tlv,
};
use crate::reader::Element;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Primitive<'a> {
    Boolean(bool),
    Integer(&'a [u8]),
    BitString(BitString<'a>),
    OctetString(&'a [u8]),
    Null,
    Oid(&'a [u8]),
    RelativeOid(&'a [u8]),
    UtcTime(DateTime),
    GeneralizedTime(DateTime),
    String(u32, &'a [u8]),
    Other(&'a [u8]),
}

pub trait Visitor {
    fn primitive(&mut self, tag: Tag, value: Primitive<'_>);
    fn open(&mut self, tag: Tag);
    fn close(&mut self);
}

pub struct Check;

impl Visitor for Check {
    fn primitive(&mut self, _: Tag, _: Primitive<'_>) {}
    fn open(&mut self, _: Tag) {}
    fn close(&mut self) {}
}

fn primitive_only(number: u32) -> bool {
    matches!(number, 1..=6 | 10 | 13 | 23 | 24) || is_string_type(number)
}

fn decode_universal(tag: Tag, contents: &[u8]) -> Result<Primitive<'_>, DerError> {
    Ok(match tag.number {
        1 => Primitive::Boolean(decode_boolean(contents)?),
        2 => {
            check_integer(contents)?;
            Primitive::Integer(contents)
        }
        3 => Primitive::BitString(decode_bit_string(contents)?),
        4 => Primitive::OctetString(contents),
        5 => {
            decode_null(contents)?;
            Primitive::Null
        }
        6 => {
            check_oid(contents)?;
            Primitive::Oid(contents)
        }
        10 => {
            check_integer(contents)?;
            Primitive::Other(contents)
        }
        13 => {
            check_relative_oid(contents)?;
            Primitive::RelativeOid(contents)
        }
        23 => Primitive::UtcTime(decode_utc_time(contents)?),
        24 => Primitive::GeneralizedTime(decode_generalized_time(contents)?),
        n => match check_string(n, contents) {
            Some(result) => {
                result?;
                Primitive::String(n, contents)
            }
            None => Primitive::Other(contents),
        },
    })
}

#[derive(Clone, Copy)]
struct Frame {
    end: usize,
    remaining: usize,
    set: bool,
    previous: Option<(usize, usize)>,
    unsorted: bool,
}

const EMPTY_FRAME: Frame = Frame {
    end: 0,
    remaining: 0,
    set: false,
    previous: None,
    unsorted: false,
};

struct Stack {
    frames: [Frame; MAX_DEPTH],
    len: usize,
}

impl Stack {
    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `decode_with_spec` proves every index in range"
    )]
    fn claim(&mut self, top: usize) -> Result<usize, DerError> {
        if self.len == 0 {
            return Ok(top);
        }
        let frame = &mut self.frames[self.len - 1];
        if frame.remaining == 0 {
            return Err(DerError::TooManyElements);
        }
        frame.remaining -= 1;
        Ok(frame.end)
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "Lean: `decode_with_spec` proves every index in range"
    )]
    fn finished(&mut self, input: &[u8], start: usize, end: usize) {
        if self.len == 0 {
            return;
        }
        let frame = &mut self.frames[self.len - 1];
        if frame.set
            && let Some((p0, p1)) = frame.previous
            && !padded_le(&input[p0..p1], &input[start..end])
        {
            frame.unsorted = true;
        }
        frame.previous = Some((start, end));
    }
}

pub fn decode(input: &[u8]) -> Result<(), DerError> {
    decode_with(input, &mut Check)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `decode_with_spec` proves every index in range"
)]
pub fn decode_with<V: Visitor>(input: &[u8], visitor: &mut V) -> Result<(), DerError> {
    if lone_primitive(input, visitor)? {
        return Ok(());
    }
    let mut stack = Stack {
        frames: [EMPTY_FRAME; MAX_DEPTH],
        len: 0,
    };
    let mut pos = 0;
    let mut started = false;
    // Bound: each pass reads an element, which takes at least two octets, or closes a frame
    // opened by one, so there are at most `input.len()` passes.
    loop {
        if stack.len > 0 {
            let frame = stack.frames[stack.len - 1];
            if pos == frame.end {
                if frame.unsorted {
                    return Err(DerError::SetOfUnsorted);
                }
                visitor.close();
                stack.len -= 1;
                continue;
            }
        } else if started {
            break;
        }
        started = true;
        step(input, &mut stack, &mut pos, visitor)?;
    }
    if pos != input.len() {
        return Err(DerError::TrailingData);
    }
    Ok(())
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `lone_primitive_spec` proves every index in range"
)]
fn lone_primitive<V: Visitor>(input: &[u8], visitor: &mut V) -> Result<bool, DerError> {
    let tlv = read_tlv(input, 0)?;
    if tlv.end != input.len() {
        return Ok(false);
    }
    primitive(tlv.tag, &input[tlv.contents..tlv.end], visitor)
}

fn primitive<V: Visitor>(tag: Tag, contents: &[u8], visitor: &mut V) -> Result<bool, DerError> {
    let universal = tag.class == Class::Universal;
    if tag.constructed || (universal && matches!(tag.number, 0 | 16 | 17)) {
        return Ok(false);
    }
    let value = if universal {
        decode_universal(tag, contents)?
    } else {
        Primitive::Other(contents)
    };
    visitor.primitive(tag, value);
    Ok(true)
}

pub fn decode_element(e: &Element<'_>) -> Result<(), DerError> {
    if primitive(e.tag, e.contents, &mut Check)? {
        return Ok(());
    }
    decode(e.encoding)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `walk_top` proves every index in range"
)]
fn step<V: Visitor>(
    input: &[u8],
    stack: &mut Stack,
    pos: &mut usize,
    visitor: &mut V,
) -> Result<(), DerError> {
    let limit = stack.claim(input.len())?;
    if stack.len == MAX_DEPTH {
        return Err(DerError::DepthExceeded);
    }
    let tlv = read_tlv(&input[..limit], *pos)?;
    let tag = tlv.tag;
    if primitive(tag, &input[tlv.contents..tlv.end], visitor)? {
        stack.finished(input, tlv.start, tlv.end);
        *pos = tlv.end;
        return Ok(());
    }
    check_open(tag)?;
    stack.finished(input, tlv.start, tlv.end);
    stack.frames[stack.len] = Frame {
        end: tlv.end,
        remaining: MAX_ELEMENTS,
        set: tag.number == 17 && tag.class == Class::Universal,
        previous: None,
        unsorted: false,
    };
    stack.len += 1;
    visitor.open(tag);
    *pos = tlv.contents;
    Ok(())
}

fn check_open(tag: Tag) -> Result<(), DerError> {
    if tag.class != Class::Universal {
        return Ok(());
    }
    if tag.number == 0 {
        return Err(DerError::UnexpectedTag);
    }
    if tag.number == 16 || tag.number == 17 {
        if tag.constructed {
            Ok(())
        } else {
            Err(DerError::PrimitiveForm)
        }
    } else if primitive_only(tag.number) {
        Err(DerError::ConstructedForm)
    } else {
        Ok(())
    }
}
