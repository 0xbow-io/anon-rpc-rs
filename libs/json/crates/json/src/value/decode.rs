use std::borrow::Cow;

use super::{Value, number_value};
use crate::error::{Error, Result, Syntax};
use crate::map::{Map, SMALL_MAX};
use crate::number::Num;
use crate::read::{Parser, SkipKey, Text};
use crate::stack::{Stack, WALK_INLINE};
use crate::tree::Tree;

enum Building<'a> {
    Array {
        first: bool,
        start: usize,
    },
    Object {
        first: bool,
        skip: SkipKey<'a>,
        skipped: bool,
        key: Option<Cow<'a, str>>,
        slot: usize,
        start: usize,
        large: Option<Box<Map<String, Value>>>,
    },
}

#[derive(Default)]
pub(crate) struct Pools {
    entries: Vec<(String, Value)>,
    values: Vec<Value>,
}

impl Pools {
    pub(crate) const fn new() -> Self {
        Self {
            entries: Vec::new(),
            values: Vec::new(),
        }
    }

    #[inline]
    pub(crate) fn hold_nothing(&self) -> bool {
        self.entries.capacity() == 0 && self.values.capacity() == 0
    }

    fn slot(&self, start: usize, large: Option<&Map<String, Value>>, key: &str) -> Option<usize> {
        match large {
            Some(map) => (!map.contains_key(key)).then_some(0),
            None => {
                crate::map::search_key(self.entries.get(start..).unwrap_or_default(), key).err()
            }
        }
    }

    fn insert(
        &mut self,
        (start, slot): (usize, usize),
        large: &mut Option<Box<Map<String, Value>>>,
        key: String,
        value: Value,
    ) {
        assert!(
            start <= self.entries.len(),
            "an object's entries below its start"
        );
        if large.is_none() && self.entries.len() - start == SMALL_MAX {
            *large = Some(Box::new(self.entries.drain(start..).collect()));
        }
        if let Some(map) = large {
            let replaced = map.insert(key, value);
            assert!(replaced.is_none(), "an object took a repeated key");
            return;
        }
        let region = self.entries.get(start..).unwrap_or_default();
        assert!(
            slot <= region.len(),
            "an entry's place past the object's entries"
        );
        #[cfg(feature = "invariant-checks")]
        assert_eq!(
            crate::map::search_key(region, &key),
            Err(slot),
            "an entry's place moved while its value was read"
        );
        self.entries.insert(start + slot, (key, value));
    }
}

enum Start<'a> {
    Scalar(Value),
    Open(Building<'a>),
}

pub(crate) fn decode_value(parser: &mut Parser<'_>) -> Result<Value> {
    decode_floats(parser, &mut [].as_slice())
}

pub(crate) fn decode_written(text: &str, floats: &[(usize, f64)]) -> Value {
    let mut parser = Parser::new(text);
    let mut floats = floats;
    match decode_floats(&mut parser, &mut floats) {
        Ok(value) => {
            assert!(floats.is_empty(), "a written float the value left out");
            value
        }
        Err(_) => Value::Null,
    }
}

fn decode_floats(parser: &mut Parser<'_>, floats: &mut &[(usize, f64)]) -> Result<Value> {
    let Some(mut text) = parser.text() else {
        return Ok(parser.tree().map_or(Value::Null, Tree::take_value));
    };
    let parser = &mut text;
    let frame = match start(parser, floats)? {
        Start::Scalar(value) => return Ok(value),
        Start::Open(frame) => frame,
    };
    let base = parser.open_depth() - 1;
    let members = (parser.pools()?.entries.len(), parser.pools()?.values.len());
    let mut stack = Stack::<_, WALK_INLINE>::default();
    stack.push(frame);
    let built = build(parser, &mut stack, base, floats);
    let pools = parser.pools()?;
    if built.is_ok() {
        assert_eq!(
            (pools.entries.len(), pools.values.len()),
            members,
            "a closed value left members on the scratch stack"
        );
    }
    pools.entries.truncate(members.0);
    pools.values.truncate(members.1);
    match built {
        Ok(value) => Ok(value),
        Err(error) => Err(unwind(parser, &mut stack, error)),
    }
}

fn start<'a>(parser: &mut Text<'_, 'a>, floats: &mut &[(usize, f64)]) -> Result<Start<'a>> {
    Ok(Start::Scalar(match parser.peek() {
        None => return Err(parser.eof_value()),
        Some(b'n') => {
            parser.eat();
            parser.ident(b"ull")?;
            Value::Null
        }
        Some(b't') => {
            parser.eat();
            parser.ident(b"rue")?;
            Value::Bool(true)
        }
        Some(b'f') => {
            parser.eat();
            parser.ident(b"alse")?;
            Value::Bool(false)
        }
        Some(b'-' | b'0'..=b'9') => {
            let at = parser.position();
            let read = parser.number()?;
            Value::Number(number_value(match floats.split_first() {
                Some((&(written, float), rest)) if written == at => {
                    assert!(
                        matches!(read, Num::F64(_)),
                        "a written float read as an integer"
                    );
                    *floats = rest;
                    Num::F64(float)
                }
                _ => read,
            }))
        }
        Some(b'"') => Value::String(parser.string()?.into_owned()),
        Some(b'[') => {
            parser.enter()?;
            return Ok(Start::Open(Building::Array {
                first: true,
                start: parser.pools()?.values.len(),
            }));
        }
        Some(b'{') => {
            parser.enter()?;
            return Ok(Start::Open(Building::Object {
                first: true,
                skip: parser.take_skip(),
                skipped: false,
                key: None,
                slot: 0,
                start: parser.pools()?.entries.len(),
                large: None,
            }));
        }
        Some(_) => return Err(parser.peek_error(Syntax::ExpectedSomeValue)),
    }))
}

fn build<'a>(
    parser: &mut Text<'_, 'a>,
    stack: &mut Stack<Building<'a>, WALK_INLINE>,
    base: u16,
    floats: &mut &[(usize, f64)],
) -> Result<Value> {
    // Bound: each pass reads text, as asserted below, so the text bounds the walk.
    loop {
        let before = parser.position();
        assert!(
            stack.depth() > 0,
            "the outermost container closed without returning"
        );
        let more = match stack.last_mut() {
            Some(Building::Array { first, .. }) => parser.next_element(first)?,
            Some(Building::Object {
                first,
                skip,
                skipped,
                key,
                slot,
                start,
                large,
            }) => {
                assert!(
                    key.is_none(),
                    "an object read a key before the last one's value"
                );
                *key = next_member(parser, first, *skip, skipped)?;
                if let Some(named) = key.as_deref() {
                    match parser.pools()?.slot(*start, large.as_deref(), named) {
                        Some(place) => *slot = place,
                        None => return Err(Error::duplicate_field(named)),
                    }
                }
                key.is_some()
            }
            None => return Err(Error::custom("a value walk ran out of frames")),
        };
        if more {
            match start(parser, floats)? {
                Start::Scalar(value) => attach(stack, parser.pools()?, value),
                Start::Open(frame) => stack.push(frame),
            }
        } else {
            let frame = stack.pop();
            let outermost = stack.depth() == 0;
            let value = match frame {
                Some(Building::Array { start, .. }) => {
                    parser.end_array()?;
                    close_array(parser.pools()?, start, outermost)
                }
                Some(Building::Object { start, large, .. }) => {
                    parser.end_object()?;
                    close_object(parser.pools()?, start, large, outermost)
                }
                None => return Err(Error::custom("a value walk ran out of frames")),
            };
            if outermost {
                assert_eq!(base, parser.open_depth());
                return Ok(value);
            }
            attach(stack, parser.pools()?, value);
        }
        assert!(parser.position() > before, "a build pass read no text");
        assert_eq!(base + stack.depth(), parser.open_depth());
    }
}

fn next_member<'a>(
    parser: &mut Text<'_, 'a>,
    first: &mut bool,
    skip: SkipKey<'_>,
    skipped: &mut bool,
) -> Result<Option<Cow<'a, str>>> {
    // Bound: each pass reads one member of the input, which holds finitely many.
    while let Some(key) = parser.next_key(first)? {
        if !skip.is_none() && skip.pass(parser, &key, skipped)? {
            continue;
        }
        parser.colon()?;
        return Ok(Some(key));
    }
    Ok(None)
}

fn attach(stack: &mut Stack<Building<'_>, WALK_INLINE>, pools: &mut Pools, value: Value) {
    match stack.last_mut() {
        Some(Building::Array { .. }) => pools.values.push(value),
        Some(Building::Object {
            key,
            slot,
            start,
            large,
            ..
        }) => {
            let key = key.take();
            assert!(key.is_some(), "an object's value was read before its key");
            if let Some(key) = key {
                pools.insert((*start, *slot), large, key.into_owned(), value);
            }
        }
        None => assert!(stack.depth() > 0, "a value was read outside a container"),
    }
}

fn takes_stack(outermost: bool, start: usize, len: usize, capacity: usize) -> bool {
    outermost && start == 0 && capacity <= len.saturating_mul(2).max(4)
}

fn close_array(pools: &mut Pools, start: usize, outermost: bool) -> Value {
    assert!(
        start <= pools.values.len(),
        "an array's elements below its start"
    );
    let len = pools.values.len() - start;
    if takes_stack(outermost, start, len, pools.values.capacity()) {
        return Value::Array(std::mem::take(&mut pools.values));
    }
    Value::Array(pools.values.split_off(start))
}

fn close_object(
    pools: &mut Pools,
    start: usize,
    large: Option<Box<Map<String, Value>>>,
    outermost: bool,
) -> Value {
    if let Some(map) = large {
        return Value::Object(*map);
    }
    assert!(
        start <= pools.entries.len(),
        "an object's entries below its start"
    );
    let len = pools.entries.len() - start;
    if takes_stack(outermost, start, len, pools.entries.capacity()) {
        return Value::Object(Map::from_sorted(std::mem::take(&mut pools.entries)));
    }
    Value::Object(Map::from_sorted(pools.entries.split_off(start)))
}

#[cold]
fn unwind(
    parser: &mut Parser<'_>,
    stack: &mut Stack<Building<'_>, WALK_INLINE>,
    mut error: Error,
) -> Error {
    // Bound: each pass pops a frame, of at most `DEPTH_MAX`.
    while let Some(frame) = stack.pop() {
        error = match frame {
            Building::Array { .. } => parser.failed_in_array(error),
            Building::Object { .. } => parser.failed_in_object(error),
        };
    }
    error
}
