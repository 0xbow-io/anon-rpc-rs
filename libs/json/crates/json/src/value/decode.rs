use std::borrow::Cow;

use super::{Value, number_value};
use crate::error::{Error, Result, Syntax};
use crate::map::{Map, SMALL_MAX};
use crate::number::Num;
use crate::read::{Parser, SkipKey};
use crate::stack::{Stack, WALK_INLINE};

enum Building {
    Array {
        first: bool,
        start: usize,
    },
    Object {
        first: bool,
        skips: bool,
        skipped: bool,
        key: Option<String>,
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
            Some(object) => (!object.contains_key(key)).then_some(0),
            None => {
                crate::map::search_key(self.entries.get(start..).unwrap_or_default(), key).err()
            }
        }
    }

    fn restore(&mut self, (entries, values): (usize, usize), closed: bool) {
        if closed {
            assert_eq!(
                (self.entries.len(), self.values.len()),
                (entries, values),
                "a closed value left members on the scratch stack"
            );
        }
        self.entries.truncate(entries);
        self.values.truncate(values);
    }

    fn insert(
        &mut self,
        (start, slot): (usize, usize),
        large: &mut Option<Box<Map<String, Value>>>,
        key: String,
        item: Value,
    ) {
        assert!(
            start <= self.entries.len(),
            "an object's entries below its start"
        );
        if large.is_none() && self.entries.len() - start == SMALL_MAX {
            *large = Some(Box::new(Map::from_sorted(self.entries.split_off(start))));
        }
        if let Some(object) = large {
            let replaced = object.insert(key, item);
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
        crate::bounded::insert_at(&mut self.entries, start + slot, (key, item));
    }
}

enum Start {
    Scalar(Value),
    Open(Building),
}

pub(crate) fn decode_value(parser: &mut Parser<'_>) -> Result<Value> {
    decode_floats(parser, &mut [].as_slice())
}

pub(crate) fn decode_written(text: &str, floats: &[(usize, f64)]) -> Value {
    let mut parser = Parser::new(text);
    let mut floats = floats;
    match decode_floats(&mut parser, &mut floats) {
        Ok(item) => {
            assert!(floats.is_empty(), "a written float the value left out");
            item
        }
        Err(_) => Value::Null,
    }
}

fn decode_floats(parser: &mut Parser<'_>, floats: &mut &[(usize, f64)]) -> Result<Value> {
    if let Some(walked) = parser.tree() {
        return Ok(walked.take_value());
    }
    let skip = parser.skip_key;
    let frame = match start(parser, floats)? {
        Start::Scalar(item) => return Ok(item),
        Start::Open(frame) => frame,
    };
    let base = parser.open_depth() - 1;
    let members = pool_lens(parser)?;
    let mut frames = Stack::<_, WALK_INLINE>::default();
    frames.push(frame);
    let built = build(parser, &mut frames, (base, skip), floats);
    restore(parser, members, built.is_ok())?;
    match built {
        Ok(item) => Ok(item),
        Err(fault) => Err(unwind(parser, &mut frames, fault)),
    }
}

fn start(parser: &mut Parser<'_>, floats: &mut &[(usize, f64)]) -> Result<Start> {
    Ok(Start::Scalar(match parser.text_peek() {
        None => return Err(parser.eof_value()),
        Some(b'n') => {
            parser.text_eat();
            parser.text_ident(b"ull")?;
            Value::Null
        }
        Some(b't') => {
            parser.text_eat();
            parser.text_ident(b"rue")?;
            Value::Bool(true)
        }
        Some(b'f') => {
            parser.text_eat();
            parser.text_ident(b"alse")?;
            Value::Bool(false)
        }
        Some(b'-' | b'0'..=b'9') => {
            let at = parser.position();
            let mut read = parser.text_number()?;
            if let Some(&(written, float)) = floats.first()
                && written == at
            {
                assert!(
                    matches!(read, Num::F64(_)),
                    "a written float read as an integer"
                );
                *floats = floats.get(1..).unwrap_or_default();
                read = Num::F64(float);
            }
            Value::Number(number_value(read))
        }
        Some(b'"') => Value::String(parser.text_string()?.into_owned()),
        Some(b'[') => {
            parser.text_enter()?;
            return Ok(Start::Open(Building::Array {
                first: true,
                start: pool_lens(parser)?.1,
            }));
        }
        Some(b'{') => {
            parser.text_enter()?;
            return Ok(Start::Open(Building::Object {
                first: true,
                skips: !parser.take_skip().is_none(),
                skipped: false,
                key: None,
                slot: 0,
                start: pool_lens(parser)?.0,
                large: None,
            }));
        }
        Some(_) => return Err(parser.peek_error(Syntax::ExpectedSomeValue)),
    }))
}

fn build(
    parser: &mut Parser<'_>,
    frames: &mut Stack<Building, WALK_INLINE>,
    (base, skip): (u16, SkipKey<'_>),
    floats: &mut &[(usize, f64)],
) -> Result<Value> {
    // Bound: each pass reads text, as asserted below, so the text bounds the walk.
    loop {
        let before = parser.position();
        assert!(
            frames.depth() > 0,
            "the outermost container closed without returning"
        );
        let more = match frames.last_mut() {
            Some(Building::Array { first, .. }) => parser.text_next_element(first)?,
            Some(Building::Object {
                first,
                skips,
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
                let skip = if *skips { skip } else { SkipKey::None };
                if let Some(named) = next_member(parser, first, skip, skipped)? {
                    match slot_of(parser, *start, large.as_deref(), &named)? {
                        Some(place) => *slot = place,
                        None => return Err(Error::duplicate_field(&named)),
                    }
                    *key = Some(named.into_owned());
                }
                key.is_some()
            }
            None => return Err(Error::custom("a value walk ran out of frames")),
        };
        if more {
            match start(parser, floats)? {
                Start::Scalar(item) => attach(frames, parser, item)?,
                Start::Open(frame) => frames.push(frame),
            }
        } else {
            let frame = frames.pop();
            let outermost = frames.depth() == 0;
            let item = match frame {
                Some(Building::Array { start, .. }) => {
                    parser.text_end_array()?;
                    close_array(parser, start, outermost)?
                }
                Some(Building::Object { start, large, .. }) => {
                    parser.text_end_object()?;
                    close_object(parser, start, large, outermost)?
                }
                None => return Err(Error::custom("a value walk ran out of frames")),
            };
            if outermost {
                assert_eq!(base, parser.open_depth());
                return Ok(item);
            }
            attach(frames, parser, item)?;
        }
        assert!(parser.position() > before, "a build pass read no text");
        assert_eq!(base + frames.depth(), parser.open_depth());
    }
}

fn next_member<'a>(
    parser: &mut Parser<'a>,
    first: &mut bool,
    skip: SkipKey<'_>,
    skipped: &mut bool,
) -> Result<Option<Cow<'a, str>>> {
    // Bound: each pass reads one member of the input, which holds finitely many.
    while let Some(key) = parser.text_next_key(first)? {
        if !skip.is_none() && skip.pass(parser, &key, skipped)? {
            continue;
        }
        parser.text_colon()?;
        return Ok(Some(key));
    }
    Ok(None)
}

fn pool_lens(parser: &mut Parser<'_>) -> Result<(usize, usize)> {
    match parser.pools() {
        Ok(pools) => Ok((pools.entries.len(), pools.values.len())),
        Err(error) => Err(error),
    }
}

fn restore(parser: &mut Parser<'_>, members: (usize, usize), closed: bool) -> Result<()> {
    match parser.pools() {
        Ok(pools) => {
            pools.restore(members, closed);
            Ok(())
        }
        Err(error) => Err(error),
    }
}

fn slot_of(
    parser: &mut Parser<'_>,
    start: usize,
    large: Option<&Map<String, Value>>,
    key: &str,
) -> Result<Option<usize>> {
    match parser.pools() {
        Ok(pools) => Ok(pools.slot(start, large, key)),
        Err(error) => Err(error),
    }
}

fn attach(
    frames: &mut Stack<Building, WALK_INLINE>,
    parser: &mut Parser<'_>,
    item: Value,
) -> Result<()> {
    match parser.pools() {
        Ok(pools) => {
            attach_to(frames, pools, item);
            Ok(())
        }
        Err(error) => Err(error),
    }
}

fn attach_to(frames: &mut Stack<Building, WALK_INLINE>, pools: &mut Pools, item: Value) {
    match frames.last_mut() {
        Some(Building::Array { .. }) => pools.values.push(item),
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
                pools.insert((*start, *slot), large, key, item);
            }
        }
        None => assert!(frames.depth() > 0, "a value was read outside a container"),
    }
}

fn takes_stack(outermost: bool, start: usize, len: usize, capacity: usize) -> bool {
    outermost && start == 0 && capacity <= len.saturating_mul(2).max(4)
}

fn close_array(parser: &mut Parser<'_>, start: usize, outermost: bool) -> Result<Value> {
    match parser.pools() {
        Ok(pools) => Ok(close_array_in(pools, start, outermost)),
        Err(error) => Err(error),
    }
}

fn close_array_in(pools: &mut Pools, start: usize, outermost: bool) -> Value {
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
    parser: &mut Parser<'_>,
    start: usize,
    large: Option<Box<Map<String, Value>>>,
    outermost: bool,
) -> Result<Value> {
    match parser.pools() {
        Ok(pools) => Ok(close_object_in(pools, start, large, outermost)),
        Err(error) => Err(error),
    }
}

fn close_object_in(
    pools: &mut Pools,
    start: usize,
    large: Option<Box<Map<String, Value>>>,
    outermost: bool,
) -> Value {
    if let Some(object) = large {
        return Value::Object(*object);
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
    frames: &mut Stack<Building, WALK_INLINE>,
    mut fault: Error,
) -> Error {
    // Bound: each pass pops a frame, of at most `DEPTH_MAX`.
    while let Some(frame) = frames.pop() {
        fault = match frame {
            Building::Array { .. } => parser.failed_in_array(fault),
            Building::Object { .. } => parser.failed_in_object(fault),
        };
    }
    fault
}
