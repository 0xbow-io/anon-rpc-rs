use std::borrow::Cow;

use crate::error::{Error, Result, Syntax, Unexpected};
use crate::number::Num;
use crate::read::{KeyIs, Parser, SkipKey, predicted_name};
use crate::value::Value;

const FIELDS_MAX: usize = 128;

fn field_bit(index: usize) -> u128 {
    assert!(
        index < FIELDS_MAX,
        "a derived struct's field index past 128"
    );
    1_u128 << index
}

pub trait Decode: Sized {
    fn decode(parser: &mut Parser<'_>) -> Result<Self>;

    fn absent(field: &'static str) -> Result<Self> {
        Err(Error::missing_field(field))
    }

    const FIELDS: Option<&'static [&'static str]> = None;

    fn decode_flattened(parser: &mut Parser<'_>) -> Result<Self> {
        Self::decode(parser)
    }

    #[doc(hidden)]
    #[inline]
    fn decode_value_whole(whole: Value) -> std::result::Result<Result<Self>, Value> {
        Err(whole)
    }

    #[doc(hidden)]
    #[inline]
    fn decode_text_whole(src: &str) -> Option<Self> {
        let _ = src;
        None
    }
}

#[derive(Debug)]
pub struct StructShape {
    pub expecting: &'static str,
    pub fields: &'static [&'static str],
    pub expected: &'static [&'static str],
    pub index: fn(&str) -> Option<usize>,
    pub deny_unknown_fields: bool,
}

#[derive(Debug)]
pub struct ExternalShape {
    pub variants: &'static [&'static str],
    pub index: fn(&str) -> Option<usize>,
}

#[derive(Debug)]
pub struct TaggedShape {
    pub expecting: &'static str,
    pub tag: &'static str,
    pub variants: &'static [&'static str],
    pub count: usize,
    pub index: fn(&str) -> Option<usize>,
}

#[derive(Debug)]
pub struct AdjacentShape {
    pub expecting: &'static str,
    pub tag: &'static str,
    pub content: &'static str,
    pub keys: &'static str,
    pub variants: &'static [&'static str],
    pub index: fn(&str) -> Option<usize>,
    pub deny_unknown_fields: bool,
}

#[inline]
fn open_object(parser: &mut Parser<'_>, expecting: &str) -> Result<()> {
    match parser.peek() {
        Some(b'{') => parser.enter(),
        Some(_) => Err(parser.invalid_type(expecting)),
        None => Err(parser.eof_value()),
    }
}

fn pass_over(parser: &mut Parser<'_>) -> Result<()> {
    if parser.strict {
        parser.check_value()
    } else {
        parser.skip_value()
    }
}

pub trait Fields<'a> {
    fn expecting(&self) -> &str;
    fn names(&self) -> &'static [&'static str];
    fn deny_unknown_fields(&self) -> bool;
    fn index(&self, key: &str) -> Option<usize>;
    fn field(&mut self, parser: &mut Parser<'a>, index: usize) -> Result<()>;
    #[cold]
    fn unknown_field(&self, key: &str) -> Error {
        Error::unknown_field(key, self.names())
    }
    #[cold]
    fn duplicate_field(&self, index: usize) -> Error {
        Error::duplicate_field(self.names().get(index).copied().unwrap_or_default())
    }
}

pub trait Elements<'a> {
    fn element(&mut self, parser: &mut Parser<'a>, index: usize) -> Result<()>;
}

struct ByShape<'s, 'f, 'a> {
    shape: &'s StructShape,
    field: &'f mut dyn FnMut(&mut Parser<'a>, usize) -> Result<()>,
}

impl<'a> Fields<'a> for ByShape<'_, '_, 'a> {
    #[inline]
    fn expecting(&self) -> &str {
        self.shape.expecting
    }

    #[inline]
    fn names(&self) -> &'static [&'static str] {
        self.shape.fields
    }

    #[inline]
    fn unknown_field(&self, key: &str) -> Error {
        Error::unknown_field(key, self.shape.expected)
    }

    #[inline]
    fn deny_unknown_fields(&self) -> bool {
        self.shape.deny_unknown_fields
    }

    #[inline]
    fn index(&self, key: &str) -> Option<usize> {
        (self.shape.index)(key)
    }

    #[inline]
    fn field(&mut self, parser: &mut Parser<'a>, index: usize) -> Result<()> {
        (self.field)(parser, index)
    }
}

struct ByIndex<'f, 'a>(&'f mut dyn FnMut(&mut Parser<'a>, usize) -> Result<()>);

impl<'a> Elements<'a> for ByIndex<'_, 'a> {
    #[inline]
    fn element(&mut self, parser: &mut Parser<'a>, index: usize) -> Result<()> {
        (self.0)(parser, index)
    }
}

struct InOrder<'f, 'a>(&'f mut dyn FnMut(&mut Parser<'a>) -> Result<()>);

impl<'a> Elements<'a> for InOrder<'_, 'a> {
    #[inline]
    fn element(&mut self, parser: &mut Parser<'a>, _: usize) -> Result<()> {
        (self.0)(parser)
    }
}

#[inline]
pub fn decode_struct<'a>(
    parser: &mut Parser<'a>,
    shape: &StructShape,
    field: &mut dyn FnMut(&mut Parser<'a>, usize) -> Result<()>,
) -> Result<()> {
    decode_struct_into(parser, &mut ByShape { shape, field })
}

#[inline]
pub fn decode_struct_into<'a, F: Fields<'a>>(
    parser: &mut Parser<'a>,
    fields: &mut F,
) -> Result<()> {
    if parser.is_value() {
        return struct_from_value(parser, fields);
    }
    struct_from_text(parser, fields)
}

pub struct KeyField {
    pub words: [[u8; 8]; 2],
    pub len: u8,
    pub sorted_next: u8,
    pub sorted_rank: u8,
}

#[derive(Clone, Copy)]
pub struct StructTable<'t> {
    pub expecting: &'t str,
    pub keys: &'t str,
    pub key_ends: &'t [u16],
    pub key_fields: &'t [u8],
    pub deny_unknown_fields: bool,
    pub order: &'t [KeyField],
    pub names_only: bool,
}

impl<'t> StructTable<'t> {
    #[must_use]
    #[inline]
    pub fn index(self, key: &str) -> Option<usize> {
        self.index_bytes(key.as_bytes())
    }

    #[must_use]
    #[inline(never)]
    pub fn index_bytes(self, key: &[u8]) -> Option<usize> {
        let keys = self.keys.as_bytes();
        let mut start = 0;
        let mut at = 0;
        // Bound: one pass per key of the table.
        while let Some(&end) = self.key_ends.get(at) {
            let end = usize::from(end);
            if end - start == key.len() && same_bytes(keys, start, key) {
                #[expect(clippy::manual_map, reason = "Aeneas takes a match, not a closure")]
                return match self.key_fields.get(at) {
                    Some(&field) => Some(usize::from(field)),
                    None => None,
                };
            }
            start = end;
            at += 1;
        }
        None
    }

    pub(crate) fn key(self, at: usize) -> Option<&'t str> {
        let end = usize::from(*self.key_ends.get(at)?);
        let start = match at.checked_sub(1) {
            Some(before) => usize::from(*self.key_ends.get(before)?),
            None => 0,
        };
        self.keys.get(start..end)
    }

    #[cold]
    fn unknown_field(self, key: &str) -> Error {
        let mut names = Vec::new();
        // Bound: one pass per key of the table.
        for at in 0..self.key_ends.len() {
            names.extend(self.key(at));
        }
        Error::unknown_field(key, &names)
    }

    fn sorted(self, last: Option<usize>, index: usize) -> Option<bool> {
        let rank = self.rank(index);
        match last {
            Some(last) => match (index > last, rank > self.rank(last)) {
                (true, false) => Some(false),
                (false, true) => Some(true),
                _ => None,
            },
            None => match (index == 0, rank == 0) {
                (true, false) => Some(false),
                (false, true) => Some(true),
                _ => None,
            },
        }
    }

    fn rank(self, field: usize) -> usize {
        match self.order.get(field) {
            Some(field) => usize::from(field.sorted_rank),
            None => usize::MAX,
        }
    }
}

fn same_bytes(keys: &[u8], start: usize, key: &[u8]) -> bool {
    let mut at = 0;
    // Bound: one pass per byte of `key`.
    while let Some(&byte) = key.get(at) {
        if keys.get(start + at).copied() != Some(byte) {
            return false;
        }
        at += 1;
    }
    true
}

#[inline]
pub fn decode_struct_ordered<'a>(
    parser: &mut Parser<'a>,
    shape: &StructShape,
    table: &'static StructTable<'static>,
    field: &mut dyn FnMut(&mut Parser<'a>, usize) -> Result<()>,
) -> Result<()> {
    let fields = &mut ByShape { shape, field };
    if parser.is_value() {
        return struct_from_value(parser, fields);
    }
    ordered_from_text(parser, fields, *table)
}

pub trait FieldSlots<'a> {
    fn field(&mut self, parser: &mut Parser<'a>, index: usize) -> Result<()>;
}

pub trait SlotsTable {
    const TABLE: StructTable<'static>;
}

#[inline]
pub fn decode_members<'a, S: FieldSlots<'a> + ?Sized>(
    parser: &mut Parser<'a>,
    slots: &mut S,
    table: &StructTable<'static>,
) -> Result<()> {
    if parser.is_value() {
        return members_from_value(parser, slots, table);
    }
    open_text_object(parser, table.expecting)?;
    let skip = parser.take_skip();
    let read = read_members(parser, slots, *table, skip);
    close_text_object(parser, read)
}

#[inline]
pub fn decode_slots<'a, S: FieldSlots<'a> + SlotsTable>(
    parser: &mut Parser<'a>,
    slots: &mut S,
) -> Result<()> {
    #[cfg(not(target_family = "wasm"))]
    return decode_members(parser, slots, &S::TABLE);
    #[cfg(target_family = "wasm")]
    return decode_members::<dyn FieldSlots<'a>>(parser, slots, &S::TABLE);
}

#[inline]
fn members_from_value<'a, S: FieldSlots<'a> + ?Sized>(
    parser: &mut Parser<'a>,
    slots: &mut S,
    table: &StructTable<'static>,
) -> Result<()> {
    struct_from_value::<dyn Fields<'a>>(parser, &mut ByTable { table, slots })
}

struct ByTable<'t, 'f, S: ?Sized> {
    table: &'t StructTable<'static>,
    slots: &'f mut S,
}

impl<'a, S: FieldSlots<'a> + ?Sized> Fields<'a> for ByTable<'_, '_, S> {
    #[inline]
    fn expecting(&self) -> &str {
        self.table.expecting
    }

    #[inline]
    fn names(&self) -> &'static [&'static str] {
        &[]
    }

    #[inline]
    fn deny_unknown_fields(&self) -> bool {
        self.table.deny_unknown_fields
    }

    #[inline]
    fn index(&self, key: &str) -> Option<usize> {
        self.table.index(key)
    }

    #[inline]
    fn field(&mut self, parser: &mut Parser<'a>, index: usize) -> Result<()> {
        self.slots.field(parser, index)
    }

    #[inline]
    fn unknown_field(&self, key: &str) -> Error {
        self.table.unknown_field(key)
    }

    #[inline]
    fn duplicate_field(&self, index: usize) -> Error {
        Error::duplicate_field(&predicted_name(*self.table, index))
    }
}

#[inline]
fn read_members<'a, S: FieldSlots<'a> + ?Sized>(
    parser: &mut Parser<'a>,
    slots: &mut S,
    table: StructTable<'_>,
    skip: SkipKey<'_>,
) -> Result<()> {
    let mut members = Members::new();
    // Bound: each pass reads a member of the object's text or ends at its close.
    loop {
        let index = members.next(parser, table, skip)?;
        if index == MEMBERS_END {
            return Ok(());
        }
        fill(parser, slots, index)?;
    }
}

#[inline]
fn fill<'a, S: FieldSlots<'a> + ?Sized>(
    parser: &mut Parser<'a>,
    slots: &mut S,
    index: usize,
) -> Result<()> {
    slots.field(parser, index)?;
    parser.step_out();
    Ok(())
}

const MEMBERS_END: usize = usize::MAX;

struct Members {
    seen: u128,
    first: bool,
    skipped: bool,
    next: usize,
    sorted: bool,
    last: Option<usize>,
}

impl Members {
    const fn new() -> Self {
        Self {
            seen: 0,
            first: true,
            skipped: false,
            next: 0,
            sorted: false,
            last: None,
        }
    }

    #[expect(
        clippy::inline_always,
        reason = "the predicted key's read in each struct's loop costs no call; a call costs 2%"
    )]
    #[inline(always)]
    fn next(
        &mut self,
        parser: &mut Parser<'_>,
        table: StructTable<'_>,
        skip: SkipKey<'_>,
    ) -> Result<usize> {
        if skip.is_none()
            && self.next < table.order.len()
            && self.seen & field_bit(self.next) == 0
            && !parser.tracks_ignored()
            && parser.text_predicted(self.first, table, self.next)
        {
            let index = self.next;
            self.first = false;
            self.found(table, index);
            return Ok(index);
        }
        self.next_read(parser, table, skip)
    }

    #[inline(never)]
    fn next_read(
        &mut self,
        parser: &mut Parser<'_>,
        table: StructTable<'_>,
        skip: SkipKey<'_>,
    ) -> Result<usize> {
        if skip.is_none() && !table.order.is_empty() {
            self.next_ordered(parser, table)
        } else {
            self.next_any(parser, table, skip)
        }
    }

    fn next_any(
        &mut self,
        parser: &mut Parser<'_>,
        table: StructTable<'_>,
        skip: SkipKey<'_>,
    ) -> Result<usize> {
        // Bound: each pass reads a key's text or ends at the object's close.
        while let Some(key) = parser.text_next_key(&mut self.first)? {
            if !skip.is_none() && skip.pass(parser, &key, &mut self.skipped)? {
                continue;
            }
            if let Some(index) = table.index(&key) {
                self.see(&key, index)?;
                parser.text_colon()?;
                parser.enter_key(&key);
                return Ok(index);
            }
            pass_unknown(parser, table, &key)?;
        }
        Ok(MEMBERS_END)
    }

    fn next_ordered(&mut self, parser: &mut Parser<'_>, table: StructTable<'_>) -> Result<usize> {
        // Bound: each pass reads a key's text or ends at the object's close.
        loop {
            let key = match parser.text_key_is(self.first, table, self.next) {
                KeyIs::End => return Ok(MEMBERS_END),
                KeyIs::Hit => {
                    self.first = false;
                    let index = self.next;
                    if self.seen & field_bit(index) != 0 {
                        return Err(Error::duplicate_field(&predicted_name(table, index)));
                    }
                    self.found(table, index);
                    parser.text_colon()?;
                    parser.enter_predicted(table, index);
                    return Ok(index);
                }
                KeyIs::Other => {
                    self.first = false;
                    parser.text_string()?
                }
                KeyIs::Unread => match parser.text_next_key(&mut self.first)? {
                    Some(key) => key,
                    None => return Ok(MEMBERS_END),
                },
            };
            if let Some(index) = table.index(&key) {
                if let Some(now) = table.sorted(self.last, index) {
                    self.sorted = now;
                }
                self.see(&key, index)?;
                self.found(table, index);
                parser.text_colon()?;
                parser.enter_key(&key);
                return Ok(index);
            }
            pass_unknown(parser, table, &key)?;
        }
    }

    #[inline]
    fn see(&mut self, key: &str, index: usize) -> Result<()> {
        let bit = field_bit(index);
        if self.seen & bit != 0 {
            return Err(Error::duplicate_field(key));
        }
        self.seen |= bit;
        Ok(())
    }

    #[inline]
    fn found(&mut self, table: StructTable<'_>, index: usize) {
        self.seen |= field_bit(index);
        self.last = Some(index);
        self.next = if self.sorted || index + 1 == table.order.len() {
            match table.order.get(index) {
                Some(field) => usize::from(field.sorted_next),
                None => usize::MAX,
            }
        } else {
            index + 1
        };
    }
}

fn pass_unknown(parser: &mut Parser<'_>, table: StructTable<'_>, key: &str) -> Result<()> {
    if table.deny_unknown_fields {
        return Err(table.unknown_field(key));
    }
    parser.text_colon()?;
    parser.passed_over(key);
    pass_over(parser)
}

#[inline(never)]
fn struct_from_value<'a, F: Fields<'a> + ?Sized>(
    parser: &mut Parser<'a>,
    fields: &mut F,
) -> Result<()> {
    if parser.skip_key.is_none() && !parser.tracks_ignored() {
        if let Some(entries) = parser
            .tree()
            .and_then(crate::tree::Tree::take_if_small_object)
        {
            return struct_from_small(parser, fields, entries);
        }
        if let Some(entries) = parser
            .tree()
            .and_then(crate::tree::Tree::take_if_small_lent_object)
        {
            return struct_from_lent(parser, fields, entries);
        }
    }
    struct_from_node(parser, fields)
}

#[inline]
fn see_once<'a, F: Fields<'a> + ?Sized>(fields: &F, seen: &mut u128, index: usize) -> Result<()> {
    let bit = field_bit(index);
    if *seen & bit != 0 {
        return Err(fields.duplicate_field(index));
    }
    *seen |= bit;
    Ok(())
}

fn struct_from_lent<'a, F: Fields<'a> + ?Sized>(
    parser: &mut Parser<'a>,
    fields: &mut F,
    entries: &[(String, Value)],
) -> Result<()> {
    let mut seen = 0_u128;
    // Bound: one pass per entry of the object.
    for (key, value) in entries {
        match fields.index(key) {
            Some(index) => {
                see_once(fields, &mut seen, index)?;
                if let Some(held) = parser.tree() {
                    held.replace(value.clone());
                }
                fields.field(parser, index)?;
            }
            None if fields.deny_unknown_fields() => {
                return Err(unknown_field(fields, key));
            }
            None => {}
        }
    }
    Ok(())
}

fn struct_from_small<'a, F: Fields<'a> + ?Sized>(
    parser: &mut Parser<'a>,
    fields: &mut F,
    entries: Vec<(String, Value)>,
) -> Result<()> {
    let mut seen = 0_u128;
    // Bound: one pass per entry of the object.
    for (key, value) in entries {
        match fields.index(&key) {
            Some(index) => {
                see_once(fields, &mut seen, index)?;
                if let Some(held) = parser.tree() {
                    held.replace(value);
                }
                fields.field(parser, index)?;
            }
            None if fields.deny_unknown_fields() => {
                return Err(unknown_field(fields, &key));
            }
            None => {}
        }
    }
    Ok(())
}

#[inline(never)]
fn struct_from_node<'a, F: Fields<'a> + ?Sized>(
    parser: &mut Parser<'a>,
    fields: &mut F,
) -> Result<()> {
    if let Some(map) = parser.tree().and_then(crate::tree::Tree::take_object) {
        return struct_from_map(parser, fields, map);
    }
    open_object(parser, fields.expecting())?;
    let skip = parser.take_skip();
    match struct_fields::<false, F>(parser, fields, skip) {
        Ok(()) => parser.end_object(),
        Err(error) => Err(parser.failed_in_object(error)),
    }
}

fn struct_from_text<'a, F: Fields<'a>>(parser: &mut Parser<'a>, fields: &mut F) -> Result<()> {
    open_text_object(parser, fields.expecting())?;
    let skip = parser.take_skip();
    let read = struct_fields::<true, F>(parser, fields, skip);
    close_text_object(parser, read)
}

fn ordered_from_text<'a, F: Fields<'a>>(
    parser: &mut Parser<'a>,
    fields: &mut F,
    order: StructTable<'_>,
) -> Result<()> {
    open_text_object(parser, fields.expecting())?;
    let skip = parser.take_skip();
    let read = if skip.is_none() {
        ordered_fields(parser, fields, order)
    } else {
        struct_fields::<true, F>(parser, fields, skip)
    };
    close_text_object(parser, read)
}

#[cfg_attr(not(target_family = "wasm"), inline)]
#[cfg_attr(target_family = "wasm", inline(never))]
fn open_text_object(parser: &mut Parser<'_>, expecting: &str) -> Result<()> {
    match parser.text_peek() {
        Some(b'{') => parser.text_enter(),
        Some(_) => Err(parser.invalid_type(expecting)),
        None => Err(parser.eof_value()),
    }
}

#[inline]
fn close_text_object(parser: &mut Parser<'_>, outcome: Result<()>) -> Result<()> {
    match outcome {
        Ok(()) => parser.text_end_object(),
        Err(error) => Err(parser.failed_in_object(error)),
    }
}

fn struct_from_map<'a, F: Fields<'a> + ?Sized>(
    parser: &mut Parser<'a>,
    fields: &mut F,
    map: crate::map::Map<String, Value>,
) -> Result<()> {
    match map.into_small() {
        Ok(entries) => struct_from_entries(parser, fields, entries),
        Err(map) => struct_from_entries(parser, fields, map),
    }
}

fn struct_from_entries<'a, F: Fields<'a> + ?Sized>(
    parser: &mut Parser<'a>,
    fields: &mut F,
    entries: impl IntoIterator<Item = (String, Value)>,
) -> Result<()> {
    let skip = parser.take_skip();
    let mut skipped = false;
    let mut seen = 0_u128;
    // Bound: one pass per entry of the map.
    for (key, value) in entries {
        if let SkipKey::Skip(tag) | SkipKey::Once(tag) = skip
            && tag == key
            && !std::mem::replace(&mut skipped, true)
        {
            continue;
        }
        match fields.index(&key) {
            Some(index) => {
                see_once(fields, &mut seen, index)?;
                if let Some(held) = parser.tree() {
                    held.replace(value);
                }
                parser.enter_key(&key);
                fields.field(parser, index)?;
                parser.step_out();
            }
            None if fields.deny_unknown_fields() => {
                return Err(unknown_field(fields, &key));
            }
            None => parser.passed_over(&key),
        }
    }
    Ok(())
}

#[inline]
fn next_key_in<'a, const TEXT: bool>(
    parser: &mut Parser<'a>,
    first: &mut bool,
) -> Result<Option<Cow<'a, str>>> {
    if TEXT {
        parser.text_next_key(first)
    } else {
        parser.next_key(first)
    }
}

#[inline]
fn colon_in<const TEXT: bool>(parser: &mut Parser<'_>) -> Result<()> {
    if TEXT {
        parser.text_colon()
    } else {
        parser.colon()
    }
}

#[inline]
fn read_field<'a, F: Fields<'a> + ?Sized>(
    parser: &mut Parser<'a>,
    fields: &mut F,
    key: &str,
    index: usize,
) -> Result<()> {
    parser.enter_key(key);
    fields.field(parser, index)?;
    parser.step_out();
    Ok(())
}

fn struct_fields<'a, const TEXT: bool, F: Fields<'a> + ?Sized>(
    parser: &mut Parser<'a>,
    fields: &mut F,
    skip: SkipKey<'a>,
) -> Result<()> {
    let mut seen = 0_u128;
    let mut first = true;
    let mut skipped = false;
    // Bound: each key read moves through the text or takes a member of the value.
    while let Some(key) = next_key_in::<TEXT>(parser, &mut first)? {
        if !skip.is_none() && skip.pass(parser, &key, &mut skipped)? {
            continue;
        }
        if let Some(index) = fields.index(&key) {
            let bit = field_bit(index);
            if seen & bit != 0 {
                return Err(Error::duplicate_field(&key));
            }
            seen |= bit;
            colon_in::<TEXT>(parser)?;
            read_field(parser, fields, &key, index)?;
        } else if fields.deny_unknown_fields() {
            return Err(unknown_field(fields, &key));
        } else {
            colon_in::<TEXT>(parser)?;
            parser.passed_over(&key);
            pass_over(parser)?;
        }
    }
    Ok(())
}

struct Ordered {
    seen: u128,
    first: bool,
    next: usize,
    sorted: bool,
    last: Option<usize>,
}

type OrderedKey<'a> = (Option<Cow<'a, str>>, Option<usize>);

fn ordered_fields<'a, F: Fields<'a>>(
    parser: &mut Parser<'a>,
    fields: &mut F,
    order: StructTable<'_>,
) -> Result<()> {
    let mut state = Ordered {
        seen: 0,
        first: true,
        next: 0,
        sorted: false,
        last: None,
    };
    // Bound: each pass reads a key's text or breaks at the object's end.
    while let Some((key, index)) = ordered_key(parser, fields, order, &mut state)? {
        if let Some(index) = index {
            ordered_field(parser, fields, order, &mut state, key, index)?;
        } else {
            let key = key.unwrap_or_default();
            if fields.deny_unknown_fields() {
                return Err(unknown_field(fields, &key));
            }
            parser.text_colon()?;
            parser.passed_over(&key);
            pass_over(parser)?;
        }
    }
    Ok(())
}

#[inline]
fn ordered_key<'a, F: Fields<'a>>(
    parser: &mut Parser<'a>,
    fields: &F,
    order: StructTable<'_>,
    state: &mut Ordered,
) -> Result<Option<OrderedKey<'a>>> {
    let read = parser.text_key_is(state.first, order, state.next);
    let key = match read {
        KeyIs::End => return Ok(None),
        KeyIs::Hit => {
            state.first = false;
            return Ok(Some((None, Some(state.next))));
        }
        KeyIs::Other => {
            state.first = false;
            parser.text_string()?
        }
        KeyIs::Unread => match parser.text_next_key(&mut state.first)? {
            Some(key) => key,
            None => return Ok(None),
        },
    };
    let index = fields.index(&key);
    if let Some(index) = index
        && let Some(now) = order.sorted(state.last, index)
    {
        state.sorted = now;
    }
    Ok(Some((Some(key), index)))
}

#[inline]
fn ordered_field<'a, F: Fields<'a>>(
    parser: &mut Parser<'a>,
    fields: &mut F,
    order: StructTable<'_>,
    state: &mut Ordered,
    key: Option<Cow<'a, str>>,
    index: usize,
) -> Result<()> {
    let bit = field_bit(index);
    if state.seen & bit != 0 {
        let name = match key {
            Some(key) => key,
            None => Cow::Owned(predicted_name(order, index)),
        };
        return Err(Error::duplicate_field(&name));
    }
    state.seen |= bit;
    state.last = Some(index);
    state.next = if state.sorted || index + 1 == order.order.len() {
        match order.order.get(index) {
            Some(field) => usize::from(field.sorted_next),
            None => usize::MAX,
        }
    } else {
        index + 1
    };
    parser.text_colon()?;
    match &key {
        Some(key) => parser.enter_key(key),
        None => parser.enter_predicted(order, index),
    }
    fields.field(parser, index)?;
    parser.step_out();
    Ok(())
}

#[cold]
fn unknown_field<'a, F: Fields<'a> + ?Sized>(fields: &F, key: &str) -> Error {
    fields.unknown_field(key)
}

pub fn take<T: Decode>(slot: Option<T>, field: &'static str) -> Result<T> {
    match slot {
        Some(value) => Ok(value),
        None => T::absent(field),
    }
}

#[cold]
#[must_use]
pub fn fix(parser: &Parser<'_>, err: Error) -> Error {
    parser.fix(err)
}

#[inline]
pub fn decode_unit_variant(parser: &mut Parser<'_>, names: Names<'_>) -> Result<usize> {
    if let Some(name) = parser.tree().and_then(crate::tree::Tree::take_if_string) {
        return match (names.index)(&name) {
            Some(index) => Ok(index),
            None => Err(Error::unknown_variant(&name, names.variants)),
        };
    }
    unit_variant_read(parser, names)
}

#[inline]
#[must_use]
pub fn unit_variant_text(src: &str, table: StructTable<'_>) -> Option<usize> {
    let bytes = src.as_bytes();
    let start = crate::scan::blank_end(bytes, 0);
    if bytes.get(start).copied() != Some(b'"') {
        return None;
    }
    let end = crate::scan::escape_at(bytes, start + 1);
    if bytes.get(end).copied() != Some(b'"')
        || crate::scan::blank_end(bytes, end + 1) != bytes.len()
    {
        return None;
    }
    table.index_bytes(bytes.get(start + 1..end)?)
}

#[inline]
pub fn unit_variant_value(
    value: Value,
    names: Names<'_>,
) -> std::result::Result<Result<usize>, Value> {
    match value {
        Value::String(name) => Ok(match (names.index)(&name) {
            Some(index) => Ok(index),
            None => Err(Error::unknown_variant(&name, names.variants)),
        }),
        other => Err(other),
    }
}

fn unit_variant_read(parser: &mut Parser<'_>, names: Names<'_>) -> Result<usize> {
    if !parser.content
        && let Some(mut text) = parser.text()
        && text.peek() == Some(b'"')
    {
        let name = text.string()?;
        return match (names.index)(&name) {
            Some(index) => Ok(index),
            None => Err(text.fix(Error::unknown_variant(&name, names.variants))),
        };
    }
    unit_variant_other(parser, names)
}

#[inline(never)]
fn unit_variant_other(parser: &mut Parser<'_>, names: Names<'_>) -> Result<usize> {
    if parser.content || parser.is_value() {
        return buffered_unit_variant(parser, names);
    }
    match parser.peek() {
        Some(b'"') => variant_name(parser, names),
        Some(b'{') => {
            parser.enter()?;
            let index = match parser.peek() {
                Some(b'"') => variant_name(parser, names)?,
                Some(b'}') => return Err(parser.peek_error(Syntax::ExpectedSomeValue)),
                Some(_) => return Err(parser.peek_error(Syntax::KeyMustBeAString)),
                None => return Err(parser.peek_error(Syntax::EofWhileParsingObject)),
            };
            parser.colon()?;
            unit(parser, "unit")?;
            parser.leave();
            match parser.peek() {
                Some(b'}') => {
                    parser.eat();
                    Ok(index)
                }
                Some(_) => Err(parser.error(Syntax::ExpectedSomeValue)),
                None => Err(parser.error(Syntax::EofWhileParsingObject)),
            }
        }
        Some(_) => Err(parser.peek_error(Syntax::ExpectedSomeValue)),
        None => Err(parser.eof_value()),
    }
}

fn buffered_unit_variant(parser: &mut Parser<'_>, names: Names<'_>) -> Result<usize> {
    if let Some(held) = parser.tree() {
        let single = held.object_len().map(|len| len == 1);
        if single == Some(false) {
            held.take();
            return Err(Error::invalid_value(
                Unexpected::Map,
                "map with a single key",
            ));
        }
    }
    match parser.peek() {
        Some(b'"') => variant_name(parser, names),
        Some(b'{') if parser.is_value() => {
            parser.enter()?;
            let mut first = true;
            let key = parser.next_key(&mut first)?.unwrap_or_default();
            let index =
                (names.index)(&key).ok_or_else(|| Error::unknown_variant(&key, names.variants))?;
            unit(parser, "unit")?;
            parser.end_object()?;
            Ok(index)
        }
        Some(b'{') => {
            let start = parser.mark();
            parser.enter()?;
            let mut first = true;
            let mut entries = 0_usize;
            // Bound: each pass reads one member of the input, which holds finitely many.
            while parser.next_key(&mut first)?.is_some() {
                parser.colon()?;
                parser.check_value()?;
                entries += 1;
            }
            parser.end_object()?;
            if entries != 1 {
                return Err(Error::invalid_value(
                    Unexpected::Map,
                    "map with a single key",
                ));
            }
            let end = parser.mark();
            parser.reset(start);
            parser.enter()?;
            let mut first = true;
            let key = parser.next_key(&mut first)?.unwrap_or_default();
            let index =
                (names.index)(&key).ok_or_else(|| Error::unknown_variant(&key, names.variants))?;
            parser.colon()?;
            unit(parser, "unit")?;
            parser.reset(end);
            Ok(index)
        }
        None => Err(parser.eof_value()),
        Some(_) => Err(parser.invalid_type("string or map")),
    }
}

fn variant_identifier(parser: &mut Parser<'_>, names: Names<'_>, count: usize) -> Result<usize> {
    match parser.peek() {
        Some(b'"') => variant_name(parser, names),
        Some(b'0'..=b'9') if parser.content => match parser.number()? {
            Num::U64(index) => usize::try_from(index)
                .ok()
                .filter(|index| *index < count)
                .ok_or_else(|| {
                    Error::invalid_value(
                        Unexpected::Unsigned(index),
                        &format!("variant index 0 <= i < {count}"),
                    )
                }),
            other => Err(Error::invalid_type(
                other.unexpected(),
                "variant identifier",
            )),
        },
        Some(_) => Err(parser.invalid_type("variant identifier")),
        None => Err(parser.eof_value()),
    }
}

#[derive(Clone, Copy)]
pub struct Names<'s> {
    pub variants: &'s [&'s str],
    pub index: fn(&str) -> Option<usize>,
}

fn variant_name(parser: &mut Parser<'_>, names: Names<'_>) -> Result<usize> {
    let name = parser.string()?;
    match (names.index)(&name) {
        Some(index) => Ok(index),
        None => Err(parser.fix(Error::unknown_variant(&name, names.variants))),
    }
}

fn unit(parser: &mut Parser<'_>, expecting: &str) -> Result<()> {
    match parser.peek() {
        Some(b'n') => {
            parser.eat();
            parser.ident(b"ull")
        }
        Some(_) => Err(parser.invalid_type(expecting)),
        None => Err(parser.eof_value()),
    }
}

pub fn decode_unit_content(parser: &mut Parser<'_>, expecting: &str) -> Result<()> {
    match parser.peek() {
        Some(b'n') => {
            parser.eat();
            parser.ident(b"ull")
        }
        Some(_) => Err(parser.invalid_any(expecting)),
        None => Err(parser.eof_value()),
    }
}

pub fn decode_internally_tagged<'a>(
    parser: &mut Parser<'a>,
    shape: &TaggedShape,
    payload: &mut dyn FnMut(&mut Parser<'a>, usize) -> Result<()>,
) -> Result<()> {
    match parser.peek() {
        Some(b'{') => {}
        None => return Err(parser.eof_value()),
        Some(_) => return Err(parser.invalid_type(shape.expecting)),
    }
    if parser.is_value() {
        return tagged_from_value(parser, shape, payload);
    }
    if !parser.content && !parser.strict {
        let start = parser.mark();
        if let Some(index) = find_tag(parser, shape) {
            parser.reset(start);
            parser.strict = true;
            parser.skip_key = SkipKey::Once(shape.tag);
            let read = payload(parser, index);
            parser.strict = false;
            parser.skip_key = SkipKey::None;
            if read.is_ok() {
                return Ok(());
            }
        }
        parser.reset(start);
    }
    tagged_as_serde(parser, shape, payload)
}

fn find_tag(parser: &mut Parser<'_>, shape: &TaggedShape) -> Option<usize> {
    parser.enter().ok()?;
    let mut first = true;
    // Bound: each pass reads one member of the input, which holds finitely many.
    while let Some(key) = parser.next_key(&mut first).ok()? {
        parser.colon().ok()?;
        if key == shape.tag {
            let name = match parser.peek() {
                Some(b'"') => parser.string().ok()?,
                _ => return None,
            };
            return (shape.index)(&name);
        }
        parser.skip_value().ok()?;
    }
    None
}

fn tagged_as_serde<'a>(
    parser: &mut Parser<'a>,
    shape: &TaggedShape,
    payload: &mut dyn FnMut(&mut Parser<'a>, usize) -> Result<()>,
) -> Result<()> {
    let start = parser.mark();
    parser.enter()?;
    let index = match tag_scan(parser, shape) {
        Ok(index) => index,
        Err(error) => return Err(parser.failed_in_object(error)),
    };
    parser.end_object()?;
    let Some(index) = index else {
        return Err(parser.fix(Error::missing_field(shape.tag)));
    };
    let end = parser.mark();
    let content = parser.content;
    parser.reset(start);
    parser.content = true;
    parser.skip_key = SkipKey::Skip(shape.tag);
    let result = payload(parser, index);
    parser.skip_key = SkipKey::None;
    parser.content = content;
    parser.reset(end);
    result
}

fn tag_scan(parser: &mut Parser<'_>, shape: &TaggedShape) -> Result<Option<usize>> {
    let mut first = true;
    let mut tag = None;
    // Bound: each pass reads one member of the input, which holds finitely many.
    while let Some(key) = parser.next_key(&mut first)? {
        if key == shape.tag {
            if tag.is_some() {
                return Err(Error::duplicate_field(shape.tag));
            }
            parser.colon()?;
            tag = Some(variant_identifier(
                parser,
                Names {
                    variants: shape.variants,
                    index: shape.index,
                },
                shape.count,
            )?);
        } else {
            parser.colon()?;
            parser.check_value()?;
        }
    }
    Ok(tag)
}

fn tagged_from_value<'a>(
    parser: &mut Parser<'a>,
    shape: &TaggedShape,
    payload: &mut dyn FnMut(&mut Parser<'a>, usize) -> Result<()>,
) -> Result<()> {
    let Some(held) = parser.tree() else {
        return Err(Error::missing_field(shape.tag));
    };
    let Some(tag) = held.take_entry(shape.tag) else {
        held.take();
        return Err(Error::missing_field(shape.tag));
    };
    let index = match tag {
        Value::String(name) => {
            (shape.index)(&name).ok_or_else(|| Error::unknown_variant(&name, shape.variants))
        }
        Value::Number(number) if parser.content => match number.num() {
            Num::U64(index) => usize::try_from(index)
                .ok()
                .filter(|index| *index < shape.count)
                .ok_or_else(|| {
                    Error::invalid_value(
                        Unexpected::Unsigned(index),
                        &format!("variant index 0 <= i < {}", shape.count),
                    )
                }),
            other => Err(Error::invalid_type(
                other.unexpected(),
                "variant identifier",
            )),
        },
        other => Err(Error::invalid_type(
            crate::tree::unexpected(&other),
            "variant identifier",
        )),
    };
    let index = match index {
        Ok(index) => index,
        Err(error) => {
            if let Some(held) = parser.tree() {
                held.take();
            }
            return Err(error);
        }
    };
    let content = parser.content;
    parser.content = true;
    let result = payload(parser, index);
    parser.content = content;
    result
}

enum AdjacentKey {
    Tag,
    Content,
}

fn adjacent_key(
    parser: &mut Parser<'_>,
    shape: &AdjacentShape,
    first: &mut bool,
) -> Result<Option<AdjacentKey>> {
    // Bound: each pass reads one member of the input, which holds finitely many.
    while let Some(key) = parser.next_key(first)? {
        if key == shape.tag {
            return Ok(Some(AdjacentKey::Tag));
        }
        if key == shape.content {
            return Ok(Some(AdjacentKey::Content));
        }
        if shape.deny_unknown_fields {
            return Err(Error::invalid_value(Unexpected::Str(&key), shape.keys));
        }
        parser.colon()?;
        pass_over(parser)?;
    }
    Ok(None)
}

pub fn decode_adjacently_tagged<'a>(
    parser: &mut Parser<'a>,
    shape: &AdjacentShape,
    payload: &mut dyn FnMut(&mut Parser<'a>, usize, bool) -> Result<()>,
) -> Result<()> {
    open_object(parser, shape.expecting)?;
    match adjacent_entries(parser, shape, payload) {
        Ok(()) => parser.end_object(),
        Err(error) => Err(parser.failed_in_object(error)),
    }
}

fn adjacent_entries<'a>(
    parser: &mut Parser<'a>,
    shape: &AdjacentShape,
    payload: &mut dyn FnMut(&mut Parser<'a>, usize, bool) -> Result<()>,
) -> Result<()> {
    let mut first = true;
    match adjacent_key(parser, shape, &mut first)? {
        Some(AdjacentKey::Tag) => {
            let index = adjacent_tag(parser, shape)?;
            match adjacent_key(parser, shape, &mut first)? {
                Some(AdjacentKey::Tag) => return Err(Error::duplicate_field(shape.tag)),
                Some(AdjacentKey::Content) => {
                    parser.colon()?;
                    payload(parser, index, true)?;
                }
                None => return payload(parser, index, false),
            }
        }
        Some(AdjacentKey::Content) => content_then_tag(parser, shape, &mut first, payload)?,
        None => return Err(Error::missing_field(shape.tag)),
    }
    match adjacent_key(parser, shape, &mut first)? {
        Some(AdjacentKey::Tag) => Err(Error::duplicate_field(shape.tag)),
        Some(AdjacentKey::Content) => Err(Error::duplicate_field(shape.content)),
        None => Ok(()),
    }
}

fn adjacent_tag(parser: &mut Parser<'_>, shape: &AdjacentShape) -> Result<usize> {
    parser.colon()?;
    decode_unit_variant(
        parser,
        Names {
            variants: shape.variants,
            index: shape.index,
        },
    )
}

fn content_then_tag<'a>(
    parser: &mut Parser<'a>,
    shape: &AdjacentShape,
    first: &mut bool,
    payload: &mut dyn FnMut(&mut Parser<'a>, usize, bool) -> Result<()>,
) -> Result<()> {
    parser.colon()?;
    if let Some(held) = parser.tree() {
        let content = held.take_value();
        match adjacent_key(parser, shape, first)? {
            Some(AdjacentKey::Tag) => {
                let index = adjacent_tag(parser, shape)?;
                if let Some(held) = parser.tree() {
                    held.replace(content);
                }
                let previous = parser.content;
                parser.content = true;
                let result = payload(parser, index, true);
                parser.content = previous;
                result
            }
            Some(AdjacentKey::Content) => Err(Error::duplicate_field(shape.content)),
            None => Err(Error::missing_field(shape.tag)),
        }
    } else {
        parser.peek();
        let content_start = parser.mark();
        parser.check_value()?;
        match adjacent_key(parser, shape, first)? {
            Some(AdjacentKey::Tag) => {
                let index = adjacent_tag(parser, shape)?;
                let resume = parser.mark();
                let previous = parser.content;
                parser.reset(content_start);
                parser.content = true;
                let result = payload(parser, index, true);
                parser.content = previous;
                parser.reset(resume);
                result
            }
            Some(AdjacentKey::Content) => Err(Error::duplicate_field(shape.content)),
            None => Err(Error::missing_field(shape.tag)),
        }
    }
}

#[inline]
pub fn decode_unsigned(parser: &mut Parser<'_>, max: u64, expected: &str) -> Result<u64> {
    if let Some(held) = parser.tree() {
        if let Some(value) = held.take_if_unsigned(max) {
            return Ok(value);
        }
        return unsigned_value(parser, max, expected);
    }
    match parser.text_plain_unsigned(max) {
        Some(value) => Ok(value),
        None => unsigned_read::<true>(parser, max, expected),
    }
}

#[inline(never)]
fn unsigned_value(parser: &mut Parser<'_>, max: u64, expected: &str) -> Result<u64> {
    unsigned_read::<false>(parser, max, expected)
}

fn unsigned_read<const TEXT: bool>(
    parser: &mut Parser<'_>,
    max: u64,
    expected: &str,
) -> Result<u64> {
    match peek_in::<TEXT>(parser) {
        Some(b'-' | b'0'..=b'9') => {}
        Some(_) => return Err(parser.invalid_type(expected)),
        None => return Err(parser.eof_value()),
    }
    let number = if TEXT {
        parser.text_number()?
    } else {
        parser.number()?
    };
    let error = match number {
        Num::U64(value) if value <= max => return Ok(value),
        Num::I64(value) => match u64::try_from(value) {
            Ok(value) if value <= max => return Ok(value),
            _ => Error::invalid_value(Unexpected::Signed(value), expected),
        },
        Num::U64(value) => Error::invalid_value(Unexpected::Unsigned(value), expected),
        Num::F64(value) => Error::invalid_type(Unexpected::Float(value), expected),
    };
    Err(parser.fix(error))
}

pub fn decode_signed(parser: &mut Parser<'_>, min: i64, max: i64, expected: &str) -> Result<i64> {
    match parser.peek() {
        Some(b'-' | b'0'..=b'9') => {}
        Some(_) => return Err(parser.invalid_type(expected)),
        None => return Err(parser.eof_value()),
    }
    let error = match parser.number()? {
        Num::I64(value) if (min..=max).contains(&value) => return Ok(value),
        Num::U64(value) => match i64::try_from(value) {
            Ok(value) if (min..=max).contains(&value) => return Ok(value),
            _ => Error::invalid_value(Unexpected::Unsigned(value), expected),
        },
        Num::I64(value) => Error::invalid_value(Unexpected::Signed(value), expected),
        Num::F64(value) => Error::invalid_type(Unexpected::Float(value), expected),
    };
    Err(parser.fix(error))
}

#[expect(
    clippy::cast_precision_loss,
    reason = "serde's float visitor values an integer as the nearest f64"
)]
pub fn decode_float(parser: &mut Parser<'_>, expected: &str) -> Result<f64> {
    match parser.peek() {
        Some(b'-' | b'0'..=b'9') => {}
        Some(_) => return Err(parser.invalid_type(expected)),
        None => return Err(parser.eof_value()),
    }
    Ok(match parser.number()? {
        Num::U64(value) => value as f64,
        Num::I64(value) => value as f64,
        Num::F64(value) => value,
    })
}

#[inline]
pub fn decode_string(parser: &mut Parser<'_>) -> Result<String> {
    if !parser.is_value() {
        return match parser.text_peek() {
            Some(b'"') => Ok(parser.text_string()?.into_owned()),
            Some(_) => Err(parser.invalid_type("a string")),
            None => Err(parser.eof_value()),
        };
    }
    match parser.peek() {
        Some(b'"') => Ok(parser.string()?.into_owned()),
        Some(_) => Err(parser.invalid_type("a string")),
        None => Err(parser.eof_value()),
    }
}

pub fn decode_str<'a>(parser: &mut Parser<'a>, expected: &str) -> Result<Cow<'a, str>> {
    match parser.peek() {
        Some(b'"') => parser.string(),
        Some(_) => Err(parser.invalid_type(expected)),
        None => Err(parser.eof_value()),
    }
}

pub fn decode_seq<'a>(
    parser: &mut Parser<'a>,
    element: &mut dyn FnMut(&mut Parser<'a>) -> Result<()>,
) -> Result<()> {
    decode_seq_expecting(parser, "a sequence", element)
}

pub fn decode_elements_into<'a, E: Elements<'a>>(
    parser: &mut Parser<'a>,
    elements: &mut E,
) -> Result<()> {
    if parser.is_value() {
        return value_elements(parser, elements);
    }
    seq_read::<true, E>(parser, "a sequence", elements)
}

#[inline(never)]
fn value_elements<'a, E: Elements<'a>>(parser: &mut Parser<'a>, elements: &mut E) -> Result<()> {
    let Some(values) = parser.tree().and_then(crate::tree::Tree::take_array) else {
        return seq_read::<false, E>(parser, "a sequence", elements);
    };
    if parser.tracks_ignored() {
        return tracked_elements(parser, values, elements);
    }
    // Bound: one pass per element of the array.
    for (index, value) in values.into_iter().enumerate() {
        if let Some(held) = parser.tree() {
            held.replace(value);
        }
        elements.element(parser, index)?;
    }
    Ok(())
}

#[cold]
fn tracked_elements<'a, E: Elements<'a>>(
    parser: &mut Parser<'a>,
    values: Vec<Value>,
    elements: &mut E,
) -> Result<()> {
    // Bound: one pass per element of the array.
    for (index, value) in values.into_iter().enumerate() {
        if let Some(held) = parser.tree() {
            held.replace(value);
        }
        parser.enter_index(index);
        elements.element(parser, index)?;
        parser.step_out();
    }
    Ok(())
}

pub fn decode_seq_expecting<'a>(
    parser: &mut Parser<'a>,
    expecting: &str,
    element: &mut dyn FnMut(&mut Parser<'a>) -> Result<()>,
) -> Result<()> {
    let elements = &mut InOrder(element);
    if parser.is_value() {
        return seq_read::<false, _>(parser, expecting, elements);
    }
    seq_read::<true, _>(parser, expecting, elements)
}

#[inline]
fn peek_in<const TEXT: bool>(parser: &mut Parser<'_>) -> Option<u8> {
    if TEXT {
        parser.text_peek()
    } else {
        parser.peek()
    }
}

#[inline]
fn enter_in<const TEXT: bool>(parser: &mut Parser<'_>) -> Result<()> {
    if TEXT {
        parser.text_enter()
    } else {
        parser.enter()
    }
}

#[inline]
fn next_element_in<const TEXT: bool>(parser: &mut Parser<'_>, first: &mut bool) -> Result<bool> {
    if TEXT {
        parser.text_next_element(first)
    } else {
        parser.next_element(first)
    }
}

#[inline]
fn end_array_in<const TEXT: bool>(parser: &mut Parser<'_>) -> Result<()> {
    if TEXT {
        parser.text_end_array()
    } else {
        parser.end_array()
    }
}

fn seq_read<'a, const TEXT: bool, E: Elements<'a>>(
    parser: &mut Parser<'a>,
    expecting: &str,
    elements: &mut E,
) -> Result<()> {
    match peek_in::<TEXT>(parser) {
        Some(b'[') => enter_in::<TEXT>(parser)?,
        Some(_) => return Err(parser.invalid_type(expecting)),
        None => return Err(parser.eof_value()),
    }
    match seq_elements::<TEXT, E>(parser, elements) {
        Ok(()) => end_array_in::<TEXT>(parser),
        Err(error) => Err(parser.failed_in_array(error)),
    }
}

fn seq_elements<'a, const TEXT: bool, E: Elements<'a>>(
    parser: &mut Parser<'a>,
    elements: &mut E,
) -> Result<()> {
    let mut first = true;
    let mut index = 0_usize;
    // Bound: each element read moves through the text or takes an element of the value.
    while next_element_in::<TEXT>(parser, &mut first)? {
        parser.enter_index(index);
        elements.element(parser, index)?;
        parser.step_out();
        index += 1;
    }
    Ok(())
}

pub fn decode_map<'a>(
    parser: &mut Parser<'a>,
    entry: &mut dyn FnMut(&mut Parser<'a>, String) -> Result<()>,
) -> Result<()> {
    open_object(parser, "a map")?;
    let skip = parser.take_skip();
    let mut first = true;
    let mut skipped = false;
    let entries = (|| {
        // Bound: each pass reads one member of the input, which holds finitely many.
        while let Some(key) = parser.next_key(&mut first)? {
            if !skip.is_none() && skip.pass(parser, &key, &mut skipped)? {
                continue;
            }
            parser.colon()?;
            parser.enter_key(&key);
            entry(parser, key.into_owned())?;
            parser.step_out();
        }
        Ok(())
    })();
    match entries {
        Ok(()) => parser.end_object(),
        Err(error) => Err(parser.failed_in_object(error)),
    }
}

pub fn decode_map_keyed<'a, K: crate::MapKey>(
    parser: &mut Parser<'a>,
    entry: &mut dyn FnMut(&mut Parser<'a>, K) -> Result<()>,
) -> Result<()> {
    open_object(parser, "a map")?;
    let skip = parser.take_skip();
    let mut first = true;
    let mut skipped = false;
    let entries = (|| {
        // Bound: each pass reads one member of the input, which holds finitely many.
        while let Some(key) = parser.next_key(&mut first)? {
            if !skip.is_none() && skip.pass(parser, &key, &mut skipped)? {
                continue;
            }
            parser.enter_key(&key);
            let key = K::from_key_text(key)?;
            parser.colon()?;
            entry(parser, key)?;
            parser.step_out();
        }
        Ok(())
    })();
    match entries {
        Ok(()) => parser.end_object(),
        Err(error) => Err(parser.failed_in_object(error)),
    }
}

pub fn decode_raw<'a>(parser: &mut Parser<'a>) -> Result<Cow<'a, str>> {
    if parser.strict {
        return Err(Error::custom("a raw value in buffered content"));
    }
    parser.raw_value()
}

fn external_name(parser: &mut Parser<'_>, shape: &ExternalShape) -> Result<usize> {
    let name = parser.string()?;
    match (shape.index)(&name) {
        Some(index) => Ok(index),
        None => Err(parser.fix(Error::unknown_variant(&name, shape.variants))),
    }
}

pub fn decode_external<'a>(
    parser: &mut Parser<'a>,
    shape: &ExternalShape,
    payload: &mut dyn FnMut(&mut Parser<'a>, usize, bool) -> Result<()>,
) -> Result<()> {
    if parser.content || parser.is_value() {
        return buffered_external(parser, shape, payload);
    }
    match parser.peek() {
        Some(b'"') => {
            let index = external_name(parser, shape)?;
            payload(parser, index, false)
        }
        Some(b'{') => {
            parser.enter()?;
            let index = match parser.peek() {
                Some(b'"') => external_name(parser, shape)?,
                Some(b'}') => return Err(parser.peek_error(Syntax::ExpectedSomeValue)),
                Some(_) => return Err(parser.peek_error(Syntax::KeyMustBeAString)),
                None => return Err(parser.peek_error(Syntax::EofWhileParsingObject)),
            };
            parser.colon()?;
            payload(parser, index, true)?;
            parser.leave();
            match parser.peek() {
                Some(b'}') => {
                    parser.eat();
                    Ok(())
                }
                Some(_) => Err(parser.error(Syntax::ExpectedSomeValue)),
                None => Err(parser.error(Syntax::EofWhileParsingObject)),
            }
        }
        Some(_) => Err(parser.peek_error(Syntax::ExpectedSomeValue)),
        None => Err(parser.eof_value()),
    }
}

fn buffered_external<'a>(
    parser: &mut Parser<'a>,
    shape: &ExternalShape,
    payload: &mut dyn FnMut(&mut Parser<'a>, usize, bool) -> Result<()>,
) -> Result<()> {
    if let Some(held) = parser.tree()
        && held.object_len().is_some_and(|len| len != 1)
    {
        held.take();
        return Err(Error::invalid_value(
            Unexpected::Map,
            "map with a single key",
        ));
    }
    match parser.peek() {
        Some(b'"') => {
            let name = parser.string()?;
            let index = (shape.index)(&name)
                .ok_or_else(|| Error::unknown_variant(&name, shape.variants))?;
            payload(parser, index, false)
        }
        Some(b'{') if parser.is_value() => {
            parser.enter()?;
            let mut first = true;
            let name = parser.next_key(&mut first)?.unwrap_or_default();
            let index = (shape.index)(&name)
                .ok_or_else(|| Error::unknown_variant(&name, shape.variants))?;
            payload(parser, index, true)?;
            parser.end_object()
        }
        Some(b'{') => {
            let start = parser.mark();
            parser.enter()?;
            let mut first = true;
            let mut entries = 0_usize;
            // Bound: each pass reads one member of the input, which holds finitely many.
            while parser.next_key(&mut first)?.is_some() {
                parser.colon()?;
                parser.check_value()?;
                entries += 1;
            }
            parser.end_object()?;
            if entries != 1 {
                return Err(Error::invalid_value(
                    Unexpected::Map,
                    "map with a single key",
                ));
            }
            let end = parser.mark();
            parser.reset(start);
            parser.enter()?;
            let mut first = true;
            let name = parser.next_key(&mut first)?.unwrap_or_default();
            let index = (shape.index)(&name)
                .ok_or_else(|| Error::unknown_variant(&name, shape.variants))?;
            parser.colon()?;
            payload(parser, index, true)?;
            parser.reset(end);
            Ok(())
        }
        None => Err(parser.eof_value()),
        Some(_) => Err(parser.invalid_type("string or map")),
    }
}

#[cold]
#[must_use]
pub fn bare_variant(expected: &str) -> Error {
    Error::invalid_type(Unexpected::Other("unit variant"), expected)
}

pub fn buffered_mismatch(parser: &mut Parser<'_>, expected: &str) -> Option<Error> {
    if !(parser.content || parser.is_value()) {
        return None;
    }
    match parser.peek() {
        Some(b'{' | b'[') | None => None,
        Some(_) => Some(parser.invalid_type(expected)),
    }
}

pub fn decode_untagged<'a>(
    parser: &mut Parser<'a>,
    name: &str,
    variants: usize,
    attempt: &mut dyn FnMut(&mut Parser<'_>, usize) -> Result<()>,
) -> Result<()> {
    if let Some(held) = parser.tree() {
        let mut value = held.take_value();
        for index in 0..variants {
            let tried = if index + 1 == variants {
                std::mem::take(&mut value)
            } else {
                value.clone()
            };
            let mut trial = Parser::from_value(tried);
            trial.content = true;
            let read = attempt(&mut trial, index);
            trial.release();
            if read.is_ok() {
                return Ok(());
            }
        }
        return Err(Error::custom(format_args!(
            "data did not match any variant of untagged enum {name}"
        )));
    }
    if parser.peek().is_none() {
        return Err(parser.eof_value());
    }
    let start = parser.mark();
    parser.check_value()?;
    let end = parser.mark();
    let content = parser.content;
    for index in 0..variants {
        parser.reset(start);
        parser.content = true;
        let read = attempt(parser, index);
        parser.content = content;
        if read.is_ok() {
            parser.reset(end);
            return Ok(());
        }
    }
    parser.reset(end);
    Err(Error::custom(format_args!(
        "data did not match any variant of untagged enum {name}"
    )))
}

#[derive(Debug, Clone)]
pub enum Flat<'a> {
    Text(&'a str),
    Value(Value),
}

pub type FlatRest<'a> = Vec<Option<(String, Flat<'a>)>>;

pub fn decode_struct_flat<'a>(
    parser: &mut Parser<'a>,
    shape: &StructShape,
    field: &mut dyn FnMut(&mut Parser<'a>, usize) -> Result<()>,
    rest: &mut FlatRest<'a>,
) -> Result<()> {
    open_object(parser, shape.expecting)?;
    let skip = parser.take_skip();
    let read = (|| {
        let mut seen = 0_u128;
        let mut first = true;
        let mut skipped = false;
        // Bound: each pass reads one member of the input, which holds finitely many.
        while let Some(key) = parser.next_key(&mut first)? {
            if !skip.is_none() && skip.pass(parser, &key, &mut skipped)? {
                continue;
            }
            if let Some(index) = (shape.index)(&key) {
                let bit = field_bit(index);
                if seen & bit != 0 {
                    return Err(Error::duplicate_field(&key));
                }
                seen |= bit;
                parser.colon()?;
                field(parser, index)?;
            } else {
                parser.colon()?;
                if rest.iter().flatten().any(|(name, _)| *name == *key) {
                    return Err(Error::duplicate_field(&key));
                }
                let value = if parser.is_value() {
                    Flat::Value(crate::value::decode_value(parser)?)
                } else {
                    parser.peek();
                    let start = parser.position();
                    parser.check_value()?;
                    Flat::Text(parser.slice(start, parser.position()))
                };
                rest.push(Some((key.into_owned(), value)));
            }
        }
        Ok(())
    })();
    match read {
        Ok(()) => parser.end_object(),
        Err(error) => Err(parser.failed_in_object(error)),
    }
}

pub fn take_flat<T: Decode>(rest: &mut FlatRest<'_>) -> Result<T> {
    take_flat_with(rest, T::FIELDS, T::decode_flattened)
}

pub fn take_flat_with<T>(
    rest: &mut FlatRest<'_>,
    fields: Option<&[&str]>,
    decode: impl FnOnce(&mut Parser<'_>) -> Result<T>,
) -> Result<T> {
    let entries: Vec<(String, Flat<'_>)> = match fields {
        Some(fields) => rest
            .iter_mut()
            .filter(|entry| {
                entry
                    .as_ref()
                    .is_some_and(|(key, _)| fields.contains(&key.as_str()))
            })
            .filter_map(Option::take)
            .collect(),
        None => rest.iter().flatten().cloned().collect(),
    };
    if entries.is_empty() {
        let mut parser = Parser::new("{}");
        parser.content = true;
        return decode(&mut parser);
    }
    if entries
        .iter()
        .all(|(_, value)| matches!(value, Flat::Text(_)))
    {
        let room = (entries.iter())
            .map(|(key, value)| match value {
                Flat::Text(text) => key.len() + "\"\":,".len() + text.len(),
                Flat::Value(_) => 0,
            })
            .sum::<usize>()
            + "{}".len();
        let mut writer = crate::Writer::with_capacity(room);
        writer.begin_object();
        let mut first = true;
        for (key, value) in &entries {
            writer.key(&mut first, key);
            if let Flat::Text(text) = value {
                writer.raw(text);
            }
        }
        writer.end_object();
        let text = writer.into_string();
        let mut parser = Parser::new(&text);
        parser.content = true;
        return decode(&mut parser);
    }
    let entries = entries
        .into_iter()
        .map(|(key, value)| match value {
            Flat::Value(value) => (key, value),
            Flat::Text(text) => (key, crate::from_str(text).unwrap_or(Value::Null)),
        })
        .collect();
    let mut parser = Parser::from_entries(entries);
    decode(&mut parser)
}

pub fn untaken(rest: &FlatRest<'_>) -> Result<()> {
    match rest.iter().flatten().next() {
        Some((key, _)) => Err(Error::custom(format_args!("unknown field `{key}`"))),
        None => Ok(()),
    }
}

pub fn decode_tuple<'a>(
    parser: &mut Parser<'a>,
    expecting: &str,
    expecting_length: &str,
    count: usize,
    element: &mut dyn FnMut(&mut Parser<'a>, usize) -> Result<()>,
) -> Result<()> {
    decode_tuple_into(
        parser,
        expecting,
        expecting_length,
        count,
        &mut ByIndex(element),
    )
}

pub fn decode_tuple_into<'a, E: Elements<'a>>(
    parser: &mut Parser<'a>,
    expecting: &str,
    expecting_length: &str,
    count: usize,
    elements: &mut E,
) -> Result<()> {
    read_tuple(
        parser,
        Expecting::Named(expecting, expecting_length),
        count,
        elements,
    )
}

pub(crate) fn decode_array<'a, E: Elements<'a>>(
    parser: &mut Parser<'a>,
    count: usize,
    elements: &mut E,
) -> Result<()> {
    read_tuple(parser, Expecting::Array, count, elements)
}

#[derive(Clone, Copy)]
enum Expecting<'e> {
    Named(&'e str, &'e str),
    Array,
}

impl Expecting<'_> {
    #[cold]
    fn invalid_type(self, parser: &mut Parser<'_>, count: usize) -> Error {
        match self {
            Self::Named(expecting, _) => parser.invalid_type(expecting),
            Self::Array => parser.invalid_type(&format!("an array of length {count}")),
        }
    }

    #[cold]
    fn invalid_length(self, index: usize, count: usize) -> Error {
        match self {
            Self::Named(_, expecting_length) => Error::invalid_length(index, expecting_length),
            Self::Array => Error::invalid_length(index, &format!("an array of length {count}")),
        }
    }
}

fn read_tuple<'a, E: Elements<'a>>(
    parser: &mut Parser<'a>,
    expecting: Expecting<'_>,
    count: usize,
    elements: &mut E,
) -> Result<()> {
    match parser.peek() {
        Some(b'[') => parser.enter()?,
        Some(_) => return Err(expecting.invalid_type(parser, count)),
        None => return Err(parser.eof_value()),
    }
    match tuple_elements(parser, expecting, count, elements) {
        Ok(()) => parser.end_array(),
        Err(error) => Err(parser.failed_in_array(error)),
    }
}

fn tuple_elements<'a, E: Elements<'a>>(
    parser: &mut Parser<'a>,
    expecting: Expecting<'_>,
    count: usize,
    elements: &mut E,
) -> Result<()> {
    let mut first = true;
    // Bound: `count` passes.
    for index in 0..count {
        if !parser.next_element(&mut first)? {
            return Err(expecting.invalid_length(index, count));
        }
        parser.enter_index(index);
        elements.element(parser, index)?;
        parser.step_out();
    }
    if parser.is_value() || parser.content {
        return extra_elements(parser, first, count);
    }
    Ok(())
}

#[cold]
fn extra_elements(parser: &mut Parser<'_>, mut first: bool, count: usize) -> Result<()> {
    let mut extra = 0_usize;
    // Bound: each pass reads one element of the input, which holds finitely many.
    while parser.next_element(&mut first)? {
        parser.skip_value()?;
        extra += 1;
    }
    if extra > 0 {
        return Err(if parser.is_value() {
            Error::invalid_length(count + extra, "fewer elements in array")
        } else {
            Error::invalid_length(count + extra, &format!("{count} elements in sequence"))
        });
    }
    Ok(())
}

pub fn decode_newtype<T: Decode>(parser: &mut Parser<'_>) -> Result<T> {
    parser.enter_wrapped();
    let value = T::decode(parser)?;
    parser.step_out();
    Ok(value)
}

#[derive(Debug, Clone, PartialEq)]
pub enum Scalar<'a> {
    Null,
    Bool(bool),
    U64(u64),
    I64(i64),
    F64(f64),
    Str(Cow<'a, str>),
}

impl Scalar<'_> {
    #[must_use]
    pub fn invalid_type(&self, expected: &str) -> Error {
        let unexpected = match self {
            Self::Null => Unexpected::Null,
            Self::Bool(value) => Unexpected::Bool(*value),
            Self::U64(value) => Unexpected::Unsigned(*value),
            Self::I64(value) => Unexpected::Signed(*value),
            Self::F64(value) => Unexpected::Float(*value),
            Self::Str(text) => Unexpected::Str(text),
        };
        Error::invalid_type(unexpected, expected)
    }
}

pub fn decode_scalar<'a>(parser: &mut Parser<'a>, expecting: &str) -> Result<Scalar<'a>> {
    Ok(match parser.peek() {
        None => return Err(parser.eof_value()),
        Some(b'n') => {
            parser.eat();
            parser.ident(b"ull")?;
            Scalar::Null
        }
        Some(b't') => {
            parser.eat();
            parser.ident(b"rue")?;
            Scalar::Bool(true)
        }
        Some(b'f') => {
            parser.eat();
            parser.ident(b"alse")?;
            Scalar::Bool(false)
        }
        Some(b'-' | b'0'..=b'9') => match parser.number()? {
            Num::U64(value) => Scalar::U64(value),
            Num::I64(value) => Scalar::I64(value),
            Num::F64(value) => Scalar::F64(value),
        },
        Some(b'"') => Scalar::Str(parser.string()?),
        Some(b'[' | b'{') => return Err(parser.invalid_any(expecting)),
        Some(_) => return Err(parser.peek_error(Syntax::ExpectedSomeValue)),
    })
}

pub fn decode_tagged_unit(parser: &mut Parser<'_>) -> Result<()> {
    if let Some(held) = parser.tree() {
        held.take();
        return Ok(());
    }
    match parser.peek() {
        Some(b'{') => parser.enter()?,
        Some(_) => return Err(parser.invalid_type("unit")),
        None => return Err(parser.eof_value()),
    }
    let skip = parser.take_skip();
    let read = (|| {
        let mut first = true;
        let mut skipped = false;
        // Bound: each pass reads one member of the input, which holds finitely many.
        while let Some(key) = parser.next_key(&mut first)? {
            if !skip.is_none() && skip.pass(parser, &key, &mut skipped)? {
                continue;
            }
            parser.colon()?;
            pass_over(parser)?;
        }
        Ok(())
    })();
    match read {
        Ok(()) => parser.end_object(),
        Err(error) => Err(parser.failed_in_object(error)),
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct IgnoredAny;

impl Decode for IgnoredAny {
    fn decode(parser: &mut Parser<'_>) -> Result<Self> {
        if let Some(held) = parser.tree() {
            held.take();
            return Ok(Self);
        }
        if parser.peek().is_none() {
            return Err(parser.eof_value());
        }
        pass_over(parser).map(|()| Self)
    }
}
