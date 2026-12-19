use std::borrow::Cow;

use crate::de::{KeyField, StructTable};
use crate::error::{Error, Result, Syntax, Unexpected};
use crate::number::{Num, f64_from_parts};
use crate::scan::{self, Refusal};
use crate::stack::{RECURSION_LIMIT, Stack, WALK_INLINE};
use crate::tree::Tree;
use crate::value::Value;

macro_rules! overflow {
    ($a:ident * 10 + $b:ident, $max:expr) => {
        $a >= $max / 10 && ($a > $max / 10 || $b > $max % 10)
    };
}

const SCRATCH_HANDOFF: usize = 4096;
const NEGATIVE_MAGNITUDE_MAX: u64 = 0x8000_0000_0000_0000;

pub struct Parser<'a> {
    src: &'a str,
    pos: usize,
    remaining_depth: u16,
    pub(crate) content: bool,
    pub(crate) skip_key: SkipKey<'a>,
    pub(crate) strict: bool,
    store: Store<'a>,
    ignored: Option<Box<Ignored>>,
}

enum Store<'a> {
    Text {
        scratch: Scratch,
        pools: crate::value::Pools,
    },
    Tree(Tree<'a>),
}

#[derive(Default)]
struct Scratch(String);

impl Drop for Scratch {
    fn drop(&mut self) {
        ct_wipe::Wipe::wipe(&mut self.0);
    }
}

enum Segment {
    Key(String),
    Index(usize),
    Wrap,
}

#[derive(Default)]
struct Ignored {
    path: Vec<Segment>,
    last: Option<String>,
}

#[derive(Clone, Copy)]
pub(crate) enum SkipKey<'a> {
    None,
    Skip(&'a str),
    Once(&'a str),
}

impl SkipKey<'_> {
    #[inline]
    pub(crate) const fn is_none(self) -> bool {
        matches!(self, Self::None)
    }

    pub(crate) fn pass(
        self,
        parser: &mut Parser<'_>,
        key: &str,
        skipped: &mut bool,
    ) -> Result<bool> {
        match self {
            Self::Skip(tag) if tag == key => {}
            Self::Once(tag) if tag == key => {
                if std::mem::replace(skipped, true) {
                    return Err(Error::duplicate_field(tag));
                }
            }
            _ => return Ok(false),
        }
        parser.colon()?;
        parser.skip_value()?;
        Ok(true)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Mark {
    pos: usize,
    remaining_depth: u16,
}

impl<'a> Parser<'a> {
    #[must_use]
    pub const fn new(src: &'a str) -> Self {
        Self {
            src,
            pos: 0,
            remaining_depth: RECURSION_LIMIT,
            content: false,
            skip_key: SkipKey::None,
            strict: false,
            store: Store::Text {
                scratch: Scratch(String::new()),
                pools: crate::value::Pools::new(),
            },
            ignored: None,
        }
    }

    #[must_use]
    #[inline]
    pub fn from_value(value: Value) -> Parser<'static> {
        Parser {
            src: "",
            pos: 0,
            remaining_depth: RECURSION_LIMIT,
            content: false,
            skip_key: SkipKey::None,
            strict: false,
            store: Store::Tree(Tree::new(value)),
            ignored: None,
        }
    }

    #[must_use]
    #[inline]
    pub fn from_value_ref(value: &'a Value) -> Self {
        Parser {
            src: "",
            pos: 0,
            remaining_depth: RECURSION_LIMIT,
            content: false,
            skip_key: SkipKey::None,
            strict: false,
            store: Store::Tree(Tree::lent(value)),
            ignored: None,
        }
    }

    pub(crate) fn from_entries(entries: Vec<(String, Value)>) -> Parser<'static> {
        Parser {
            src: "",
            pos: 0,
            remaining_depth: RECURSION_LIMIT,
            content: true,
            skip_key: SkipKey::None,
            strict: false,
            store: Store::Tree(Tree::of_entries(entries)),
            ignored: None,
        }
    }

    #[inline]
    pub(crate) fn release(self) {
        let empty = self.ignored.is_none()
            && match &self.store {
                Store::Text { scratch, pools } => scratch.0.capacity() == 0 && pools.hold_nothing(),
                Store::Tree(held) => held.holds_nothing(),
            };
        if empty {
            std::mem::forget(self);
        }
    }

    pub(crate) fn track_ignored(&mut self) {
        self.ignored = Some(Box::default());
    }

    pub(crate) fn last_ignored(&mut self) -> Option<String> {
        self.ignored
            .as_mut()
            .and_then(|ignored| ignored.last.take())
    }

    #[inline]
    pub(crate) fn enter_key(&mut self, key: &str) {
        if let Some(ignored) = self.ignored.as_mut() {
            ignored.path.push(Segment::Key(key.to_owned()));
        }
    }

    #[inline]
    pub(crate) fn enter_index(&mut self, index: usize) {
        if let Some(ignored) = self.ignored.as_mut() {
            ignored.path.push(Segment::Index(index));
        }
    }

    #[inline]
    pub(crate) fn enter_wrapped(&mut self) {
        if let Some(ignored) = self.ignored.as_mut() {
            ignored.path.push(Segment::Wrap);
        }
    }

    #[inline]
    pub(crate) fn enter_predicted(&mut self, table: StructTable<'_>, index: usize) {
        if self.ignored.is_some() {
            self.enter_key(&predicted_name(table, index));
        }
    }

    #[inline]
    pub(crate) const fn tracks_ignored(&self) -> bool {
        self.ignored.is_some()
    }

    #[inline]
    pub(crate) fn step_out(&mut self) {
        if let Some(ignored) = self.ignored.as_mut() {
            ignored.path.pop();
        }
    }

    #[inline]
    pub(crate) fn passed_over(&mut self, key: &str) {
        if let Some(ignored) = self.ignored.as_mut() {
            let mut path = String::new();
            for segment in &ignored.path {
                match segment {
                    Segment::Key(key) => path.push_str(key),
                    Segment::Index(index) => path.push_str(&index.to_string()),
                    Segment::Wrap => path.push('?'),
                }
                path.push('.');
            }
            path.push_str(key);
            ignored.last = Some(path);
        }
    }

    #[must_use]
    pub const fn is_value(&self) -> bool {
        matches!(self.store, Store::Tree(_))
    }

    #[inline]
    pub(crate) fn text(&mut self) -> Option<Text<'_, 'a>> {
        if self.is_value() {
            return None;
        }
        Some(Text(self))
    }

    pub(crate) fn take_skip(&mut self) -> SkipKey<'a> {
        std::mem::replace(&mut self.skip_key, SkipKey::None)
    }

    pub(crate) fn pools(&mut self) -> Result<&mut crate::value::Pools> {
        match &mut self.store {
            Store::Text { pools, .. } => Ok(pools),
            Store::Tree(_) => Err(Error::custom("a value parser builds no value from text")),
        }
    }

    #[inline]
    pub(crate) const fn tree(&mut self) -> Option<&mut Tree<'a>> {
        match &mut self.store {
            Store::Tree(held) => Some(held),
            Store::Text { .. } => None,
        }
    }

    #[inline]
    pub(crate) const fn tree_ref(&self) -> Option<&Tree<'a>> {
        match &self.store {
            Store::Tree(held) => Some(held),
            Store::Text { .. } => None,
        }
    }

    fn keep_scratch(&mut self, out: String) {
        if let Store::Text { scratch, .. } = &mut self.store {
            assert!(
                scratch.0.capacity() == 0,
                "a scratch string was replaced without its wipe"
            );
            scratch.0 = out;
        }
    }

    #[must_use]
    pub const fn position(&self) -> usize {
        self.pos
    }

    pub(crate) const fn mark(&self) -> Mark {
        Mark {
            pos: self.pos,
            remaining_depth: self.remaining_depth,
        }
    }

    pub(crate) const fn reset(&mut self, mark: Mark) {
        self.pos = mark.pos;
        self.remaining_depth = mark.remaining_depth;
    }

    #[inline]
    pub(crate) fn slice(&self, start: usize, end: usize) -> &'a str {
        let src: &'a str = self.src;
        src.get(start..end).unwrap_or_default()
    }

    #[inline]
    fn byte(&self) -> Option<u8> {
        self.src.as_bytes().get(self.pos).copied()
    }

    #[inline]
    pub(crate) fn eat(&mut self) {
        if let Some(held) = self.tree() {
            held.take();
            return;
        }
        self.pos += 1;
    }

    #[cold]
    pub(crate) fn error(&self, code: Syntax) -> Error {
        Error::syntax(code, self.pos)
    }

    #[cold]
    pub(crate) fn peek_error(&self, code: Syntax) -> Error {
        Error::syntax(code, (self.pos + 1).min(self.src.len()))
    }

    #[cold]
    pub(crate) fn fix(&self, err: Error) -> Error {
        if self.is_value() || self.content {
            return err;
        }
        err.at(self.pos)
    }

    #[inline]
    pub fn peek(&mut self) -> Option<u8> {
        if let Some(held) = self.tree_ref() {
            return held.peek();
        }
        self.text_peek()
    }

    #[inline]
    pub(crate) fn finish(&mut self) -> Result<()> {
        if self.is_value() {
            return Ok(());
        }
        match self.text_peek() {
            Some(_) => Err(self.peek_error(Syntax::TrailingCharacters)),
            None => Ok(()),
        }
    }

    pub(crate) fn ident(&mut self, rest: &[u8]) -> Result<()> {
        if self.is_value() {
            return Ok(());
        }
        self.text_ident(rest)
    }

    pub(crate) fn enter(&mut self) -> Result<()> {
        if let Some(held) = self.tree() {
            return held.enter();
        }
        self.text_enter()
    }

    pub(crate) const fn leave(&mut self) {
        assert!(
            self.remaining_depth < RECURSION_LIMIT,
            "left a container that was not entered"
        );
        self.remaining_depth += 1;
    }

    pub(crate) const fn open_depth(&self) -> u16 {
        RECURSION_LIMIT - self.remaining_depth
    }

    #[inline]
    pub(crate) fn string(&mut self) -> Result<Cow<'a, str>> {
        if let Some(held) = self.tree() {
            return Ok(Cow::Owned(held.take_string()));
        }
        self.text_string()
    }

    #[inline]
    fn skip_to_escape(&mut self) {
        self.pos = scan::escape_at(self.src.as_bytes(), self.pos);
    }

    #[cold]
    fn escaped_string(&mut self, start: usize) -> Result<String> {
        let mut out = match &mut self.store {
            Store::Text { scratch, .. } => std::mem::take(&mut scratch.0),
            Store::Tree(_) => String::new(),
        };
        out.clear();
        out.push_str(self.slice(start, self.pos));
        if let Err(error) = self.unescape(&mut out) {
            self.keep_scratch(out);
            return Err(error);
        }
        if out.len() >= SCRATCH_HANDOFF {
            out.shrink_to_fit();
            return Ok(out);
        }
        let text = out.as_str().to_owned();
        self.keep_scratch(out);
        Ok(text)
    }

    fn unescape(&mut self, out: &mut String) -> Result<()> {
        // Bound: each pass consumes at least one byte of the text.
        loop {
            match self.byte() {
                None => return Err(self.error(Syntax::EofWhileParsingString)),
                Some(b'"') => {
                    self.pos += 1;
                    return Ok(());
                }
                Some(b'\\') => {
                    let (point, end) = match scan::escape(self.src.as_bytes(), self.pos + 1) {
                        Ok(escape) => escape,
                        Err(refusal) => return Err(self.refused(refusal)),
                    };
                    match u8::try_from(point) {
                        Ok(byte) if byte.is_ascii() => out.push(char::from(byte & 0x7F)),
                        _ => out.push(char::from_u32(point).unwrap_or(char::REPLACEMENT_CHARACTER)),
                    }
                    self.pos = end;
                }
                Some(_) => {
                    self.pos += 1;
                    return Err(self.error(Syntax::ControlCharacterWhileParsingString));
                }
            }
            if self.byte() == Some(b'\\') {
                continue;
            }
            let run = self.pos;
            self.skip_to_escape();
            out.push_str(self.slice(run, self.pos));
        }
    }

    #[inline]
    fn scanned(&mut self, end: std::result::Result<usize, Refusal>) -> Result<()> {
        match end {
            Ok(at) => {
                self.pos = at;
                Ok(())
            }
            Err(refusal) => Err(self.refused(refusal)),
        }
    }

    #[cold]
    fn refused(&mut self, refusal: Refusal) -> Error {
        self.pos = refusal.at;
        if refusal.peeked {
            self.peek_error(refusal.code)
        } else {
            self.error(refusal.code)
        }
    }

    pub(crate) fn number(&mut self) -> Result<Num> {
        if let Some(held) = self.tree() {
            return Ok(held.take_number());
        }
        self.text_number()
    }

    pub(crate) fn integer128<T: std::str::FromStr>(&mut self, signed: bool) -> Result<T> {
        let mut digits = String::new();
        match self.peek() {
            Some(b'-') if signed => {
                self.pos += 1;
                digits.push('-');
            }
            Some(b'-') => return Err(self.peek_error(Syntax::NumberOutOfRange)),
            Some(_) => {}
            None => return Err(self.peek_error(Syntax::EofWhileParsingValue)),
        }
        let first = self.byte();
        if first.is_some() {
            self.pos += 1;
        }
        match first {
            Some(b'0') => {
                digits.push('0');
                if let Some(b'0'..=b'9') = self.byte() {
                    return Err(self.peek_error(Syntax::InvalidNumber));
                }
            }
            Some(digit @ b'1'..=b'9') => {
                digits.push(char::from(digit));
                // Bound: each pass consumes a byte of the text.
                while let Some(digit @ b'0'..=b'9') = self.byte() {
                    self.pos += 1;
                    digits.push(char::from(digit));
                }
            }
            _ => return Err(self.error(Syntax::InvalidNumber)),
        }
        digits
            .parse()
            .map_err(|_| self.error(Syntax::NumberOutOfRange))
    }

    fn integer(&mut self, positive: bool) -> Result<Num> {
        let Some(first) = self.byte() else {
            return Err(self.error(Syntax::EofWhileParsingValue));
        };
        self.pos += 1;
        match first {
            b'0' => {
                if let Some(b'0'..=b'9') = self.byte() {
                    return Err(self.peek_error(Syntax::InvalidNumber));
                }
                self.after_integer(positive, 0)
            }
            b'1'..=b'9' => {
                let first = u64::from(first - b'0');
                let (significand, end, overflows) =
                    scan::digits(self.src.as_bytes(), self.pos, first);
                self.pos = end;
                if overflows {
                    return Ok(Num::F64(self.long_integer(positive, significand)?));
                }
                self.after_integer(positive, significand)
            }
            _ => Err(self.error(Syntax::InvalidNumber)),
        }
    }

    fn after_integer(&mut self, positive: bool, significand: u64) -> Result<Num> {
        match self.byte() {
            Some(b'.') => Ok(Num::F64(self.decimal(positive, significand, 0)?)),
            Some(b'e' | b'E') => Ok(Num::F64(self.exponent(positive, significand, 0)?)),
            _ if positive => Ok(Num::U64(significand)),
            _ => self.negative_integer(significand),
        }
    }

    #[expect(
        clippy::cast_possible_wrap,
        reason = "below 2^63, which an `i64` holds"
    )]
    fn negative_integer(&self, significand: u64) -> Result<Num> {
        if significand == 0 || significand > NEGATIVE_MAGNITUDE_MAX {
            return Ok(Num::F64(self.float_value(false, significand, 0)?));
        }
        Ok(Num::I64(-((significand - 1) as i64) - 1))
    }

    #[cold]
    fn long_integer(&mut self, positive: bool, significand: u64) -> Result<f64> {
        let mut exponent = 0_i32;
        // Bound: each pass consumes a byte of the text.
        while let Some(b'0'..=b'9') = self.byte() {
            self.pos += 1;
            exponent = exponent.saturating_add(1);
        }
        match self.byte() {
            Some(b'.') => self.decimal(positive, significand, exponent),
            Some(b'e' | b'E') => self.exponent(positive, significand, exponent),
            _ => self.float_value(positive, significand, exponent),
        }
    }

    fn decimal(&mut self, positive: bool, mut significand: u64, before_point: i32) -> Result<f64> {
        self.pos += 1;
        let mut after_point = 0_i32;
        let mut overflows = false;
        // Bound: each pass consumes a byte of the text.
        while let Some(digit @ b'0'..=b'9') = self.byte() {
            let digit = u64::from(digit - b'0');
            if overflow!(significand * 10 + digit, u64::MAX) {
                overflows = true;
                break;
            }
            self.pos += 1;
            significand = significand * 10 + digit;
            after_point -= 1;
        }
        if overflows {
            return self.decimal_overflow(positive, significand, before_point + after_point);
        }
        if after_point == 0 {
            return Err(match self.byte() {
                Some(_) => self.peek_error(Syntax::InvalidNumber),
                None => self.peek_error(Syntax::EofWhileParsingValue),
            });
        }
        let exponent = before_point + after_point;
        match self.byte() {
            Some(b'e' | b'E') => self.exponent(positive, significand, exponent),
            _ => self.float_value(positive, significand, exponent),
        }
    }

    #[cold]
    fn decimal_overflow(&mut self, positive: bool, significand: u64, exponent: i32) -> Result<f64> {
        self.pos = scan::digits_end(self.src.as_bytes(), self.pos);
        match self.byte() {
            Some(b'e' | b'E') => self.exponent(positive, significand, exponent),
            _ => self.float_value(positive, significand, exponent),
        }
    }

    fn exponent(&mut self, positive: bool, significand: u64, starting: i32) -> Result<f64> {
        self.pos += 1;
        let positive_exponent = match self.byte() {
            Some(b'+') => {
                self.pos += 1;
                true
            }
            Some(b'-') => {
                self.pos += 1;
                false
            }
            _ => true,
        };
        let Some(first) = self.byte() else {
            return Err(self.error(Syntax::EofWhileParsingValue));
        };
        self.pos += 1;
        let mut exponent = match first {
            b'0'..=b'9' => i32::from(first - b'0'),
            _ => return Err(self.error(Syntax::InvalidNumber)),
        };
        let mut overflows = false;
        // Bound: each pass consumes a byte of the text.
        while let Some(digit @ b'0'..=b'9') = self.byte() {
            self.pos += 1;
            let digit = i32::from(digit - b'0');
            if overflow!(exponent * 10 + digit, i32::MAX) {
                overflows = true;
                break;
            }
            exponent = exponent * 10 + digit;
        }
        if overflows {
            return self.exponent_overflow(positive, significand == 0, positive_exponent);
        }
        let exponent = if positive_exponent {
            starting.saturating_add(exponent)
        } else {
            starting.saturating_sub(exponent)
        };
        self.float_value(positive, significand, exponent)
    }

    #[cold]
    fn exponent_overflow(
        &mut self,
        positive: bool,
        zero_significand: bool,
        positive_exponent: bool,
    ) -> Result<f64> {
        if !zero_significand && positive_exponent {
            return Err(self.error(Syntax::NumberOutOfRange));
        }
        self.pos = scan::digits_end(self.src.as_bytes(), self.pos);
        self.float_value(positive, 0, 0)
    }

    fn float_value(&self, positive: bool, significand: u64, exponent: i32) -> Result<f64> {
        match f64_from_parts(positive, significand, exponent) {
            Some(value) => Ok(value),
            None => Err(self.error(Syntax::NumberOutOfRange)),
        }
    }

    #[inline]
    pub(crate) fn next_key(&mut self, first: &mut bool) -> Result<Option<Cow<'a, str>>> {
        if let Some(held) = self.tree() {
            let Some(key) = held.next_key() else {
                return Ok(None);
            };
            return Ok(Some(Cow::Owned(key)));
        }
        self.text_next_key(first)
    }

    #[inline]
    pub(crate) fn colon(&mut self) -> Result<()> {
        if self.is_value() {
            return Ok(());
        }
        self.text_colon()
    }

    pub(crate) fn end_object(&mut self) -> Result<()> {
        if let Some(held) = self.tree() {
            held.leave();
            return Ok(());
        }
        self.text_end_object()
    }

    #[cold]
    pub(crate) fn failed_in_object(&mut self, err: Error) -> Error {
        if self.is_value() {
            return err;
        }
        if self.peek() == Some(b'}') {
            self.pos += 1;
        }
        self.fix(err)
    }

    #[inline]
    pub(crate) fn next_element(&mut self, first: &mut bool) -> Result<bool> {
        if let Some(held) = self.tree() {
            return Ok(held.next_element());
        }
        self.text_next_element(first)
    }

    pub(crate) fn end_array(&mut self) -> Result<()> {
        if let Some(held) = self.tree() {
            held.leave();
            return Ok(());
        }
        self.text_end_array()
    }

    #[cold]
    pub(crate) fn failed_in_array(&mut self, err: Error) -> Error {
        if self.is_value() {
            return err;
        }
        match self.peek() {
            Some(b']') => self.pos += 1,
            Some(b',') => {
                self.pos += 1;
                self.peek();
            }
            _ => {}
        }
        self.fix(err)
    }

    #[cold]
    pub fn invalid_type(&mut self, expected: &str) -> Error {
        if let Some(held) = self.tree() {
            return held.invalid_type(expected);
        }
        let error = match self.peek().unwrap_or(0) {
            b'n' => {
                self.pos += 1;
                if let Err(error) = self.ident(b"ull") {
                    return error;
                }
                Error::invalid_type(Unexpected::Null, expected)
            }
            b't' => {
                self.pos += 1;
                if let Err(error) = self.ident(b"rue") {
                    return error;
                }
                Error::invalid_type(Unexpected::Bool(true), expected)
            }
            b'f' => {
                self.pos += 1;
                if let Err(error) = self.ident(b"alse") {
                    return error;
                }
                Error::invalid_type(Unexpected::Bool(false), expected)
            }
            b'-' | b'0'..=b'9' => match self.number() {
                Ok(num) => Error::invalid_type(num.unexpected(), expected),
                Err(error) => return error,
            },
            b'"' => match self.string() {
                Ok(text) => Error::invalid_type(Unexpected::Str(&text), expected),
                Err(error) => return error,
            },
            b'[' => Error::invalid_type(Unexpected::Seq, expected),
            b'{' => Error::invalid_type(Unexpected::Map, expected),
            _ => return self.peek_error(Syntax::ExpectedSomeValue),
        };
        self.fix(error)
    }

    #[cold]
    pub(crate) fn invalid_any(&mut self, expected: &str) -> Error {
        if self.is_value() {
            return self.invalid_type(expected);
        }
        match self.peek() {
            Some(byte @ (b'[' | b'{')) => {
                if let Err(error) = self.enter() {
                    return error;
                }
                self.leave();
                if byte == b'[' {
                    self.failed_in_array(Error::invalid_type(Unexpected::Seq, expected))
                } else {
                    self.failed_in_object(Error::invalid_type(Unexpected::Map, expected))
                }
            }
            _ => self.invalid_type(expected),
        }
    }

    #[cold]
    pub(crate) fn eof_value(&self) -> Error {
        self.peek_error(Syntax::EofWhileParsingValue)
    }

    pub(crate) fn skip_value(&mut self) -> Result<()> {
        if let Some(held) = self.tree() {
            held.take();
            return Ok(());
        }
        self.scanned(scan::value_end(self.src.as_bytes(), self.pos))
    }

    pub(crate) fn raw_value(&mut self) -> Result<Cow<'a, str>> {
        if let Some(held) = self.tree() {
            return Ok(Cow::Owned(crate::encode_string(&held.take_value())));
        }
        self.peek();
        let start = self.pos;
        self.skip_value()?;
        Ok(Cow::Borrowed(self.slice(start, self.pos)))
    }

    pub(crate) fn check_value(&mut self) -> Result<()> {
        if let Some(held) = self.tree() {
            held.take();
            return Ok(());
        }
        let Some(frame) = self.check_or_open()? else {
            return Ok(());
        };
        let base = self.open_depth() - 1;
        let mut stack = Stack::<_, WALK_INLINE>::default();
        stack.push(frame);
        match self.check_open(&mut stack, base) {
            Ok(()) => Ok(()),
            Err(error) => Err(self.unwind_check(&mut stack, error)),
        }
    }

    fn check_or_open(&mut self) -> Result<Option<Checking<'a>>> {
        match self.peek() {
            None => Err(self.peek_error(Syntax::EofWhileParsingValue)),
            Some(b'n') => {
                self.pos += 1;
                self.ident(b"ull").map(|()| None)
            }
            Some(b't') => {
                self.pos += 1;
                self.ident(b"rue").map(|()| None)
            }
            Some(b'f') => {
                self.pos += 1;
                self.ident(b"alse").map(|()| None)
            }
            Some(b'-' | b'0'..=b'9') => self.number().map(|_| None),
            Some(b'"') => self.string().map(|_| None),
            Some(b'[') => {
                self.enter()?;
                Ok(Some(Checking::Array { first: true }))
            }
            Some(b'{') => {
                self.enter()?;
                Ok(Some(Checking::Object {
                    first: true,
                    seen: SeenKeys::default(),
                }))
            }
            Some(_) => Err(self.peek_error(Syntax::ExpectedSomeValue)),
        }
    }

    fn check_open(
        &mut self,
        stack: &mut Stack<Checking<'a>, WALK_INLINE>,
        base: u16,
    ) -> Result<()> {
        // Bound: each pass reads text, as asserted below, so the text bounds the walk.
        loop {
            let Some(top) = stack.last_mut() else {
                return Ok(());
            };
            let before = self.pos;
            let more = match top {
                Checking::Array { first } => self.next_element(first)?,
                Checking::Object { first, seen } => match self.next_key(first)? {
                    Some(key) => {
                        self.colon()?;
                        if !seen.insert(key) {
                            return Err(Error::duplicate_field(seen.last()));
                        }
                        true
                    }
                    None => false,
                },
            };
            if more {
                if let Some(frame) = self.check_or_open()? {
                    stack.push(frame);
                }
            } else {
                match stack.pop() {
                    Some(Checking::Array { .. }) => self.end_array()?,
                    Some(Checking::Object { .. }) => self.end_object()?,
                    None => {}
                }
            }
            assert!(self.pos > before, "a check pass read no text");
            assert_eq!(base + stack.depth(), self.open_depth());
        }
    }

    #[cold]
    fn unwind_check(
        &mut self,
        stack: &mut Stack<Checking<'a>, WALK_INLINE>,
        mut error: Error,
    ) -> Error {
        // Bound: each pass pops a frame, of at most `DEPTH_MAX`.
        while let Some(frame) = stack.pop() {
            error = match frame {
                Checking::Array { .. } => self.failed_in_array(error),
                Checking::Object { .. } => self.failed_in_object(error),
            };
        }
        error
    }
}

#[inline]
fn word_at(src: &[u8], at: usize) -> Option<u64> {
    let chunk = src.get(at..at + 8)?;
    let mut word = [0_u8; 8];
    word.copy_from_slice(chunk);
    Some(u64::from_le_bytes(word))
}

#[inline]
const fn eight_digits(word: u64) -> Option<u64> {
    const ZEROS: u64 = u64::MAX / 255 * 0x30;
    const HIGH_NIBBLES: u64 = u64::MAX / 255 * 0xF0;
    let digits = word ^ ZEROS;
    if (digits | digits.wrapping_add(u64::MAX / 255 * 0x06)) & HIGH_NIBBLES != 0 {
        return None;
    }
    let pairs = (digits * 10 + (digits >> 8)) & 0x00FF_00FF_00FF_00FF;
    let fours = (pairs * 100 + (pairs >> 16)) & 0x0000_FFFF_0000_FFFF;
    Some((fours * 10_000 + (fours >> 32)) & 0xFFFF_FFFF)
}

#[cfg_attr(
    not(target_family = "wasm"),
    expect(
        clippy::inline_always,
        reason = "it sits in the predicted key's read in each loop"
    ),
    inline(always)
)]
#[cfg_attr(target_family = "wasm", inline)]
fn word_hit(src: &[u8], start: usize, field: &KeyField) -> bool {
    let quoted = usize::from(field.len);
    if quoted.wrapping_sub(1) >= 16 {
        return false;
    }
    let [first, last] = field.words;
    let (first, last) = (u64::from_le_bytes(first), u64::from_le_bytes(last));
    let Some(word) = word_at(src, start) else {
        return quoted <= 8 && tail_hit(src, start, quoted, first);
    };
    let hit = if quoted <= 8 {
        word & (u64::MAX >> (64 - 8 * quoted)) == first
    } else {
        word == first && word_at(src, start + quoted - 8) == Some(last)
    };
    #[cfg(feature = "invariant-checks")]
    assert_eq!(
        hit,
        words_spell(src, start, field),
        "a key's word compare disagrees with its bytes"
    );
    hit
}

#[cold]
#[inline(never)]
fn tail_hit(src: &[u8], start: usize, quoted: usize, first: u64) -> bool {
    let Some(tail) = src.get(start..) else {
        return false;
    };
    if tail.is_empty() || tail.len() >= 8 {
        return false;
    }
    let mut word = [0_u8; 8];
    for (slot, byte) in word.iter_mut().zip(tail) {
        *slot = *byte;
    }
    u64::from_le_bytes(word) & (u64::MAX >> (64 - 8 * quoted)) == first
}

#[cfg(feature = "invariant-checks")]
fn words_spell(src: &[u8], start: usize, field: &KeyField) -> bool {
    let quoted = usize::from(field.len);
    let [first, last] = field.words;
    let mut spelled: Vec<u8> = first.iter().copied().take(quoted.min(8)).collect();
    if quoted > 8 {
        spelled.extend(last.iter().skip(16 - quoted));
    }
    src.get(start..start + quoted) == Some(&spelled[..])
}

fn spells(src: &[u8], start: usize, name: &[u8]) -> bool {
    let mut at = 0;
    // Bound: one pass per byte of the name.
    while let Some(&byte) = name.get(at) {
        if src.get(start + at).copied() != Some(byte) {
            return false;
        }
        at += 1;
    }
    src.get(start + at).copied() == Some(b'"')
}

#[inline]
fn quoted_is(
    src: &[u8],
    start: usize,
    table: StructTable<'_>,
    index: usize,
    field: &KeyField,
) -> bool {
    if usize::from(field.len) <= 16 {
        return word_hit(src, start, field);
    }
    if !table.names_only {
        return false;
    }
    match table.key(index) {
        Some(name) => spells(src, start, name.as_bytes()),
        None => false,
    }
}

#[cold]
pub(crate) fn predicted_name(table: StructTable<'_>, index: usize) -> String {
    let Some(field) = table.order.get(index) else {
        return String::new();
    };
    let mut bytes = quoted_bytes(table, index, field).unwrap_or_default();
    bytes.pop();
    String::from_utf8(bytes).unwrap_or_default()
}

fn quoted_bytes(table: StructTable<'_>, index: usize, field: &KeyField) -> Option<Vec<u8>> {
    let quoted = usize::from(field.len);
    let [first, last] = field.words;
    if quoted <= 8 {
        return first.get(..quoted).map(<[u8]>::to_vec);
    }
    if quoted <= 16 {
        let mut bytes = first.to_vec();
        bytes.extend(last.get(16 - quoted..)?);
        return Some(bytes);
    }
    if !table.names_only {
        return None;
    }
    let name = table.key(index)?;
    Some(name.bytes().chain(std::iter::once(b'"')).collect())
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum KeyIs {
    Hit,
    End,
    Other,
    Unread,
}

pub(crate) struct Text<'p, 'a>(&'p mut Parser<'a>);

impl<'a> std::ops::Deref for Text<'_, 'a> {
    type Target = Parser<'a>;

    #[inline]
    fn deref(&self) -> &Parser<'a> {
        self.0
    }
}

impl<'a> std::ops::DerefMut for Text<'_, 'a> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Parser<'a> {
        self.0
    }
}

impl<'a> Text<'_, 'a> {
    #[inline]
    pub(crate) fn eat(&mut self) {
        self.0.text_eat();
    }

    #[inline]
    pub(crate) fn peek(&mut self) -> Option<u8> {
        self.0.text_peek()
    }

    #[inline]
    pub(crate) fn ident(&mut self, rest: &[u8]) -> Result<()> {
        self.0.text_ident(rest)
    }

    #[inline]
    pub(crate) fn enter(&mut self) -> Result<()> {
        self.0.text_enter()
    }

    #[inline]
    pub(crate) fn string(&mut self) -> Result<Cow<'a, str>> {
        self.0.text_string()
    }

    #[inline]
    pub(crate) fn number(&mut self) -> Result<Num> {
        self.0.text_number()
    }

    #[inline]
    pub(crate) fn next_key(&mut self, first: &mut bool) -> Result<Option<Cow<'a, str>>> {
        self.0.text_next_key(first)
    }

    #[inline]
    pub(crate) fn colon(&mut self) -> Result<()> {
        self.0.text_colon()
    }

    #[inline]
    pub(crate) fn end_object(&mut self) -> Result<()> {
        self.0.text_end_object()
    }

    #[inline]
    pub(crate) fn next_element(&mut self, first: &mut bool) -> Result<bool> {
        self.0.text_next_element(first)
    }

    #[inline]
    pub(crate) fn end_array(&mut self) -> Result<()> {
        self.0.text_end_array()
    }
}

impl<'a> Parser<'a> {
    #[inline]
    pub(crate) fn text_eat(&mut self) {
        self.pos += 1;
    }

    #[inline]
    pub(crate) fn text_key_is(
        &mut self,
        first: bool,
        table: StructTable<'_>,
        next: usize,
    ) -> KeyIs {
        let src = self.src.as_bytes();
        let mut at = scan::blank_end(src, self.pos);
        if src.get(at).copied() == Some(b'}') {
            self.pos = at;
            return KeyIs::End;
        }
        if !first {
            if src.get(at).copied() != Some(b',') {
                return KeyIs::Unread;
            }
            at = scan::blank_end(src, at + 1);
        }
        if src.get(at).copied() != Some(b'"') {
            return KeyIs::Unread;
        }
        let start = at + 1;
        if let Some(field) = table.order.get(next)
            && quoted_is(src, start, table, next, field)
        {
            self.pos = start + usize::from(field.len);
            return KeyIs::Hit;
        }
        self.pos = at;
        KeyIs::Other
    }

    #[cfg_attr(
        not(target_family = "wasm"),
        expect(
            clippy::inline_always,
            reason = "it sits in the predicted key's read in each loop"
        ),
        inline(always)
    )]
    #[cfg_attr(target_family = "wasm", inline)]
    pub(crate) fn text_predicted(
        &mut self,
        first: bool,
        table: StructTable<'_>,
        next: usize,
    ) -> bool {
        let src = self.src.as_bytes();
        let Some(field) = table.order.get(next) else {
            return false;
        };
        let mut at = scan::blank_end(src, self.pos);
        if !first {
            if src.get(at).copied() != Some(b',') {
                return false;
            }
            at = scan::blank_end(src, at + 1);
        }
        if src.get(at).copied() != Some(b'"') {
            return false;
        }
        let start = at + 1;
        if !word_hit(src, start, field) {
            return false;
        }
        at = scan::blank_end(src, start + usize::from(field.len));
        if src.get(at).copied() != Some(b':') {
            return false;
        }
        self.pos = at + 1;
        true
    }

    #[inline]
    pub(crate) fn text_plain_unsigned(&mut self, max: u64) -> Option<u64> {
        const DIGITS_MAX: usize = 19;
        let first = self.text_peek()?;
        if !first.is_ascii_digit() {
            return None;
        }
        let start = self.pos;
        let src = self.src.as_bytes();
        let mut value = u64::from(first - b'0');
        let mut at = start + 1;
        if first != b'0' {
            let end = src.len().min(start + DIGITS_MAX);
            // Bound: two passes take 16 of the `DIGITS_MAX` digits.
            while at + 8 <= end {
                let Some(eight) = word_at(src, at).and_then(eight_digits) else {
                    break;
                };
                value = value * 100_000_000 + eight;
                at += 8;
            }
            // Bound: at most `DIGITS_MAX` digits.
            while at < end {
                let Some(digit @ b'0'..=b'9') = src.get(at).copied() else {
                    break;
                };
                value = value * 10 + u64::from(digit - b'0');
                at += 1;
            }
        }
        let next = src.get(at).map_or(0, |byte| byte | 0x20);
        if value > max || matches!(next, b'.'..=b'9' | b'e') {
            return None;
        }
        self.pos = at;
        Some(value)
    }

    #[inline]
    pub(crate) fn text_peek(&mut self) -> Option<u8> {
        match self.byte() {
            Some(b' ' | b'\n' | b'\t' | b'\r') => {
                self.pos = scan::blank_end(self.src.as_bytes(), self.pos + 1);
                self.byte()
            }
            other => other,
        }
    }

    pub(crate) fn text_ident(&mut self, rest: &[u8]) -> Result<()> {
        let end = scan::literal_end(self.src.as_bytes(), self.pos, rest);
        self.scanned(end)
    }

    #[inline]
    pub(crate) fn text_enter(&mut self) -> Result<()> {
        assert!(
            self.remaining_depth > 0,
            "entered a container after the depth refusal"
        );
        self.remaining_depth -= 1;
        if self.remaining_depth == 0 {
            return Err(self.peek_error(Syntax::RecursionLimitExceeded));
        }
        self.pos += 1;
        Ok(())
    }

    #[inline]
    pub(crate) fn text_string(&mut self) -> Result<Cow<'a, str>> {
        self.pos += 1;
        let start = self.pos;
        self.skip_to_escape();
        match self.byte() {
            Some(b'"') => {
                let text = self.slice(start, self.pos);
                self.pos += 1;
                Ok(Cow::Borrowed(text))
            }
            _ => Ok(Cow::Owned(self.escaped_string(start)?)),
        }
    }

    #[inline]
    pub(crate) fn text_number(&mut self) -> Result<Num> {
        let positive = if self.byte() == Some(b'-') {
            self.pos += 1;
            false
        } else {
            true
        };
        self.integer(positive)
    }

    #[inline]
    pub(crate) fn text_next_key(&mut self, first: &mut bool) -> Result<Option<Cow<'a, str>>> {
        let peek = match self.text_peek() {
            Some(b'}') => return Ok(None),
            Some(byte) if *first => {
                *first = false;
                if byte != b'"' {
                    return Err(self.peek_error(Syntax::KeyMustBeAString));
                }
                byte
            }
            Some(b',') => {
                self.pos += 1;
                match self.text_peek() {
                    Some(b'"') => b'"',
                    Some(b'}') => return Err(self.peek_error(Syntax::TrailingComma)),
                    Some(_) => return Err(self.peek_error(Syntax::KeyMustBeAString)),
                    None => return Err(self.peek_error(Syntax::EofWhileParsingValue)),
                }
            }
            Some(_) => return Err(self.peek_error(Syntax::ExpectedObjectCommaOrEnd)),
            None => return Err(self.peek_error(Syntax::EofWhileParsingObject)),
        };
        assert_eq!(peek, b'"');
        Ok(Some(self.text_string()?))
    }

    #[inline]
    pub(crate) fn text_colon(&mut self) -> Result<()> {
        match self.text_peek() {
            Some(b':') => {
                self.pos += 1;
                Ok(())
            }
            Some(_) => Err(self.peek_error(Syntax::ExpectedColon)),
            None => Err(self.peek_error(Syntax::EofWhileParsingObject)),
        }
    }

    pub(crate) fn text_end_object(&mut self) -> Result<()> {
        self.leave();
        match self.text_peek() {
            Some(b'}') => {
                self.pos += 1;
                Ok(())
            }
            Some(b',') => Err(self.peek_error(Syntax::TrailingComma)),
            Some(_) => Err(self.peek_error(Syntax::TrailingCharacters)),
            None => Err(self.peek_error(Syntax::EofWhileParsingObject)),
        }
    }

    #[inline]
    pub(crate) fn text_next_element(&mut self, first: &mut bool) -> Result<bool> {
        match self.text_peek() {
            Some(b']') => Ok(false),
            Some(_) if *first => {
                *first = false;
                Ok(true)
            }
            Some(b',') => {
                self.pos += 1;
                match self.text_peek() {
                    Some(b']') => Err(self.peek_error(Syntax::TrailingComma)),
                    Some(_) => Ok(true),
                    None => Err(self.peek_error(Syntax::EofWhileParsingValue)),
                }
            }
            Some(_) => Err(self.peek_error(Syntax::ExpectedListCommaOrEnd)),
            None => Err(self.peek_error(Syntax::EofWhileParsingList)),
        }
    }

    pub(crate) fn text_end_array(&mut self) -> Result<()> {
        self.leave();
        match self.text_peek() {
            Some(b']') => {
                self.pos += 1;
                Ok(())
            }
            Some(b',') => {
                self.pos += 1;
                match self.text_peek() {
                    Some(b']') => Err(self.peek_error(Syntax::TrailingComma)),
                    _ => Err(self.peek_error(Syntax::TrailingCharacters)),
                }
            }
            Some(_) => Err(self.peek_error(Syntax::TrailingCharacters)),
            None => Err(self.peek_error(Syntax::EofWhileParsingList)),
        }
    }
}

enum Checking<'a> {
    Array { first: bool },
    Object { first: bool, seen: SeenKeys<'a> },
}

#[derive(Default)]
struct SeenKeys<'a> {
    keys: Vec<Cow<'a, str>>,
    #[expect(
        clippy::disallowed_types,
        reason = "only asked whether it holds a key, so its order reaches nothing"
    )]
    set: std::collections::HashSet<Cow<'a, str>>,
}

impl<'a> SeenKeys<'a> {
    const SCANNED: usize = 16;

    fn insert(&mut self, key: Cow<'a, str>) -> bool {
        if self.set.is_empty() {
            let repeated = self.keys.contains(&key);
            self.keys.push(key);
            if repeated {
                return false;
            }
            if self.keys.len() > Self::SCANNED {
                self.set.extend(self.keys.drain(..));
            }
            return true;
        }
        let fresh = !self.set.contains(&key);
        if fresh {
            self.set.insert(key);
        } else {
            self.keys.push(key);
        }
        fresh
    }

    fn last(&self) -> &str {
        match self.keys.last() {
            Some(key) => key,
            None => "",
        }
    }
}

#[cfg(kani)]
mod proofs;
