use alloc::vec::Vec;
use core::cmp::Ordering;
use core::str::FromStr;

use ct_base64::Alphabet;

use super::lex::{Args, Item};
use super::{PARAMS_MAX, ParseError};

pub(crate) const RSA_ID_LEN: usize = 20;
const B64_GROUP_CHARS: usize = 4;
const B64_GROUP_BYTES: usize = 3;

#[expect(clippy::manual_map, reason = "Aeneas takes a match, not a closure")]
pub(crate) fn byte_at(bytes: &[u8], index: usize) -> Option<u8> {
    match bytes.get(index) {
        Some(&byte) => Some(byte),
        None => None,
    }
}

pub(crate) fn byte_from(bytes: &[u8], from: usize, byte: u8) -> usize {
    let mut index = from;
    // Bound: at most `bytes.len()` passes.
    while index < bytes.len() && byte_at(bytes, index) != Some(byte) {
        index += 1;
    }
    index
}

#[derive(Clone, Copy)]
pub(crate) enum Class {
    Digit,
    Hex,
    Alnum,
    AlnumDash,
    DigitDot,
    AsciiSpace,
}

#[expect(
    clippy::manual_is_ascii_check,
    reason = "Aeneas takes a byte range, not a core ASCII method"
)]
fn in_class(byte: u8, class: Class) -> bool {
    match class {
        Class::Digit => matches!(byte, b'0'..=b'9'),
        Class::Hex => matches!(byte, b'0'..=b'9' | b'a'..=b'f' | b'A'..=b'F'),
        Class::Alnum => matches!(byte, b'0'..=b'9' | b'a'..=b'z' | b'A'..=b'Z'),
        Class::AlnumDash => matches!(byte, b'0'..=b'9' | b'a'..=b'z' | b'A'..=b'Z' | b'-'),
        Class::DigitDot => matches!(byte, b'0'..=b'9' | b'.'),
        Class::AsciiSpace => matches!(byte, b' ' | b'\t' | b'\n' | b'\x0C' | b'\r'),
    }
}

fn byte_in(bytes: &[u8], index: usize, class: Class) -> bool {
    match byte_at(bytes, index) {
        Some(byte) => in_class(byte, class),
        None => false,
    }
}

pub(crate) fn run_end(bytes: &[u8], from: usize, class: Class, inside: bool) -> usize {
    let mut index = from;
    // Bound: at most `bytes.len()` passes.
    while index < bytes.len() && byte_in(bytes, index, class) == inside {
        index += 1;
    }
    index
}

pub(crate) fn all_in(text: &str, class: Class) -> bool {
    let bytes = text.as_bytes();
    run_end(bytes, 0, class, true) == bytes.len()
}

pub(crate) trait Pieces<'a> {
    type Error;

    fn piece(&mut self, text: &'a str, start: usize, end: usize) -> Result<(), Self::Error>;
}

fn split_step<'a, P: Pieces<'a>>(
    text: &'a str,
    start: usize,
    separator: u8,
    skip_empty: bool,
    pieces: &mut P,
) -> Result<Option<usize>, P::Error> {
    let end = byte_from(text.as_bytes(), start, separator);
    if !skip_empty || end > start {
        pieces.piece(text, start, end)?;
    }
    if end >= text.len() {
        Ok(None)
    } else {
        Ok(Some(end + 1))
    }
}

pub(crate) fn split<'a, P: Pieces<'a>>(
    text: &'a str,
    separator: u8,
    skip_empty: bool,
    pieces: &mut P,
) -> Result<(), P::Error> {
    let mut outcome = Ok(());
    let mut start = 0;
    let mut open = true;
    // Bound: each pass moves `start` past one separator of `text`.
    while open {
        match split_step(text, start, separator, skip_empty, pieces) {
            Ok(Some(next)) => start = next,
            Ok(None) => open = false,
            Err(error) => {
                outcome = Err(error);
                open = false;
            }
        }
    }
    outcome
}

pub(crate) trait Arguments<'a> {
    fn argument(&mut self, argument: &'a str) -> Result<(), ParseError>;
}

fn argument_step<'a, A: Arguments<'a>>(
    values: &mut Args<'a>,
    arguments: &mut A,
) -> Result<bool, ParseError> {
    match values.next_arg() {
        Some(argument) => {
            arguments.argument(argument)?;
            Ok(true)
        }
        None => Ok(false),
    }
}

pub(crate) fn each_arg<'a, A: Arguments<'a>>(
    values: &mut Args<'a>,
    arguments: &mut A,
) -> Result<(), ParseError> {
    let mut outcome = Ok(());
    let mut open = true;
    // Bound: each pass consumes one argument of `values`.
    while open {
        match argument_step(values, arguments) {
            Ok(true) => {}
            Ok(false) => open = false,
            Err(error) => {
                outcome = Err(error);
                open = false;
            }
        }
    }
    outcome
}

pub(crate) trait Probe {
    fn hit(&self, index: usize) -> bool;
}

pub(crate) fn first_hit<P: Probe>(probe: &P, len: usize) -> Option<usize> {
    let mut found = None;
    let mut index = 0;
    // Bound: at most `len` passes.
    while found.is_none() && index < len {
        if probe.hit(index) {
            found = Some(index);
        }
        index += 1;
    }
    found
}

pub(crate) trait Visit {
    fn visit(&mut self, index: usize);
}

pub(crate) fn visit_all<V: Visit>(visitor: &mut V, len: usize) {
    let mut index = 0;
    // Bound: `len` passes.
    while index < len {
        visitor.visit(index);
        index += 1;
    }
}

struct Equal<'l, 's, 't> {
    list: &'l [&'s str],
    text: &'t str,
}

impl Probe for Equal<'_, '_, '_> {
    fn hit(&self, index: usize) -> bool {
        match self.list.get(index) {
            Some(entry) => *entry == self.text,
            None => false,
        }
    }
}

pub(crate) fn contains_str(list: &[&str], text: &str) -> bool {
    first_hit(&Equal { list, text }, list.len()).is_some()
}

pub(crate) fn next<'a>(args: &mut Args<'a>, field: &'static str) -> Result<&'a str, ParseError> {
    match args.next_arg() {
        Some(arg) => Ok(arg),
        None => Err(ParseError::MissingArgument(field)),
    }
}

pub(crate) fn parse<T: FromStr>(args: &mut Args<'_>, field: &'static str) -> Result<T, ParseError> {
    match next(args, field)?.parse() {
        Ok(value) => Ok(value),
        Err(_) => Err(ParseError::InvalidArgument(field)),
    }
}

pub(crate) fn no_extra(args: &mut Args<'_>, keyword: &'static str) -> Result<(), ParseError> {
    if args.is_empty() {
        Ok(())
    } else {
        Err(ParseError::ExtraArgument(keyword))
    }
}

pub(crate) fn no_object(item: Item<'_>, keyword: &'static str) -> Result<(), ParseError> {
    match item.object {
        Some(_) => Err(ParseError::UnexpectedObject(keyword)),
        None => Ok(()),
    }
}

pub(crate) fn object<'a>(
    item: Item<'a>,
    keyword: &'static str,
    label: &str,
    other_label: &str,
) -> Result<&'a str, ParseError> {
    let Some(object) = item.object else {
        return Err(ParseError::MissingObject(keyword));
    };
    if object.label != label && object.label != other_label {
        return Err(ParseError::ObjectLabel(keyword));
    }
    Ok(object.data)
}

fn base64_standard(text: &[u8]) -> Option<Vec<u8>> {
    ct_base64::decode(text, Alphabet::Standard).ok()
}

fn base64_unpadded(text: &[u8]) -> Option<Vec<u8>> {
    ct_base64::decode(text, Alphabet::StandardUnpadded).ok()
}

pub(crate) fn object_bytes(data: &str, out: &mut [u8]) -> Option<usize> {
    let bytes = data.as_bytes();
    let mut text = Vec::new();
    text.reserve_exact(bytes.len());
    let mut index = 0;
    // Bound: at most `bytes.len()` passes.
    while index < bytes.len() {
        if let Some(byte) = byte_at(bytes, index)
            && byte != b'\n'
        {
            text.push(byte);
        }
        index += 1;
    }
    let decoded = base64_standard(&text)?;
    let copied = if decoded.len() < out.len() {
        decoded.len()
    } else {
        out.len()
    };
    if let Some(slots) = out.get_mut(..copied)
        && let Some(head) = decoded.get(..copied)
    {
        slots.copy_from_slice(head);
    }
    Some(decoded.len())
}

pub(crate) fn object_len(data: &str) -> Option<usize> {
    let mut none = [0u8; 0];
    object_bytes(data, &mut none)
}

pub(crate) fn hex_digit(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

fn hex_at(bytes: &[u8], index: usize) -> Option<u8> {
    match byte_at(bytes, index) {
        Some(byte) => hex_digit(byte),
        None => None,
    }
}

pub(crate) fn fingerprint(text: &str) -> Option<[u8; RSA_ID_LEN]> {
    let bytes = text.as_bytes();
    if bytes.len() != 2 * RSA_ID_LEN {
        return None;
    }
    let mut out = [0; RSA_ID_LEN];
    let mut valid = true;
    let mut index = 0;
    // Bound: RSA_ID_LEN passes.
    while valid && index < RSA_ID_LEN {
        match (hex_at(bytes, 2 * index), hex_at(bytes, 2 * index + 1)) {
            (Some(high), Some(low)) => {
                if let Some(slot) = out.get_mut(index) {
                    *slot = (high << 4) | low;
                }
            }
            _ => valid = false,
        }
        index += 1;
    }
    if valid { Some(out) } else { None }
}

pub(crate) fn is_hex_bytes(text: &str) -> bool {
    text.len() & 1 == 0 && all_in(text, Class::Hex)
}

fn array_of<const N: usize>(bytes: &[u8]) -> Option<[u8; N]> {
    match bytes.split_first_chunk::<N>() {
        Some((head, rest)) => {
            if rest.is_empty() {
                Some(*head)
            } else {
                None
            }
        }
        None => None,
    }
}

pub(crate) fn b64_fixed<const N: usize>(text: &str) -> Option<[u8; N]> {
    if text.len() > N.div_ceil(B64_GROUP_BYTES) * B64_GROUP_CHARS {
        return None;
    }
    match ct_base64::decode_padding_optional(text.as_bytes()) {
        Ok(decoded) => array_of(&decoded),
        Err(_) => None,
    }
}

pub(crate) fn b64_unpadded_fixed<const N: usize>(text: &str) -> Option<[u8; N]> {
    if text.len() > N.div_ceil(B64_GROUP_BYTES) * B64_GROUP_CHARS {
        return None;
    }
    match base64_unpadded(text.as_bytes()) {
        Some(decoded) => array_of(&decoded),
        None => None,
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Entry<T> {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) value: T,
}

fn compare_key<T>(text: &str, entries: &[Entry<T>], index: usize, name: &str) -> Ordering {
    match entries.get(index) {
        Some(entry) => match text.get(entry.start..entry.end) {
            Some(key) => key.cmp(name),
            None => Ordering::Less,
        },
        None => Ordering::Greater,
    }
}

pub(crate) fn search<T>(text: &str, entries: &[Entry<T>], name: &str) -> (bool, usize) {
    let mut low = 0;
    let mut high = entries.len();
    let mut found = false;
    // Bound: the range `low..high` halves on each pass.
    while !found && low < high {
        let middle = low + (high - low) / 2;
        match compare_key(text, entries, middle, name) {
            Ordering::Less => low = middle + 1,
            Ordering::Greater => high = middle,
            Ordering::Equal => {
                found = true;
                low = middle;
            }
        }
    }
    (found, low)
}

fn put_entry<T>(text: &str, entries: &mut Vec<Entry<T>>, entry: Entry<T>) {
    let name = text.get(entry.start..entry.end).unwrap_or("");
    match search(text, entries, name) {
        (true, index) => {
            entries.remove(index);
            insert_at(entries, index, entry);
        }
        (false, index) => insert_at(entries, index, entry),
    }
}

#[inline]
pub(crate) fn insert_at<T>(entries: &mut Vec<T>, index: usize, value: T) {
    entries.insert(index, value);
}

pub(crate) fn entry_key<'a, T>(text: &'a str, entry: &Entry<T>) -> &'a str {
    text.get(entry.start..entry.end).unwrap_or("")
}

#[derive(Clone, Debug, Default)]
pub(crate) struct Pairs<'a, T> {
    text: &'a str,
    entries: Vec<Entry<T>>,
}

impl<T: Copy> Pairs<'_, T> {
    #[expect(clippy::manual_map, reason = "Aeneas takes a match, not a closure")]
    pub(crate) fn get(&self, name: &str) -> Option<T> {
        match search(self.text, &self.entries, name) {
            (true, index) => match self.entries.get(index) {
                Some(entry) => Some(entry.value),
                None => None,
            },
            (false, _) => None,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Params<'a> {
    pairs: Pairs<'a, i32>,
}

impl PartialEq for Params<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.iter().eq(other.iter())
    }
}

impl Eq for Params<'_> {}

impl<'a> Params<'a> {
    pub fn get(&self, name: &str) -> Option<i32> {
        self.pairs.get(name)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&'a str, i32)> + '_ {
        let text = self.pairs.text;
        self.pairs
            .entries
            .iter()
            .map(move |entry| (entry_key(text, entry), entry.value))
    }

    pub(crate) fn parse(text: &'a str, field: &'static str) -> Result<Self, ParseError> {
        Ok(Self {
            pairs: param_values(text, field)?,
        })
    }
}

struct PairParser<T> {
    entries: Vec<Entry<T>>,
    field: &'static str,
}

impl<'a, T: FromStr> Pieces<'a> for PairParser<T> {
    type Error = ParseError;

    fn piece(&mut self, text: &'a str, start: usize, end: usize) -> Result<(), ParseError> {
        let pair = text.get(start..end).unwrap_or("");
        let equals = byte_from(pair.as_bytes(), 0, b'=');
        if equals == pair.len() {
            return Err(ParseError::InvalidArgument(self.field));
        }
        let Ok(value) = pair.get(equals + 1..).unwrap_or("").parse() else {
            return Err(ParseError::InvalidArgument(self.field));
        };
        let entry = Entry {
            start,
            end: start + equals,
            value,
        };
        put_entry(text, &mut self.entries, entry);
        if self.entries.len() > PARAMS_MAX {
            return Err(ParseError::TooMany(self.field));
        }
        Ok(())
    }
}

pub(crate) fn param_values<'a, T: FromStr>(
    text: &'a str,
    field: &'static str,
) -> Result<Pairs<'a, T>, ParseError> {
    let mut parser = PairParser {
        entries: Vec::new(),
        field,
    };
    split(text, b' ', true, &mut parser)?;
    Ok(Pairs {
        text,
        entries: parser.entries,
    })
}
