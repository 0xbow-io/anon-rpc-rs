use super::args::byte_at;
use super::{DOCUMENTS_LEN_MAX, ParseError};

pub(crate) const KEYWORD_LEN_MAX: usize = 255;
const BEGIN: &str = "-----BEGIN ";
const END: &str = "-----END ";
const TAG_END: &str = "-----";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Object<'a> {
    pub(crate) label: &'a str,
    pub(crate) data: &'a str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Item<'a> {
    pub(crate) keyword: &'a str,
    pub(crate) line: &'a str,
    args: &'a str,
    pub(crate) object: Option<Object<'a>>,
}

impl<'a> Item<'a> {
    pub fn keyword(self) -> &'a str {
        self.keyword
    }

    pub fn has_object(self) -> bool {
        self.object.is_some()
    }

    pub(crate) fn args(self) -> Args<'a> {
        Args { rest: self.args }
    }

    pub(crate) fn keyword_and_separator(self) -> &'a str {
        self.line
            .get(..self.line.len() - self.args.len())
            .unwrap_or(self.line)
    }
}

pub(crate) fn is_space(bytes: &[u8], index: usize) -> bool {
    matches!(byte_at(bytes, index), Some(b' ' | b'\t'))
}

pub(crate) fn space_from(bytes: &[u8], from: usize) -> usize {
    let mut index = from;
    // Bound: at most `bytes.len()` passes, since `get` past the end is `None`.
    while index < bytes.len() && !is_space(bytes, index) {
        index += 1;
    }
    index
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Args<'a> {
    rest: &'a str,
}

impl<'a> Args<'a> {
    fn trim(&mut self) {
        let bytes = self.rest.as_bytes();
        let mut start = 0;
        // Bound: at most `bytes.len()` passes, since `get` past the end is `None`.
        while is_space(bytes, start) {
            start += 1;
        }
        self.rest = self.rest.get(start..).unwrap_or("");
    }

    pub(crate) fn next_arg(&mut self) -> Option<&'a str> {
        self.trim();
        if self.rest.is_empty() {
            return None;
        }
        let end = space_from(self.rest.as_bytes(), 0);
        let arg = self.rest.get(..end).unwrap_or(self.rest);
        self.rest = self.rest.get(end + 1..).unwrap_or("");
        Some(arg)
    }

    pub(crate) fn remaining(&mut self) -> &'a str {
        self.trim();
        core::mem::take(&mut self.rest)
    }

    pub(crate) fn is_empty(&mut self) -> bool {
        self.trim();
        self.rest.is_empty()
    }

    pub(crate) fn next_two_args(&mut self) -> &'a str {
        self.trim();
        let bytes = self.rest.as_bytes();
        let first = space_from(bytes, 0);
        let end = if first < bytes.len() {
            space_from(bytes, first + 1)
        } else {
            bytes.len()
        };
        let taken = self.rest.get(..end).unwrap_or(self.rest);
        self.rest = self.rest.get(end..).unwrap_or("");
        taken
    }
}

#[derive(Clone, Copy)]
pub struct Lexer<'a> {
    text: &'a str,
    position: usize,
    line_end: usize,
}

impl core::fmt::Debug for Lexer<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Lexer")
            .field("text", &self.text)
            .field("position", &self.position)
            .finish()
    }
}

fn newline_from(text: &str, from: usize) -> usize {
    match text.get(from..) {
        Some(rest) => match rest.find('\n') {
            Some(len) => from + len,
            None => text.len(),
        },
        None => text.len(),
    }
}

impl<'a> Lexer<'a> {
    pub fn new(text: &'a str) -> Self {
        Self {
            text,
            position: 0,
            line_end: newline_from(text, 0),
        }
    }

    fn seek(&mut self, position: usize) {
        self.position = position;
        self.line_end = newline_from(self.text, position);
    }

    fn next_line_start(self) -> usize {
        if self.line_end < self.text.len() {
            self.line_end + 1
        } else {
            self.text.len()
        }
    }

    pub(crate) fn position(self) -> usize {
        self.position
    }

    pub(crate) fn rest(self) -> &'a str {
        self.text.get(self.position..).unwrap_or("")
    }

    fn at_dash(self) -> bool {
        matches!(byte_at(self.text.as_bytes(), self.position), Some(b'-'))
    }

    pub(crate) fn peek_line_text(self) -> Option<&'a str> {
        if self.position >= self.text.len() {
            return None;
        }
        Some(self.text.get(self.position..self.line_end).unwrap_or(""))
    }

    pub(crate) fn take_line(&mut self) -> Option<&'a str> {
        let line = self.peek_line_text()?;
        self.seek(self.next_line_start());
        Some(line)
    }

    pub(crate) fn text_since(self, start: usize) -> &'a str {
        self.text.get(start..self.position).unwrap_or("")
    }

    pub(crate) fn peek_keyword(self) -> Result<Option<&'a str>, ParseError> {
        match self.peek_line_text() {
            Some(line) => Ok(Some(keyword(line)?)),
            None => Ok(None),
        }
    }

    pub fn next_item(&mut self) -> Result<Option<Item<'a>>, ParseError> {
        let Some(line) = self.peek_line_text() else {
            return Ok(None);
        };
        let keyword = keyword(line)?;
        self.seek(self.next_line_start());
        let args = line.get(keyword.len() + 1..).unwrap_or("");
        let object = if self.at_dash() {
            match self.object() {
                Ok(object) => Some(object),
                Err(error) => {
                    self.seek(self.text.len());
                    return Err(error);
                }
            }
        } else {
            None
        };
        Ok(Some(Item {
            keyword,
            line,
            args,
            object,
        }))
    }

    pub(crate) fn object(&mut self) -> Result<Object<'a>, ParseError> {
        let begin = self.take_line().ok_or(ParseError::ObjectMissingFooter)?;
        let label = delimiter(begin, BEGIN)?;
        let data_start = self.position;
        let Some(data_end) = data_end(self.text, self.position, self.line_end) else {
            return Err(ParseError::ObjectMissingFooter);
        };
        self.seek(data_end);
        let data = self.text.get(data_start..data_end).unwrap_or("");
        let end = self.take_line().ok_or(ParseError::ObjectMissingFooter)?;
        if delimiter(end, END)? != label {
            return Err(ParseError::ObjectLabels);
        }
        Ok(Object { label, data })
    }
}

fn data_end(text: &str, start: usize, first_line_end: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut position = start;
    let mut line_end = first_line_end;
    let mut missing = false;
    // Bound: each pass consumes one line of the input, which is finite.
    while !missing && !matches!(byte_at(bytes, position), Some(b'-')) {
        if line_end < bytes.len() {
            position = line_end + 1;
            line_end = newline_from(text, position);
        } else {
            missing = true;
        }
    }
    if missing { None } else { Some(position) }
}

fn keyword(line: &str) -> Result<&str, ParseError> {
    let bytes = line.as_bytes();
    let window = bytes.get(..=KEYWORD_LEN_MAX).unwrap_or(bytes);
    let end = window
        .iter()
        .position(|byte| matches!(byte, b' ' | b'\t' | 0))
        .unwrap_or(window.len());
    let keyword = line.get(..end).unwrap_or(line);
    let stop = bytes.get(end).copied();
    if keyword.is_empty() || keyword.len() > KEYWORD_LEN_MAX || stop == Some(0) {
        return Err(ParseError::Keyword);
    }
    Ok(keyword)
}

pub(crate) fn has_prefix(text: &str, prefix: &str) -> bool {
    text.as_bytes().get(..prefix.len()) == Some(prefix.as_bytes())
}

pub(crate) fn has_suffix(text: &str, suffix: &str) -> bool {
    let bytes = text.as_bytes();
    bytes.len() >= suffix.len()
        && bytes.get(bytes.len() - suffix.len()..) == Some(suffix.as_bytes())
}

fn delimiter<'a>(line: &'a str, start: &str) -> Result<&'a str, ParseError> {
    if line.len() < start.len() + TAG_END.len()
        || !has_prefix(line, start)
        || !has_suffix(line, TAG_END)
    {
        return Err(ParseError::ObjectDelimiters);
    }
    line.get(start.len()..line.len() - TAG_END.len())
        .ok_or(ParseError::ObjectDelimiters)
}

#[derive(Clone, Debug)]
pub struct Document<'a, T> {
    pub text: &'a str,
    pub parsed: Result<T, ParseError>,
}

pub(crate) trait Netdoc<'a>: Sized {
    fn is_intro(keyword: &str) -> bool;

    fn parse_document(lexer: &mut Lexer<'a>) -> Result<Self, ParseError>;
}

#[derive(Clone, Debug)]
pub struct Documents<'a, T> {
    lexer: Lexer<'a>,
    finished: bool,
    parsed: core::marker::PhantomData<T>,
}

impl<'a, T> Documents<'a, T> {
    pub(crate) fn new(text: &'a str) -> Self {
        Self {
            lexer: Lexer::new(text),
            finished: false,
            parsed: core::marker::PhantomData,
        }
    }
}

fn skip_to_intro<'a, T: Netdoc<'a>>(lexer: &mut Lexer<'a>) -> bool {
    let mut step = Skip::Next;
    // Bound: each pass consumes one item of the input, which is finite.
    while matches!(step, Skip::Next) {
        step = skip_step::<T>(lexer);
    }
    matches!(step, Skip::Found)
}

enum Skip {
    Next,
    Found,
    End,
}

fn at_intro<'a, T: Netdoc<'a>>(lexer: Lexer<'a>) -> Option<bool> {
    match lexer.peek_keyword() {
        Ok(Some(keyword)) => Some(T::is_intro(keyword)),
        Ok(None) | Err(_) => None,
    }
}

fn advance(lexer: &mut Lexer<'_>) -> bool {
    matches!(lexer.next_item(), Ok(Some(_)))
}

fn skip_step<'a, T: Netdoc<'a>>(lexer: &mut Lexer<'a>) -> Skip {
    match at_intro::<T>(*lexer) {
        Some(true) => Skip::Found,
        Some(false) => {
            if advance(lexer) {
                Skip::Next
            } else {
                Skip::End
            }
        }
        None => Skip::End,
    }
}

fn next_document<'a, T: Netdoc<'a>>(lexer: &mut Lexer<'a>) -> Option<Result<T, ParseError>> {
    match lexer.peek_keyword() {
        Ok(None) => None,
        Ok(Some(_)) => Some(T::parse_document(lexer)),
        Err(error) => Some(Err(error)),
    }
}

pub(crate) fn take_document<'a, T: Netdoc<'a>>(
    documents: &mut Documents<'a, T>,
) -> Option<Document<'a, T>> {
    if documents.finished {
        return None;
    }
    let text = documents.lexer.text;
    let start = documents.lexer.position();
    if text.len() > DOCUMENTS_LEN_MAX {
        documents.finished = true;
        return Some(Document {
            text,
            parsed: Err(ParseError::TooLarge),
        });
    }
    let mut lexer = documents.lexer;
    let parsed = next_document::<T>(&mut lexer)?;
    #[expect(
        clippy::redundant_pattern_matching,
        reason = "Aeneas takes a match, not Result::is_err"
    )]
    if let Err(_) = parsed {
        documents.finished = !skip_to_intro::<T>(&mut lexer);
    }
    documents.lexer = lexer;
    let end = if documents.finished {
        text.len()
    } else {
        lexer.position()
    };
    Some(Document {
        text: text.get(start..end).unwrap_or(""),
        parsed,
    })
}

impl<'a, T: Netdoc<'a>> Iterator for Documents<'a, T> {
    type Item = Document<'a, T>;

    fn next(&mut self) -> Option<Document<'a, T>> {
        take_document(self)
    }
}

pub(crate) fn parse_single<'a, T: Netdoc<'a>>(
    text: &'a str,
    len_max: usize,
) -> Result<T, ParseError> {
    if text.len() > len_max {
        return Err(ParseError::TooLarge);
    }
    let mut lexer = Lexer::new(text);
    let document = T::parse_document(&mut lexer)?;
    match lexer.peek_keyword()? {
        Some(_) => Err(ParseError::MultipleDocuments),
        None => Ok(document),
    }
}

pub(crate) trait Section<'a> {
    fn stops_at(&self, keyword: &str) -> bool;

    fn item(&mut self, item: Item<'a>) -> Result<(), ParseError>;
}

fn section_step<'a, S: Section<'a>>(
    lexer: &mut Lexer<'a>,
    section: &mut S,
) -> Result<bool, ParseError> {
    let Some(keyword) = lexer.peek_keyword()? else {
        return Ok(false);
    };
    if section.stops_at(keyword) {
        return Ok(false);
    }
    match lexer.next_item()? {
        Some(item) => {
            section.item(item)?;
            Ok(true)
        }
        None => Err(ParseError::Keyword),
    }
}

pub(crate) fn section<'a, S: Section<'a>>(
    lexer: &mut Lexer<'a>,
    section: &mut S,
) -> Result<(), ParseError> {
    let mut outcome = Ok(());
    let mut open = true;
    // Bound: each pass consumes one item of the input, which is finite.
    while open {
        match section_step(lexer, section) {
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

pub(crate) trait Repeated<'a> {
    fn entry(&mut self, lexer: Lexer<'a>) -> Result<Lexer<'a>, ParseError>;
}

fn repeated_step<'a, R: Repeated<'a>>(
    lexer: &mut Lexer<'a>,
    keyword: &str,
    entries: &mut R,
) -> Result<bool, ParseError> {
    match lexer.peek_keyword()? {
        Some(found) => {
            if found != keyword {
                return Ok(false);
            }
            *lexer = entries.entry(*lexer)?;
            Ok(true)
        }
        None => Ok(false),
    }
}

pub(crate) fn repeated<'a, R: Repeated<'a>>(
    lexer: &mut Lexer<'a>,
    keyword: &str,
    entries: &mut R,
) -> Result<(), ParseError> {
    let mut outcome = Ok(());
    let mut open = true;
    // Bound: each pass consumes at least one item of the input, which is finite.
    while open {
        match repeated_step(lexer, keyword, entries) {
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
