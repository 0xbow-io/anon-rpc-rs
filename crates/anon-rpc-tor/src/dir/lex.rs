use core::cell::Cell;

use super::{DOCUMENTS_LEN_MAX, ParseError};

pub(crate) const WS: [char; 2] = [' ', '\t'];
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
    pub fn keyword(&self) -> &'a str {
        self.keyword
    }

    pub fn has_object(&self) -> bool {
        self.object.is_some()
    }

    pub(crate) fn args(&self) -> Args<'a> {
        Args { rest: self.args }
    }

    pub(crate) fn keyword_and_separator(&self) -> &'a str {
        self.line
            .get(..self.line.len() - self.args.len())
            .unwrap_or(self.line)
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Args<'a> {
    rest: &'a str,
}

impl<'a> Args<'a> {
    fn trim(&mut self) {
        self.rest = self.rest.trim_start_matches(WS);
    }

    pub(crate) fn next_arg(&mut self) -> Option<&'a str> {
        self.trim();
        if self.rest.is_empty() {
            return None;
        }
        let (arg, rest) = self.rest.split_once(WS).unwrap_or((self.rest, ""));
        self.rest = rest;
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
        let end = self
            .rest
            .match_indices(WS)
            .nth(1)
            .map_or(self.rest.len(), |(index, _)| index);
        let (taken, rest) = self.rest.split_at_checked(end).unwrap_or((self.rest, ""));
        self.rest = rest;
        taken
    }
}

#[derive(Clone)]
pub struct Lexer<'a> {
    text: &'a str,
    position: usize,
    peeked: Cell<Option<Peeked>>,
}

impl core::fmt::Debug for Lexer<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Lexer")
            .field("text", &self.text)
            .field("position", &self.position)
            .finish()
    }
}

#[derive(Clone, Copy)]
struct Peeked {
    position: usize,
    line_len: usize,
    consumed: usize,
}

impl<'a> Lexer<'a> {
    pub fn new(text: &'a str) -> Self {
        Self {
            text,
            position: 0,
            peeked: Cell::new(None),
        }
    }

    pub(crate) fn position(&self) -> usize {
        self.position
    }

    pub(crate) fn rest(&self) -> &'a str {
        self.text.get(self.position..).unwrap_or("")
    }

    fn peek_line(&self) -> Option<(&'a str, usize)> {
        let rest = self.rest();
        if rest.is_empty() {
            return None;
        }
        if let Some(peeked) = self.peeked.get()
            && peeked.position == self.position
        {
            return Some((rest.get(..peeked.line_len).unwrap_or(rest), peeked.consumed));
        }
        let (line_len, consumed) = match rest.find('\n') {
            Some(end) => (end, end + 1),
            None => (rest.len(), rest.len()),
        };
        self.peeked.set(Some(Peeked {
            position: self.position,
            line_len,
            consumed,
        }));
        Some((rest.get(..line_len).unwrap_or(rest), consumed))
    }

    pub(crate) fn take_line(&mut self) -> Option<&'a str> {
        let (line, consumed) = self.peek_line()?;
        self.position += consumed;
        Some(line)
    }

    pub(crate) fn peek_line_text(&self) -> Option<&'a str> {
        self.peek_line().map(|(line, _)| line)
    }

    pub(crate) fn text_since(&self, start: usize) -> &'a str {
        self.text.get(start..self.position).unwrap_or("")
    }

    pub(crate) fn peek_keyword(&self) -> Result<Option<&'a str>, ParseError> {
        self.peek_line().map(|(line, _)| keyword(line)).transpose()
    }

    pub fn next_item(&mut self) -> Result<Option<Item<'a>>, ParseError> {
        let Some((line, consumed)) = self.peek_line() else {
            return Ok(None);
        };
        let keyword = keyword(line)?;
        self.position += consumed;
        let args = line.get(keyword.len() + 1..).unwrap_or("");
        let object = if self.rest().starts_with('-') {
            match self.object() {
                Ok(object) => Some(object),
                Err(error) => {
                    self.position = self.text.len();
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
        // Bound: each pass consumes one line of the input, which is finite.
        while !self.rest().starts_with('-') {
            let end = self
                .rest()
                .find('\n')
                .ok_or(ParseError::ObjectMissingFooter)?;
            self.position += end + 1;
        }
        let data = self.text.get(data_start..self.position).unwrap_or("");
        let end = self.take_line().ok_or(ParseError::ObjectMissingFooter)?;
        if delimiter(end, END)? != label {
            return Err(ParseError::ObjectLabels);
        }
        Ok(Object { label, data })
    }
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

fn delimiter<'a>(line: &'a str, start: &str) -> Result<&'a str, ParseError> {
    line.strip_prefix(start)
        .and_then(|rest| rest.strip_suffix(TAG_END))
        .ok_or(ParseError::ObjectDelimiters)
}

#[derive(Clone, Debug)]
pub struct Document<'a, T> {
    pub text: &'a str,
    pub parsed: Result<T, ParseError>,
}

pub(crate) type ParseOne<'a, T> = fn(&mut Lexer<'a>) -> Result<T, ParseError>;

#[derive(Clone, Debug)]
pub struct Documents<'a, T> {
    lexer: Lexer<'a>,
    intro: &'static str,
    parse: ParseOne<'a, T>,
    finished: bool,
}

impl<'a, T> Documents<'a, T> {
    pub(crate) fn new(text: &'a str, intro: &'static str, parse: ParseOne<'a, T>) -> Self {
        Self {
            lexer: Lexer::new(text),
            intro,
            parse,
            finished: false,
        }
    }

    fn skip_to_intro(&mut self) -> bool {
        // Bound: each pass consumes one item of the input, which is finite.
        loop {
            match self.lexer.peek_keyword() {
                Ok(Some(keyword)) if keyword == self.intro => return true,
                Ok(Some(_)) => {
                    if !matches!(self.lexer.next_item(), Ok(Some(_))) {
                        return false;
                    }
                }
                Ok(None) | Err(_) => return false,
            }
        }
    }
}

impl<'a, T> Iterator for Documents<'a, T> {
    type Item = Document<'a, T>;

    fn next(&mut self) -> Option<Document<'a, T>> {
        if self.finished {
            return None;
        }
        let text = self.lexer.text;
        let start = self.lexer.position();
        if text.len() > DOCUMENTS_LEN_MAX {
            self.finished = true;
            return Some(Document {
                text,
                parsed: Err(ParseError::TooLarge),
            });
        }
        let parsed = match self.lexer.peek_keyword() {
            Ok(None) => return None,
            Ok(Some(_)) => (self.parse)(&mut self.lexer),
            Err(error) => Err(error),
        };
        if parsed.is_err() && !self.skip_to_intro() {
            self.finished = true;
        }
        let end = if self.finished {
            text.len()
        } else {
            self.lexer.position()
        };
        Some(Document {
            text: text.get(start..end).unwrap_or(""),
            parsed,
        })
    }
}

pub(crate) fn parse_single<'a, T>(
    text: &'a str,
    len_max: usize,
    parse: ParseOne<'a, T>,
) -> Result<T, ParseError> {
    if text.len() > len_max {
        return Err(ParseError::TooLarge);
    }
    let mut lexer = Lexer::new(text);
    let document = parse(&mut lexer)?;
    match lexer.peek_keyword()? {
        Some(_) => Err(ParseError::MultipleDocuments),
        None => Ok(document),
    }
}
