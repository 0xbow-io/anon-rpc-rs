use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Category {
    Io,
    Syntax,
    Data,
    Eof,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Syntax {
    EofWhileParsingList,
    EofWhileParsingObject,
    EofWhileParsingString,
    EofWhileParsingValue,
    ExpectedColon,
    ExpectedListCommaOrEnd,
    ExpectedObjectCommaOrEnd,
    ExpectedSomeIdent,
    ExpectedSomeValue,
    InvalidEscape,
    InvalidNumber,
    NumberOutOfRange,
    InvalidUnicodeCodePoint,
    ControlCharacterWhileParsingString,
    KeyMustBeAString,
    LoneLeadingSurrogateInHexEscape,
    TrailingComma,
    TrailingCharacters,
    UnexpectedEndOfHexEscape,
    RecursionLimitExceeded,
}

impl Syntax {
    const fn message(self) -> &'static str {
        match self {
            Self::EofWhileParsingList => "EOF while parsing a list",
            Self::EofWhileParsingObject => "EOF while parsing an object",
            Self::EofWhileParsingString => "EOF while parsing a string",
            Self::EofWhileParsingValue => "EOF while parsing a value",
            Self::ExpectedColon => "expected `:`",
            Self::ExpectedListCommaOrEnd => "expected `,` or `]`",
            Self::ExpectedObjectCommaOrEnd => "expected `,` or `}`",
            Self::ExpectedSomeIdent => "expected ident",
            Self::ExpectedSomeValue => "expected value",
            Self::InvalidEscape => "invalid escape",
            Self::InvalidNumber => "invalid number",
            Self::NumberOutOfRange => "number out of range",
            Self::InvalidUnicodeCodePoint => "invalid unicode code point",
            Self::ControlCharacterWhileParsingString => {
                "control character (\\u0000-\\u001F) found while parsing a string"
            }
            Self::KeyMustBeAString => "key must be a string",
            Self::LoneLeadingSurrogateInHexEscape => "lone leading surrogate in hex escape",
            Self::TrailingComma => "trailing comma",
            Self::TrailingCharacters => "trailing characters",
            Self::UnexpectedEndOfHexEscape => "unexpected end of hex escape",
            Self::RecursionLimitExceeded => "recursion limit exceeded",
        }
    }

    const fn category(self) -> Category {
        match self {
            Self::EofWhileParsingList
            | Self::EofWhileParsingObject
            | Self::EofWhileParsingString
            | Self::EofWhileParsingValue => Category::Eof,
            _ => Category::Syntax,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub enum Unexpected<'a> {
    Bool(bool),
    Unsigned(u64),
    Signed(i64),
    Float(f64),
    Str(&'a str),
    Null,
    Seq,
    Map,
    Other(&'a str),
}

impl fmt::Display for Unexpected<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Bool(value) => write!(formatter, "boolean `{value}`"),
            Self::Unsigned(value) => write!(formatter, "integer `{value}`"),
            Self::Signed(value) => write!(formatter, "integer `{value}`"),
            Self::Float(value) => {
                let mut text = String::new();
                if value.is_finite() {
                    crate::number::write_finite_f64(&mut text, value);
                } else {
                    text = value.to_string();
                }
                write!(formatter, "floating point `{text}`")
            }
            Self::Str(value) => write!(formatter, "string {value:?}"),
            Self::Null => formatter.write_str("null"),
            Self::Seq => formatter.write_str("sequence"),
            Self::Map => formatter.write_str("map"),
            Self::Other(other) => formatter.write_str(other),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Message {
    Static(&'static str),
    Owned(Box<str>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ErrorImpl {
    message: Message,
    category: Category,
    offset: Option<usize>,
    line: usize,
    column: usize,
    index: Option<usize>,
    repeated_key: Option<Box<str>>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Error {
    inner: Box<ErrorImpl>,
}

pub(crate) type Result<T, E = Error> = std::result::Result<T, E>;

impl Error {
    #[cold]
    fn new(message: Message, category: Category, offset: Option<usize>) -> Self {
        Self {
            inner: Box::new(ErrorImpl {
                message,
                category,
                offset,
                line: 0,
                column: 0,
                index: None,
                repeated_key: None,
            }),
        }
    }

    #[cold]
    pub(crate) fn syntax(code: Syntax, offset: usize) -> Self {
        Self::new(
            Message::Static(code.message()),
            code.category(),
            Some(offset),
        )
    }

    #[cold]
    pub fn custom(message: impl fmt::Display) -> Self {
        let mut message = message.to_string();
        let position = position_suffix(&message);
        if let Some((end, _, _)) = position {
            message.truncate(end);
        }
        let mut error = Self::new(
            Message::Owned(message.into_boxed_str()),
            Category::Data,
            None,
        );
        if let Some((_, line, column)) = position {
            error.inner.line = line;
            error.inner.column = column;
        }
        error
    }

    #[cold]
    pub fn io(message: impl fmt::Display) -> Self {
        Self::new(
            Message::Owned(message.to_string().into_boxed_str()),
            Category::Io,
            None,
        )
    }

    #[cold]
    #[must_use]
    pub fn missing_field(field: &str) -> Self {
        Self::custom(format_args!("missing field `{field}`"))
    }

    #[cold]
    #[must_use]
    pub fn duplicate_field(field: &str) -> Self {
        let mut error = Self::custom(format_args!("duplicate field `{field}`"));
        error.inner.repeated_key = Some(field.into());
        error
    }

    #[must_use]
    pub fn repeated_key(&self) -> Option<&str> {
        self.inner.repeated_key.as_deref()
    }

    #[must_use]
    pub fn byte_offset(&self) -> Option<usize> {
        self.inner.index
    }

    #[must_use]
    pub fn redacted_detail(&self) -> String {
        let (line, column) = (self.inner.line, self.inner.column);
        match (self.repeated_key(), self.byte_offset()) {
            (Some(key), Some(offset)) => {
                let plain = key.len() <= 64
                    && !key.is_empty()
                    && key
                        .bytes()
                        .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-'));
                let key = if plain {
                    format!(" `{key}`")
                } else {
                    String::new()
                };
                format!("(repeated key{key} at byte {offset}, line {line} column {column})")
            }
            _ => format!("({:?} at line {line} column {column})", self.classify()),
        }
    }

    #[cold]
    #[must_use]
    pub fn unknown_field(field: &str, expected: &[&str]) -> Self {
        Self::unknown_name("field", field, expected)
    }

    #[cold]
    #[must_use]
    pub fn unknown_variant(variant: &str, expected: &[&str]) -> Self {
        Self::unknown_name("variant", variant, expected)
    }

    #[cold]
    fn unknown_name(what: &str, name: &str, expected: &[&str]) -> Self {
        let tail = if expected.is_empty() {
            "`, there are no "
        } else {
            "`, expected "
        };
        let plural = if expected.is_empty() { "s" } else { "" };
        let listed = if expected.is_empty() {
            what.len() + 1
        } else {
            OneOf(expected).len()
        };
        let mut text = String::with_capacity(
            "unknown ".len() + what.len() + " `".len() + name.len() + tail.len() + listed,
        );
        for piece in ["unknown ", what, " `", name, tail] {
            text.push_str(piece);
        }
        if expected.is_empty() {
            text.push_str(what);
            text.push_str(plural);
        } else {
            OneOf(expected).push_to(&mut text);
        }
        Self::new(Message::Owned(text.into_boxed_str()), Category::Data, None)
    }

    #[cold]
    #[must_use]
    pub fn invalid_type(unexpected: Unexpected<'_>, expected: &str) -> Self {
        Self::custom(format_args!(
            "invalid type: {unexpected}, expected {expected}"
        ))
    }

    #[cold]
    #[must_use]
    pub fn invalid_value(unexpected: Unexpected<'_>, expected: &str) -> Self {
        Self::custom(format_args!(
            "invalid value: {unexpected}, expected {expected}"
        ))
    }

    #[cold]
    #[must_use]
    pub fn invalid_length(length: usize, expected: &str) -> Self {
        Self::custom(format_args!("invalid length {length}, expected {expected}"))
    }

    #[must_use]
    pub fn message(&self) -> &str {
        match &self.inner.message {
            Message::Static(text) => text,
            Message::Owned(text) => text,
        }
    }

    #[must_use]
    pub fn classify(&self) -> Category {
        self.inner.category
    }

    #[must_use]
    pub fn category(&self) -> Category {
        self.inner.category
    }

    #[must_use]
    pub fn is_syntax(&self) -> bool {
        self.inner.category == Category::Syntax
    }

    #[must_use]
    pub fn is_data(&self) -> bool {
        self.inner.category == Category::Data
    }

    #[must_use]
    pub fn is_eof(&self) -> bool {
        self.inner.category == Category::Eof
    }

    #[must_use]
    pub fn is_io(&self) -> bool {
        self.inner.category == Category::Io
    }

    #[must_use]
    pub fn line(&self) -> usize {
        self.inner.line
    }

    #[must_use]
    pub fn column(&self) -> usize {
        self.inner.column
    }

    #[must_use]
    pub fn offset(&self) -> Option<usize> {
        self.inner.offset
    }

    #[must_use]
    pub fn at(mut self, offset: usize) -> Self {
        if self.inner.offset.is_none() && self.inner.line == 0 {
            self.inner.offset = Some(offset);
        }
        self
    }

    #[cold]
    #[must_use]
    pub(crate) fn locate(mut self, input: &[u8]) -> Self {
        if let Some(offset) = self.inner.offset.take() {
            let index = offset.min(input.len());
            self.inner.index = Some(index);
            let before = input.get(..index).unwrap_or_default();
            let line_start = before
                .iter()
                .rposition(|byte| *byte == b'\n')
                .map_or(0, |newline| newline + 1);
            let lines = before.get(..line_start).unwrap_or_default();
            self.inner.line = lines.split(|byte| *byte == b'\n').count();
            self.inner.column = index - line_start;
        }
        self
    }

    #[must_use]
    pub(crate) fn without_offset(mut self) -> Self {
        self.inner.offset = None;
        self
    }
}

impl fmt::Display for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.inner.line == 0 {
            formatter.write_str(self.message())
        } else {
            write!(
                formatter,
                "{} at line {} column {}",
                self.message(),
                self.inner.line,
                self.inner.column
            )
        }
    }
}

impl fmt::Debug for Error {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "Error({:?}, line: {}, column: {})",
            self.message(),
            self.inner.line,
            self.inner.column
        )
    }
}

impl std::error::Error for Error {}

fn position_suffix(message: &str) -> Option<(usize, usize, usize)> {
    let start = message.rfind(" at line ")?;
    let rest = message.get(start + " at line ".len()..)?;
    let (line, column) = rest.split_once(" column ")?;
    let digits = |text: &str| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit());
    if !(digits(line) && digits(column)) {
        return None;
    }
    Some((start, line.parse().ok()?, column.parse().ok()?))
}

pub(crate) struct OneOf<'a>(pub(crate) &'a [&'a str]);

impl OneOf<'_> {
    fn len(&self) -> usize {
        match self.0 {
            [] => 0,
            [only] => only.len() + 2,
            [first, second] => first.len() + second.len() + "`` or ``".len(),
            names => {
                let quoted: usize = names.iter().map(|name| name.len() + 2).sum();
                "one of ".len() + quoted + ", ".len() * (names.len() - 1)
            }
        }
    }

    fn push_to(&self, text: &mut String) {
        match self.0 {
            [] => {}
            [only] => {
                for piece in ["`", only, "`"] {
                    text.push_str(piece);
                }
            }
            [first, second] => {
                for piece in ["`", first, "` or `", second, "`"] {
                    text.push_str(piece);
                }
            }
            names => {
                text.push_str("one of ");
                for (index, name) in names.iter().enumerate() {
                    if index > 0 {
                        text.push_str(", ");
                    }
                    for piece in ["`", name, "`"] {
                        text.push_str(piece);
                    }
                }
            }
        }
    }
}
