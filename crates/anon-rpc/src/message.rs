use std::fmt;

use crate::{Body, Error, ErrorCode, Value};

pub const HEADERS_MAX: u32 = 100;
pub const HEADER_BYTES_MAX: u32 = 64 * 1024;
pub const METHOD_BYTES_MAX: u32 = 64;
const HEADER_BYTES_FIRST: usize = 128;

const _: () = assert!(HEADERS_MAX as usize <= http1::REQUEST_HEADERS_MAX);
const _: () = assert!(HEADER_BYTES_MAX as usize <= http1::HEAD_BYTES_MAX);

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Method(MethodName);

#[derive(Clone, PartialEq, Eq, Hash)]
enum MethodName {
    Standard(&'static str),
    Extension(Box<str>),
}

impl Method {
    pub const GET: Method = Method(MethodName::Standard("GET"));
    pub const HEAD: Method = Method(MethodName::Standard("HEAD"));
    pub const POST: Method = Method(MethodName::Standard("POST"));
    pub const PUT: Method = Method(MethodName::Standard("PUT"));
    pub const DELETE: Method = Method(MethodName::Standard("DELETE"));
    pub const OPTIONS: Method = Method(MethodName::Standard("OPTIONS"));
    pub const PATCH: Method = Method(MethodName::Standard("PATCH"));
    pub const CONNECT: Method = Method(MethodName::Standard("CONNECT"));
    pub const TRACE: Method = Method(MethodName::Standard("TRACE"));

    const STANDARD: [Method; 9] = [
        Self::GET,
        Self::HEAD,
        Self::POST,
        Self::PUT,
        Self::DELETE,
        Self::OPTIONS,
        Self::PATCH,
        Self::CONNECT,
        Self::TRACE,
    ];

    pub fn new(name: &str) -> Result<Method, Error> {
        if name.is_empty() || name.len() > METHOD_BYTES_MAX as usize {
            return Err(unsupported("invalid request method"));
        }
        if !name.bytes().all(is_token_byte) {
            return Err(unsupported("invalid request method"));
        }
        let standard = Self::STANDARD
            .into_iter()
            .find(|method| method.as_str() == name);
        Ok(standard.unwrap_or_else(|| Method(MethodName::Extension(name.into()))))
    }

    pub fn as_str(&self) -> &str {
        match &self.0 {
            MethodName::Standard(name) => name,
            MethodName::Extension(name) => name,
        }
    }
}

impl fmt::Debug for Method {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl fmt::Display for Method {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Clone, Default)]
pub struct Headers {
    storage: Storage,
}

#[derive(Clone)]
enum Storage {
    Own(Own),
    Head(http1::ResponseHead),
    Fields(http2::Fields),
}

impl Default for Storage {
    fn default() -> Storage {
        Storage::Own(Own::default())
    }
}

#[derive(Clone, Default)]
struct Own {
    bytes: Vec<u8>,
    fields: Vec<Field>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Field {
    start: u32,
    name_end: u32,
    value_end: u32,
}

fn fingerprint(name: &str) -> u32 {
    let lower = |byte: Option<&u8>| u32::from(byte.copied().unwrap_or(0).to_ascii_lowercase());
    let bytes = name.as_bytes();
    let length = u32::try_from(bytes.len()).unwrap_or(u32::MAX);
    (length.wrapping_mul(31) ^ lower(bytes.first()).wrapping_mul(7) ^ lower(bytes.last())) % 64
}

fn field_name(fields: &http2::Fields, at: usize) -> &str {
    fields
        .get(at)
        .and_then(|(name, _)| std::str::from_utf8(name).ok())
        .unwrap_or_default()
}

fn at(offset: u32) -> usize {
    usize::try_from(offset).unwrap_or(usize::MAX)
}

impl Own {
    fn offset(&self) -> u32 {
        let offset = u32::try_from(self.bytes.len());
        assert!(offset.is_ok(), "the headers stay within HEADER_BYTES_MAX");
        offset.unwrap_or(u32::MAX)
    }

    fn push(&mut self, name: &str, value: &[u8]) {
        if self.bytes.capacity() == 0 {
            self.bytes
                .reserve(HEADER_BYTES_FIRST.max(name.len() + value.len()));
        }
        let index = self
            .fields
            .iter()
            .rposition(|field| self.name_of(field).eq_ignore_ascii_case(name.as_bytes()))
            .map_or(self.fields.len(), |last| last + 1);
        if index == self.fields.len() {
            return self.push_last(name, value);
        }
        let start = self
            .fields
            .get(index)
            .map_or(self.offset(), |field| field.start);
        let entry = name
            .bytes()
            .map(|byte| byte.to_ascii_lowercase())
            .chain(value.iter().copied());
        self.bytes.splice(at(start)..at(start), entry);
        let length = u32::try_from(name.len() + value.len()).unwrap_or(u32::MAX);
        for field in self.fields.get_mut(index..).unwrap_or_default() {
            field.start += length;
            field.name_end += length;
            field.value_end += length;
        }
        let name_end = start + u32::try_from(name.len()).unwrap_or(u32::MAX);
        self.fields.insert(
            index,
            Field {
                start,
                name_end,
                value_end: start + length,
            },
        );
        assert!(self.bytes.len() <= HEADER_BYTES_MAX as usize);
        #[cfg(feature = "sim")]
        {
            let mut pairs = self.fields.iter().zip(self.fields.iter().skip(1));
            assert!(pairs.all(|(first, next)| first.value_end == next.start));
        }
    }

    fn push_last(&mut self, name: &str, value: &[u8]) {
        let start = self.offset();
        self.bytes
            .extend(name.bytes().map(|byte| byte.to_ascii_lowercase()));
        let name_end = self.offset();
        self.bytes.extend_from_slice(value);
        let value_end = self.offset();
        self.fields.push(Field {
            start,
            name_end,
            value_end,
        });
        assert!(self.bytes.len() <= HEADER_BYTES_MAX as usize);
    }

    fn name_of(&self, field: &Field) -> &[u8] {
        self.bytes
            .get(at(field.start)..at(field.name_end))
            .unwrap_or_default()
    }

    fn grouped(head: &http1::ResponseHead) -> bool {
        Own::grouped_by(head.header_count(), |at| {
            head.header(at).map_or("", |(name, _)| name)
        })
    }

    fn grouped_by<'n>(count: usize, name: impl Fn(usize) -> &'n str) -> bool {
        let mut seen = 0u64;
        (0..count).all(|later| {
            let current = name(later);
            let bit = 1u64 << fingerprint(current);
            let maybe_seen = seen & bit != 0;
            seen |= bit;
            if !maybe_seen || name(later.saturating_sub(1)).eq_ignore_ascii_case(current) {
                return true;
            }
            !(0..later).any(|at| name(at).eq_ignore_ascii_case(current))
        })
    }

    fn copied(head: &http1::ResponseHead) -> Own {
        let mut own = Own {
            bytes: Vec::new(),
            fields: Vec::new(),
        };
        for (name, value) in (0..head.header_count()).filter_map(|at| head.header(at)) {
            own.push(name, value);
        }
        own
    }

    fn copied_fields(fields: &http2::Fields) -> Own {
        let mut own = Own {
            bytes: Vec::new(),
            fields: Vec::new(),
        };
        for (name, value) in fields.iter() {
            own.push(std::str::from_utf8(name).unwrap_or_default(), value);
        }
        own
    }

    fn remove(&mut self, name: &str) {
        let mut written: u32 = 0;
        let mut kept = 0;
        for index in 0..self.fields.len() {
            let Some(field) = self.fields.get(index).copied() else {
                break;
            };
            let field_name = self
                .bytes
                .get(at(field.start)..at(field.name_end))
                .unwrap_or_default();
            if field_name.eq_ignore_ascii_case(name.as_bytes()) {
                continue;
            }
            self.bytes
                .copy_within(at(field.start)..at(field.value_end), at(written));
            let shift = field.start - written;
            written += field.value_end - field.start;
            if let Some(slot) = self.fields.get_mut(kept) {
                *slot = Field {
                    start: field.start - shift,
                    name_end: field.name_end - shift,
                    value_end: field.value_end - shift,
                };
            }
            kept += 1;
        }
        self.fields.truncate(kept);
        self.bytes.truncate(at(written));
    }

    fn field(&self, index: usize) -> (&str, &[u8]) {
        let Some(field) = self.fields.get(index) else {
            return ("", &[]);
        };
        let name = self
            .bytes
            .get(at(field.start)..at(field.name_end))
            .unwrap_or_default();
        let value = self
            .bytes
            .get(at(field.name_end)..at(field.value_end))
            .unwrap_or_default();
        (std::str::from_utf8(name).unwrap_or_default(), value)
    }
}

impl Headers {
    pub fn new() -> Headers {
        Headers::default()
    }

    pub(crate) fn from_head(head: http1::ResponseHead) -> Result<Headers, Error> {
        let storage = if Own::grouped(&head) {
            Storage::Head(head)
        } else {
            Storage::Own(Own::copied(&head))
        };
        Headers::checked(Headers { storage })
    }

    pub(crate) fn from_fields(fields: http2::Fields) -> Result<Headers, Error> {
        let grouped = Own::grouped_by(fields.len(), |at| field_name(&fields, at));
        let storage = if grouped {
            Storage::Fields(fields)
        } else {
            Storage::Own(Own::copied_fields(&fields))
        };
        Headers::checked(Headers { storage })
    }

    fn checked(headers: Headers) -> Result<Headers, Error> {
        let fields_valid = headers.len() <= HEADERS_MAX as usize
            && headers.iter().all(|(name, value)| is_field(name, value));
        if !fields_valid || headers.byte_count() > HEADER_BYTES_MAX as usize {
            return Err(Error::new(
                ErrorCode::ProtocolError,
                "HTTP: invalid response header",
            ));
        }
        Ok(headers)
    }

    fn byte_count(&self) -> usize {
        match &self.storage {
            Storage::Own(own) => own.bytes.len(),
            Storage::Fields(fields) => fields.byte_count(),
            Storage::Head(_) => self
                .iter()
                .map(|(name, value)| name.len() + value.len())
                .sum(),
        }
    }

    fn own(&mut self) -> Own {
        match std::mem::take(&mut self.storage) {
            Storage::Own(own) => own,
            Storage::Head(head) => Own::copied(&head),
            Storage::Fields(fields) => Own::copied_fields(&fields),
        }
    }

    pub fn append(&mut self, name: &str, value: impl Into<Vec<u8>>) -> Result<(), Error> {
        self.append_bytes(name, &value.into())
    }

    pub(crate) fn append_bytes(&mut self, name: &str, value: &[u8]) -> Result<(), Error> {
        if name.is_empty() || !name.bytes().all(is_token_byte) {
            return Err(unsupported("invalid header name"));
        }
        if !value.iter().copied().all(is_value_byte) {
            return Err(unsupported("invalid header value"));
        }
        if self.len() >= HEADERS_MAX as usize {
            return Err(Error::new(ErrorCode::TooLarge, "too many headers"));
        }
        if self.byte_count() + name.len() + value.len() > HEADER_BYTES_MAX as usize {
            return Err(Error::new(ErrorCode::TooLarge, "the headers are too large"));
        }
        let mut own = self.own();
        own.push(name, value);
        self.storage = Storage::Own(own);
        Ok(())
    }

    pub fn insert(&mut self, name: &str, value: impl Into<Vec<u8>>) -> Result<(), Error> {
        self.remove(name);
        self.append(name, value)
    }

    pub fn remove(&mut self, name: &str) {
        if !self.contains(name) {
            return;
        }
        let mut own = self.own();
        own.remove(name);
        self.storage = Storage::Own(own);
    }

    fn field(&self, index: usize) -> (&str, &[u8]) {
        match &self.storage {
            Storage::Own(own) => own.field(index),
            Storage::Head(head) => head.header(index).unwrap_or(("", &[])),
            Storage::Fields(fields) => fields.get(index).map_or(("", &[]), |(name, value)| {
                (std::str::from_utf8(name).unwrap_or_default(), value)
            }),
        }
    }

    pub fn get(&self, name: &str) -> Option<&[u8]> {
        self.iter()
            .find(|(field, _)| field.eq_ignore_ascii_case(name))
            .map(|(_, value)| value)
    }

    pub fn get_all<'h>(&'h self, name: &'h str) -> impl Iterator<Item = &'h [u8]> + 'h {
        self.iter()
            .filter(move |(field, _)| field.eq_ignore_ascii_case(name))
            .map(|(_, value)| value)
    }

    pub fn contains(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&str, &[u8])> {
        (0..self.len()).map(|index| self.field(index))
    }

    pub fn len(&self) -> usize {
        match &self.storage {
            Storage::Own(own) => own.fields.len(),
            Storage::Head(head) => head.header_count(),
            Storage::Fields(fields) => fields.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl PartialEq for Headers {
    fn eq(&self, other: &Headers) -> bool {
        self.iter().eq(other.iter())
    }
}

impl Eq for Headers {}

fn is_field(name: &str, value: &[u8]) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|byte| is_token_byte(byte) && !byte.is_ascii_uppercase())
        && value.iter().copied().all(is_value_byte)
}

impl fmt::Debug for Headers {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Redirect {
    #[default]
    Follow,
    Manual,
    Error,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct RequestFields(pub Vec<(String, Value)>);

const MODELED_INIT_KEYS: &[&str] = &["method", "headers", "body", "redirect", "signal"];

impl RequestFields {
    pub(crate) fn delivered(&self) -> Result<Vec<(String, Value)>, Error> {
        let mut entries: Vec<(String, Value)> = Vec::new();
        for (name, value) in &self.0 {
            if MODELED_INIT_KEYS.contains(&name.as_str()) {
                return Err(unsupported(&format!(
                    "{name} is a request member, not a forwarded entry"
                )));
            }
            match entries.iter_mut().find(|(seen, _)| seen == name) {
                Some((_, slot)) => slot.clone_from(value),
                None => entries.push((name.clone(), value.clone())),
            }
        }
        Ok(entries)
    }
}

#[derive(Debug)]
pub struct Request {
    pub method: Method,
    pub url: String,
    pub headers: Headers,
    pub body: Body,
    pub redirect: Redirect,
    pub fields: Option<RequestFields>,
}

impl Request {
    pub fn new(method: Method, url: impl Into<String>) -> Request {
        Request {
            method,
            url: url.into(),
            headers: Headers::new(),
            body: Body::empty(),
            redirect: Redirect::Follow,
            fields: None,
        }
    }

    pub fn get(url: impl Into<String>) -> Request {
        Request::new(Method::GET, url)
    }

    pub fn post(url: impl Into<String>) -> Request {
        Request::new(Method::POST, url)
    }

    pub fn header(mut self, name: &str, value: impl Into<Vec<u8>>) -> Result<Request, Error> {
        self.headers.append(name, value)?;
        Ok(self)
    }

    #[must_use]
    pub fn with_body(mut self, body: impl Into<Body>) -> Request {
        self.body = body.into();
        self
    }

    #[must_use]
    pub fn with_redirect(mut self, redirect: Redirect) -> Request {
        self.redirect = redirect;
        self
    }

    #[must_use]
    pub fn with_fields(mut self, fields: RequestFields) -> Request {
        self.fields = Some(fields);
        self
    }

    pub fn check_url(&self) -> Result<(), Error> {
        crate::fetch::request_url(&self.url).map(drop)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parts {
    pub status: u16,
    pub headers: Headers,
    pub url: String,
}

#[derive(Debug)]
pub struct Response {
    parts: Parts,
    body: Body,
}

impl Response {
    pub fn from_parts(parts: Parts, body: Body) -> Response {
        Response { parts, body }
    }

    pub fn status(&self) -> u16 {
        self.parts.status
    }

    pub fn headers(&self) -> &Headers {
        &self.parts.headers
    }

    pub fn url(&self) -> &str {
        &self.parts.url
    }

    pub fn parts(&self) -> &Parts {
        &self.parts
    }

    pub fn body_mut(&mut self) -> &mut Body {
        &mut self.body
    }

    pub fn into_body(self) -> Body {
        self.body
    }

    pub fn into_parts(self) -> (Parts, Body) {
        (self.parts, self.body)
    }

    #[must_use]
    pub(crate) fn map_body(self, map: impl FnOnce(Body) -> Body) -> Response {
        Response {
            parts: self.parts,
            body: map(self.body),
        }
    }
}

pub(crate) fn is_token_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&byte)
}

fn is_value_byte(byte: u8) -> bool {
    byte == b'\t' || (byte >= 0x20 && byte != 0x7f)
}

fn unsupported(message: &str) -> Error {
    Error::new(ErrorCode::Unsupported, message)
}
