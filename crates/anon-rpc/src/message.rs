use std::fmt;

use crate::{Body, Error, ErrorCode, Value};

pub const HEADERS_MAX: u32 = 100;
pub const HEADER_BYTES_MAX: u32 = 64 * 1024;
pub const METHOD_BYTES_MAX: u32 = 64;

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

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Headers {
    fields: Vec<(String, Vec<u8>)>,
    total_bytes: u32,
}

impl Headers {
    pub fn new() -> Headers {
        Headers::default()
    }

    pub fn append(&mut self, name: &str, value: impl Into<Vec<u8>>) -> Result<(), Error> {
        let value = value.into();
        if name.is_empty() || !name.bytes().all(is_token_byte) {
            return Err(unsupported("invalid header name"));
        }
        if !value.iter().copied().all(is_value_byte) {
            return Err(unsupported("invalid header value"));
        }
        if self.fields.len() >= HEADERS_MAX as usize {
            return Err(Error::new(ErrorCode::TooLarge, "too many headers"));
        }
        let field_bytes = u32::try_from(name.len() + value.len()).unwrap_or(u32::MAX);
        let total_bytes = self.total_bytes.saturating_add(field_bytes);
        if total_bytes > HEADER_BYTES_MAX {
            return Err(Error::new(ErrorCode::TooLarge, "the headers are too large"));
        }
        self.total_bytes = total_bytes;
        self.fields.push((name.to_ascii_lowercase(), value));
        Ok(())
    }

    pub fn insert(&mut self, name: &str, value: impl Into<Vec<u8>>) -> Result<(), Error> {
        self.remove(name);
        self.append(name, value)
    }

    pub fn remove(&mut self, name: &str) {
        let mut removed_bytes: u32 = 0;
        self.fields.retain(|(field, value)| {
            let keep = !field.eq_ignore_ascii_case(name);
            if !keep {
                let bytes = u32::try_from(field.len() + value.len()).unwrap_or(u32::MAX);
                removed_bytes = removed_bytes.saturating_add(bytes);
            }
            keep
        });
        assert!(removed_bytes <= self.total_bytes);
        self.total_bytes -= removed_bytes;
    }

    pub fn get(&self, name: &str) -> Option<&[u8]> {
        self.fields
            .iter()
            .find(|(field, _)| field.eq_ignore_ascii_case(name))
            .map(|(_, value)| value.as_slice())
    }

    pub fn get_all<'h>(&'h self, name: &'h str) -> impl Iterator<Item = &'h [u8]> + 'h {
        self.fields
            .iter()
            .filter(move |(field, _)| field.eq_ignore_ascii_case(name))
            .map(|(_, value)| value.as_slice())
    }

    pub fn contains(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&str, &[u8])> {
        self.fields
            .iter()
            .map(|(name, value)| (name.as_str(), value.as_slice()))
    }

    pub fn len(&self) -> usize {
        self.fields.len()
    }

    pub fn is_empty(&self) -> bool {
        self.fields.is_empty()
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
