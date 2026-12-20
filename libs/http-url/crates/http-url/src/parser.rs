use alloc::borrow::Cow;
use alloc::string::String;
use core::num::NonZeroU32;

use crate::encode::{EncodeSet, push_encoded};
use crate::path::{is_slash, pop_last_segment, push_path};
use crate::{
    HTTP_PORT, HTTPS_PORT, HostKind, MAX_GROWTH_BYTES, MAX_INPUT_BYTES, MAX_SERIALIZATION_BYTES,
    ParseError, Url, host, index, offset,
};

const MAX_PORT: u32 = 65_535;
const PORT_DIGITS: usize = 5;

enum Scheme {
    Http,
    Https,
    Other,
}

struct Draft {
    serialization: String,
    https: bool,
    host_start: usize,
    host_end: usize,
    host: HostKind,
    port: Option<u16>,
    path_start: usize,
    query_start: Option<usize>,
}

fn nonzero_offset(position: usize) -> Option<NonZeroU32> {
    let position = NonZeroU32::new(offset(position));
    assert!(position.is_some());
    position
}

impl Draft {
    fn from_base(base: &Url, end: usize, extra: usize) -> Self {
        let mut serialization = String::with_capacity(end + extra);
        serialization.push_str(base.serialization.get(..end).unwrap_or_default());
        Self {
            serialization,
            https: base.https,
            host_start: index(base.host_start),
            host_end: index(base.host_end),
            host: base.host,
            port: base.port,
            path_start: index(base.path_start),
            query_start: None,
        }
    }

    fn finish(mut self, rest: &str) -> Url {
        let mut fragment = rest.strip_prefix('#');
        if let Some(query_and_fragment) = rest.strip_prefix('?') {
            let hash = query_and_fragment.bytes().position(|byte| byte == b'#');
            let (query, after) = match hash {
                Some(hash) => {
                    let (query, after) = split_at(query_and_fragment, hash);
                    (query, after.get(1..))
                }
                None => (query_and_fragment, None),
            };
            self.query_start = Some(self.serialization.len());
            self.serialization.push('?');
            push_encoded(&mut self.serialization, query, EncodeSet::SpecialQuery);
            fragment = after;
        }
        let fragment_start = fragment.map(|fragment| {
            let start = self.serialization.len();
            self.serialization.push('#');
            push_encoded(&mut self.serialization, fragment, EncodeSet::Fragment);
            start
        });
        let url = Url {
            host_start: offset(self.host_start),
            host_end: offset(self.host_end),
            path_start: offset(self.path_start),
            query_start: self.query_start.and_then(nonzero_offset),
            fragment_start: fragment_start.and_then(nonzero_offset),
            serialization: self.serialization,
            port: self.port,
            https: self.https,
            host: self.host,
        };
        url.assert_invariants();
        url
    }

    fn finish_path(mut self, input: &str) -> Url {
        let end = input
            .bytes()
            .position(|byte| byte == b'?' || byte == b'#')
            .unwrap_or(input.len());
        let (path, rest) = split_at(input, end);
        push_path(&mut self.serialization, self.path_start, path);
        self.finish(rest)
    }
}

fn split_at(text: &str, index: usize) -> (&str, &str) {
    let split = text.split_at_checked(index);
    assert!(split.is_some());
    split.unwrap_or((text, ""))
}

fn leading_slashes(input: &str) -> usize {
    input.bytes().take_while(|&byte| is_slash(byte)).count()
}

fn clean(input: &str) -> Cow<'_, str> {
    let bytes = input.as_bytes();
    let start = bytes
        .iter()
        .position(|&byte| byte > b' ')
        .unwrap_or(bytes.len());
    let end = bytes
        .iter()
        .rposition(|&byte| byte > b' ')
        .map_or(start, |last| last + 1);
    let trimmed = input.get(start..end).unwrap_or_default();
    let tab_or_newline = trimmed.bytes().fold(false, |found, byte| {
        found | matches!(byte, b'\t' | b'\n' | b'\r')
    });
    if tab_or_newline {
        let kept = trimmed
            .chars()
            .filter(|&c| !matches!(c, '\t' | '\n' | '\r'));
        Cow::Owned(kept.collect())
    } else {
        Cow::Borrowed(trimmed)
    }
}

pub(crate) fn parse(input: &str, base: Option<&Url>) -> Result<Url, ParseError> {
    if input.len() > MAX_INPUT_BYTES {
        return Err(ParseError::TooLong);
    }
    if base
        .is_some_and(|base| base.serialization.len() > MAX_SERIALIZATION_BYTES - MAX_GROWTH_BYTES)
    {
        return Err(ParseError::TooLong);
    }
    let clean = clean(input);
    match (split_scheme(&clean), base) {
        (Some((Scheme::Other, _)), _) => Err(ParseError::Scheme),
        (Some((scheme, rest)), base) => {
            let https = matches!(scheme, Scheme::Https);
            let slashes = leading_slashes(rest);
            if let Some(base) = base
                && base.https == https
                && slashes < 2
            {
                return relative(rest, base);
            }
            authority(https, split_at(rest, slashes).1)
        }
        (None, Some(base)) => relative(&clean, base),
        (None, None) => Err(ParseError::Relative),
    }
}

fn split_scheme(input: &str) -> Option<(Scheme, &str)> {
    if !input
        .bytes()
        .next()
        .is_some_and(|byte| byte.is_ascii_alphabetic())
    {
        return None;
    }
    let colon = input
        .bytes()
        .position(|byte| !(byte.is_ascii_alphanumeric() || matches!(byte, b'+' | b'-' | b'.')))?;
    let (scheme, rest) = split_at(input, colon);
    let rest = rest.strip_prefix(':')?;
    let scheme = if scheme.eq_ignore_ascii_case("http") {
        Scheme::Http
    } else if scheme.eq_ignore_ascii_case("https") {
        Scheme::Https
    } else {
        Scheme::Other
    };
    Some((scheme, rest))
}

fn relative(input: &str, base: &Url) -> Result<Url, ParseError> {
    let before_query = base.query_end();
    match input.as_bytes().first() {
        None => Ok(base.without_fragment()),
        Some(b'?') => Ok(Draft::from_base(base, before_query, input.len()).finish(input)),
        Some(b'#') => {
            let before_fragment = base.fragment_end();
            let mut draft = Draft::from_base(base, before_fragment, input.len());
            draft.query_start = base.query_start.map(|start| index(start.get()));
            Ok(draft.finish(input))
        }
        Some(&first) if is_slash(first) => {
            let slashes = leading_slashes(input);
            if slashes >= 2 {
                let after = input
                    .strip_prefix("//")
                    .unwrap_or(split_at(input, slashes).1);
                return authority(base.https, after);
            }
            let path_start = index(base.path_start);
            let mut draft = Draft::from_base(base, path_start, input.len());
            draft.serialization.push('/');
            Ok(draft.finish_path(split_at(input, 1).1))
        }
        Some(_) => {
            let mut draft = Draft::from_base(base, before_query, input.len());
            pop_last_segment(&mut draft.serialization, draft.path_start);
            Ok(draft.finish_path(input))
        }
    }
}

fn authority(https: bool, input: &str) -> Result<Url, ParseError> {
    let end = input
        .bytes()
        .position(|byte| matches!(byte, b'/' | b'\\' | b'?' | b'#'))
        .unwrap_or(input.len());
    let (authority, rest) = split_at(input, end);
    let scheme = if https { "https://" } else { "http://" };
    let path_slash = rest.bytes().next().is_some_and(is_slash);
    let mut serialization =
        String::with_capacity(scheme.len() + input.len() + usize::from(!path_slash));
    serialization.push_str(scheme);
    let host_and_port = push_userinfo(&mut serialization, authority);
    let host_start = serialization.len();
    let (host, port) = split_at(host_and_port, host_end(host_and_port));
    let host = host::parse(host, &mut serialization)?;
    let host_end = serialization.len();
    let port = parse_port(port, https)?;
    if let Some(port) = port {
        serialization.push(':');
        push_decimal(&mut serialization, port);
    }
    let path_start = serialization.len();
    serialization.push('/');
    let rest = if path_slash {
        split_at(rest, 1).1
    } else {
        rest
    };
    let draft = Draft {
        serialization,
        https,
        host_start,
        host_end,
        host,
        port,
        path_start,
        query_start: None,
    };
    Ok(draft.finish_path(rest))
}

fn push_userinfo<'a>(serialization: &mut String, authority: &'a str) -> &'a str {
    let Some(at) = authority.bytes().rposition(|byte| byte == b'@') else {
        return authority;
    };
    let (userinfo, rest) = split_at(authority, at);
    let (username, password) = match userinfo.split_once(':') {
        Some((username, password)) => (username, password),
        None => (userinfo, ""),
    };
    push_encoded(serialization, username, EncodeSet::Userinfo);
    if !password.is_empty() {
        serialization.push(':');
        push_encoded(serialization, password, EncodeSet::Userinfo);
    }
    if !username.is_empty() || !password.is_empty() {
        serialization.push('@');
    }
    split_at(rest, 1).1
}

fn host_end(authority: &str) -> usize {
    let mut in_brackets = false;
    for (index, byte) in authority.bytes().enumerate() {
        match byte {
            b':' if !in_brackets => return index,
            b'[' => in_brackets = true,
            b']' => in_brackets = false,
            _ => {}
        }
    }
    authority.len()
}

fn parse_port(input: &str, https: bool) -> Result<Option<u16>, ParseError> {
    let Some(digits) = input.strip_prefix(':') else {
        return Ok(None);
    };
    let mut port: u32 = 0;
    for byte in digits.bytes() {
        if !byte.is_ascii_digit() {
            return Err(ParseError::Port);
        }
        port = port * 10 + u32::from(byte - b'0');
        if port > MAX_PORT {
            return Err(ParseError::Port);
        }
    }
    let default = if https { HTTPS_PORT } else { HTTP_PORT };
    let port = u16::try_from(port).map_err(|_| ParseError::Port)?;
    if digits.is_empty() || port == default {
        return Ok(None);
    }
    Ok(Some(port))
}

pub(crate) fn push_decimal(serialization: &mut String, value: u16) {
    let mut digits = [b'0'; PORT_DIGITS];
    let mut remaining = value;
    let mut start = PORT_DIGITS;
    for slot in digits.iter_mut().rev() {
        *slot = b'0' + u8::try_from(remaining % 10).unwrap_or_default();
        start -= 1;
        remaining /= 10;
        if remaining == 0 {
            break;
        }
    }
    for &digit in digits.get(start..).unwrap_or_default() {
        serialization.push(char::from(digit));
    }
}
