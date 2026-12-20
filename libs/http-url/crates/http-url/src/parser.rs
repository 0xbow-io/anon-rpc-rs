use alloc::string::{String, ToString};

use crate::encode::{EncodeSet, push_encoded};
use crate::path::{pop_last_segment, push_path};
use crate::{HTTP_PORT, HTTPS_PORT, HostKind, MAX_INPUT_BYTES, ParseError, Url, host};

const MAX_PORT: u32 = 65_535;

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

impl Draft {
    fn from_base(base: &Url, end: usize) -> Self {
        Self {
            serialization: base
                .serialization
                .get(..end)
                .unwrap_or_default()
                .to_string(),
            https: base.https,
            host_start: base.host_start,
            host_end: base.host_end,
            host: base.host,
            port: base.port,
            path_start: base.path_start,
            query_start: None,
        }
    }

    fn finish(mut self, rest: &str) -> Url {
        let mut fragment = rest.strip_prefix('#');
        if let Some(query_and_fragment) = rest.strip_prefix('?') {
            let (query, after) = match query_and_fragment.split_once('#') {
                Some((query, after)) => (query, Some(after)),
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
            serialization: self.serialization,
            https: self.https,
            host_start: self.host_start,
            host_end: self.host_end,
            host: self.host,
            port: self.port,
            path_start: self.path_start,
            query_start: self.query_start,
            fragment_start,
        };
        url.assert_invariants();
        url
    }

    fn finish_path(mut self, input: &str) -> Url {
        let (path, rest) = split_at(input, input.find(['?', '#']).unwrap_or(input.len()));
        push_path(&mut self.serialization, self.path_start, path);
        self.finish(rest)
    }
}

fn split_at(text: &str, index: usize) -> (&str, &str) {
    let split = text.split_at_checked(index);
    assert!(split.is_some());
    split.unwrap_or((text, ""))
}

fn is_slash(byte: u8) -> bool {
    byte == b'/' || byte == b'\\'
}

fn leading_slashes(input: &str) -> usize {
    input.bytes().take_while(|&byte| is_slash(byte)).count()
}

pub(crate) fn parse(input: &str, base: Option<&Url>) -> Result<Url, ParseError> {
    if input.len() > MAX_INPUT_BYTES {
        return Err(ParseError::TooLong);
    }
    let clean: String = input
        .trim_matches(|c: char| c <= ' ')
        .chars()
        .filter(|&c| !matches!(c, '\t' | '\n' | '\r'))
        .collect();
    match (split_scheme(&clean), base) {
        (Some((Scheme::Other, _)), _) => Err(ParseError::Scheme),
        (Some((scheme, rest)), base) => {
            let https = matches!(scheme, Scheme::Https);
            if let Some(base) = base
                && base.https == https
                && leading_slashes(rest) < 2
            {
                return relative(rest, base);
            }
            let serialization = String::from(if https { "https:" } else { "http:" });
            authority(
                serialization,
                https,
                split_at(rest, leading_slashes(rest)).1,
            )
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
    let before_query = base
        .query_start
        .or(base.fragment_start)
        .unwrap_or(base.serialization.len());
    match input.as_bytes().first() {
        None => Ok(base.without_fragment()),
        Some(b'?') => Ok(Draft::from_base(base, before_query).finish(input)),
        Some(b'#') => {
            let before_fragment = base.fragment_start.unwrap_or(base.serialization.len());
            let mut draft = Draft::from_base(base, before_fragment);
            draft.query_start = base.query_start;
            Ok(draft.finish(input))
        }
        Some(&first) if is_slash(first) => {
            let slashes = leading_slashes(input);
            if slashes >= 2 {
                let serialization = String::from(if base.https { "https:" } else { "http:" });
                let after = input
                    .strip_prefix("//")
                    .unwrap_or(split_at(input, slashes).1);
                return authority(serialization, base.https, after);
            }
            let mut draft = Draft::from_base(base, base.path_start);
            draft.serialization.push('/');
            Ok(draft.finish_path(split_at(input, 1).1))
        }
        Some(_) => {
            let mut draft = Draft::from_base(base, before_query);
            pop_last_segment(&mut draft.serialization, draft.path_start);
            Ok(draft.finish_path(input))
        }
    }
}

fn authority(mut serialization: String, https: bool, input: &str) -> Result<Url, ParseError> {
    serialization.push_str("//");
    let rest = push_userinfo(&mut serialization, input);
    let host_start = serialization.len();
    let (host, rest) = split_at(rest, host_end(rest));
    let host = host::parse(host, &mut serialization)?;
    let host_end = serialization.len();
    let (port, rest) = parse_port(rest, https)?;
    if let Some(port) = port {
        serialization.push(':');
        serialization.push_str(&port.to_string());
    }
    let path_start = serialization.len();
    serialization.push('/');
    let rest = rest.strip_prefix(['/', '\\']).unwrap_or(rest);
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

fn push_userinfo<'a>(serialization: &mut String, input: &'a str) -> &'a str {
    let end = input.find(['/', '?', '#', '\\']).unwrap_or(input.len());
    let Some(at) = split_at(input, end).0.rfind('@') else {
        return input;
    };
    let (userinfo, rest) = split_at(input, at);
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

fn host_end(input: &str) -> usize {
    let mut in_brackets = false;
    for (index, byte) in input.bytes().enumerate() {
        match byte {
            b':' if !in_brackets => return index,
            b'/' | b'\\' | b'?' | b'#' => return index,
            b'[' => in_brackets = true,
            b']' => in_brackets = false,
            _ => {}
        }
    }
    input.len()
}

fn parse_port(input: &str, https: bool) -> Result<(Option<u16>, &str), ParseError> {
    let Some(digits_and_rest) = input.strip_prefix(':') else {
        return Ok((None, input));
    };
    let end = digits_and_rest
        .find(['/', '?', '#', '\\'])
        .unwrap_or(digits_and_rest.len());
    let (digits, rest) = split_at(digits_and_rest, end);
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
        return Ok((None, rest));
    }
    Ok((Some(port), rest))
}
