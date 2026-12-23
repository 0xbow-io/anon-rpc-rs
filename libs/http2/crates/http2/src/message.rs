use crate::fields::Fields;

pub const STATUS_MIN: u16 = 100;
pub const STATUS_MAX: u16 = 999;
pub const CONTENT_LENGTH_MAX: u64 = u64::MAX - 2;

const CONNECTION_SPECIFIC: [&[u8]; 5] = [
    b"connection",
    b"keep-alive",
    b"proxy-connection",
    b"transfer-encoding",
    b"upgrade",
];

#[derive(Clone, Copy, Debug)]
pub struct Request<'a> {
    pub method: &'a str,
    pub scheme: &'a str,
    pub authority: &'a str,
    pub path: &'a str,
    pub fields: &'a [(&'a str, &'a [u8])],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RequestError {
    Method,
    Scheme,
    Authority,
    Path,
    FieldName,
    FieldValue,
    ConnectionField,
    TooManyFields,
    TooLarge,
}

pub(crate) const fn is_token_byte(byte: u8) -> bool {
    matches!(byte,
        b'!' | b'#' | b'$' | b'%' | b'&' | b'\'' | b'*' | b'+' | b'-' | b'.' | b'^' | b'_' | b'`'
        | b'|' | b'~' | b'0'..=b'9' | b'a'..=b'z' | b'A'..=b'Z')
}

const fn is_value_byte(byte: u8) -> bool {
    byte == b'\t' || (byte >= b' ' && byte != 0x7f)
}

const fn is_edge_space(byte: u8) -> bool {
    byte == b' ' || byte == b'\t'
}

pub(crate) fn value_is_valid(value: &[u8]) -> bool {
    let edges_clear = match (value.first(), value.last()) {
        (Some(first), Some(last)) => !is_edge_space(*first) && !is_edge_space(*last),
        _ => true,
    };
    edges_clear && value.iter().copied().all(is_value_byte)
}

pub(crate) fn is_connection_specific(lowercase_name: &[u8]) -> bool {
    CONNECTION_SPECIFIC.contains(&lowercase_name)
}

pub(crate) fn check_request(request: &Request<'_>, fields_max: usize) -> Result<(), RequestError> {
    let token = |text: &str| !text.is_empty() && text.bytes().all(is_token_byte);
    if !token(request.method) {
        return Err(RequestError::Method);
    }
    if !matches!(request.scheme, "https" | "http") {
        return Err(RequestError::Scheme);
    }
    let graphic = |text: &str| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_graphic());
    if !graphic(request.authority) {
        return Err(RequestError::Authority);
    }
    if !graphic(request.path) {
        return Err(RequestError::Path);
    }
    if request.fields.len() > fields_max {
        return Err(RequestError::TooManyFields);
    }
    for (name, value) in request.fields {
        if !token(name) {
            return Err(RequestError::FieldName);
        }
        if !value_is_valid(value) {
            return Err(RequestError::FieldValue);
        }
        if field_is_refused(name, value) {
            return Err(RequestError::ConnectionField);
        }
    }
    Ok(())
}

fn field_is_refused(name: &str, value: &[u8]) -> bool {
    let refused = CONNECTION_SPECIFIC
        .iter()
        .any(|refused| name.as_bytes().eq_ignore_ascii_case(refused));
    let host = name.eq_ignore_ascii_case("host");
    let te = name.eq_ignore_ascii_case("te") && !value.eq_ignore_ascii_case(b"trailers");
    refused || host || te
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ResponseHead {
    pub(crate) status: u16,
    pub(crate) length: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Malformed {
    Status,
    Pseudo,
    Name,
    Value,
    ConnectionField,
    ContentLength,
}

fn name_is_valid(name: &[u8]) -> bool {
    !name.is_empty()
        && name
            .iter()
            .all(|byte| is_token_byte(*byte) && !byte.is_ascii_uppercase())
}

pub(crate) fn check_response(fields: &mut Fields) -> Result<ResponseHead, Malformed> {
    let status = match fields.get(0) {
        Some((b":status", value)) => status(value)?,
        _ => return Err(Malformed::Status),
    };
    fields.remove_first();
    let length = check_regular(fields)?;
    Ok(ResponseHead { status, length })
}

pub(crate) fn check_trailers(fields: &Fields) -> Result<(), Malformed> {
    check_regular(fields).map(drop)
}

fn check_regular(fields: &Fields) -> Result<Option<u64>, Malformed> {
    let mut length = None;
    for (name, value) in fields.iter() {
        if name.first() == Some(&b':') {
            return Err(Malformed::Pseudo);
        }
        if !name_is_valid(name) {
            return Err(Malformed::Name);
        }
        if !value_is_valid(value) {
            return Err(Malformed::Value);
        }
        if is_connection_specific(name) || (name == b"te" && value != b"trailers") {
            return Err(Malformed::ConnectionField);
        }
        if name == b"content-length" {
            let parsed = content_length(value)?;
            if length.is_some_and(|seen| seen != parsed) {
                return Err(Malformed::ContentLength);
            }
            length = Some(parsed);
        }
    }
    Ok(length)
}

fn status(value: &[u8]) -> Result<u16, Malformed> {
    let [a, b, c] = *value else {
        return Err(Malformed::Status);
    };
    if ![a, b, c].iter().all(u8::is_ascii_digit) {
        return Err(Malformed::Status);
    }
    let code = u16::from(a - b'0') * 100 + u16::from(b - b'0') * 10 + u16::from(c - b'0');
    if !(STATUS_MIN..=STATUS_MAX).contains(&code) {
        return Err(Malformed::Status);
    }
    Ok(code)
}

fn content_length(value: &[u8]) -> Result<u64, Malformed> {
    if value.is_empty() {
        return Err(Malformed::ContentLength);
    }
    let parsed = value.iter().try_fold(0_u64, |total, byte| {
        let digit = byte.checked_sub(b'0').filter(|digit| *digit < 10)?;
        total.checked_mul(10)?.checked_add(u64::from(digit))
    });
    parsed
        .filter(|length| *length <= CONTENT_LENGTH_MAX)
        .ok_or(Malformed::ContentLength)
}
