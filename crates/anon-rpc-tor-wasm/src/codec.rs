use alloc::string::String;
use alloc::vec::Vec;

use crate::driver::{Action, Level, StreamId};

pub(crate) const TAG_OPEN: u8 = 1;
pub(crate) const TAG_WRITE: u8 = 2;
pub(crate) const TAG_CLOSE_WRITE: u8 = 3;
pub(crate) const TAG_CLOSE: u8 = 4;
pub(crate) const TAG_LOAD: u8 = 5;
pub(crate) const TAG_STORE: u8 = 6;
pub(crate) const TAG_WAKE_AT: u8 = 7;
pub(crate) const TAG_LOG: u8 = 8;
pub(crate) const TAG_READY: u8 = 9;
pub(crate) const TAG_FAILED: u8 = 10;
pub(crate) const TAG_RESPOND: u8 = 11;
pub(crate) const TAG_BODY: u8 = 12;
pub(crate) const TAG_FINISH: u8 = 13;
pub(crate) const TAG_CALL_FAILED: u8 = 14;
pub(crate) const TAG_REMOVE: u8 = 15;
pub(crate) const TAG_HANG_UP: u8 = 16;

fn short(out: &mut Vec<u8>, text: &str) {
    let len = u8::try_from(text.len()).unwrap_or(u8::MAX);
    assert!(
        usize::from(len) == text.len(),
        "a short field is a fixed name"
    );
    out.push(len);
    out.extend_from_slice(text.as_bytes());
}

fn respond(out: &mut Vec<u8>, call: u32, status: u16, headers: &[(String, Vec<u8>)]) {
    out.push(TAG_RESPOND);
    out.extend_from_slice(&call.to_le_bytes());
    out.extend_from_slice(&status.to_le_bytes());
    let count = u16::try_from(headers.len()).unwrap_or(u16::MAX);
    assert!(
        usize::from(count) == headers.len(),
        "a head has at most HEADERS_MAX lines"
    );
    out.extend_from_slice(&count.to_le_bytes());
    for (name, value) in headers {
        let name_len = u16::try_from(name.len()).unwrap_or(u16::MAX);
        let value_len = u32::try_from(value.len()).unwrap_or(u32::MAX);
        assert!(
            usize::from(name_len) == name.len() && value_len as usize == value.len(),
            "a header line fits its length fields"
        );
        out.extend_from_slice(&name_len.to_le_bytes());
        out.extend_from_slice(name.as_bytes());
        out.extend_from_slice(&value_len.to_le_bytes());
        out.extend_from_slice(value);
    }
}

const fn level(level: Level) -> u8 {
    match level {
        Level::Debug => 0,
        Level::Info => 1,
        Level::Warn => 2,
        Level::Error => 3,
    }
}

fn on_stream(out: &mut Vec<u8>, tag: u8, stream: StreamId) {
    out.push(tag);
    out.extend_from_slice(&stream.to_le_bytes());
}

pub(crate) fn encode(action: Action) -> Vec<u8> {
    let mut out = Vec::new();
    match action {
        Action::Open {
            stream, gateway, ..
        } => {
            on_stream(&mut out, TAG_OPEN, stream);
            out.extend_from_slice(&gateway.to_le_bytes());
        }
        Action::Write { stream, bytes } => {
            on_stream(&mut out, TAG_WRITE, stream);
            out.extend_from_slice(&bytes);
        }
        Action::CloseWrite { stream } => on_stream(&mut out, TAG_CLOSE_WRITE, stream),
        Action::Close { stream } => on_stream(&mut out, TAG_CLOSE, stream),
        Action::HangUp { gateway } => {
            out.push(TAG_HANG_UP);
            out.extend_from_slice(&gateway.to_le_bytes());
        }
        Action::Load { key } => {
            out.push(TAG_LOAD);
            out.extend_from_slice(key.as_bytes());
        }
        Action::Store { key, bytes } => {
            out.push(TAG_STORE);
            short(&mut out, key);
            out.extend_from_slice(&bytes);
        }
        Action::StoreShared { key, head, body } => {
            let head = head.as_deref().map_or(&[][..], |head| &head[..]);
            let bytes = body.bytes();
            out.reserve_exact(2 + key.len() + head.len() + bytes.len());
            out.push(TAG_STORE);
            short(&mut out, key);
            out.extend_from_slice(head);
            out.extend_from_slice(bytes);
        }
        Action::Remove { key } => {
            out.push(TAG_REMOVE);
            out.extend_from_slice(key.as_bytes());
        }
        Action::WakeAt { at_ms } => {
            out.push(TAG_WAKE_AT);
            out.extend_from_slice(&at_ms.to_le_bytes());
        }
        Action::Log {
            level: at,
            span,
            text,
        } => {
            out.push(TAG_LOG);
            out.push(level(at));
            short(&mut out, span);
            out.extend_from_slice(text.as_bytes());
        }
        Action::Ready => out.push(TAG_READY),
        Action::Failed { code, text } => {
            out.push(TAG_FAILED);
            short(&mut out, code);
            out.extend_from_slice(text.as_bytes());
        }
        call => encode_call(call, &mut out),
    }
    out
}

fn encode_call(action: Action, out: &mut Vec<u8>) {
    match action {
        Action::Respond {
            call,
            status,
            headers,
        } => respond(out, call, status, &headers),
        Action::Body { call, bytes } => {
            out.push(TAG_BODY);
            out.extend_from_slice(&call.to_le_bytes());
            out.extend_from_slice(&bytes);
        }
        Action::Finish { call } => {
            out.push(TAG_FINISH);
            out.extend_from_slice(&call.to_le_bytes());
        }
        Action::CallFailed { call, error, text } => {
            out.push(TAG_CALL_FAILED);
            out.extend_from_slice(&call.to_le_bytes());
            short(out, error.code());
            short(out, error.tor_kind().unwrap_or_default());
            out.extend_from_slice(text.as_bytes());
        }
        _ => {}
    }
}
