use alloc::vec::Vec;

use crate::driver::{Action, Level};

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

fn short(out: &mut Vec<u8>, text: &str) {
    let len = u8::try_from(text.len()).unwrap_or(u8::MAX);
    assert!(
        usize::from(len) == text.len(),
        "a short field is a fixed name"
    );
    out.push(len);
    out.extend_from_slice(text.as_bytes());
}

const fn level(level: Level) -> u8 {
    match level {
        Level::Debug => 0,
        Level::Info => 1,
        Level::Warn => 2,
        Level::Error => 3,
    }
}

pub(crate) fn encode(action: Action) -> Vec<u8> {
    let mut out = Vec::new();
    match action {
        Action::Open { stream, gateway } => {
            out.push(TAG_OPEN);
            out.extend_from_slice(&stream.to_le_bytes());
            out.extend_from_slice(&gateway.to_le_bytes());
        }
        Action::Write { stream, bytes } => {
            out.push(TAG_WRITE);
            out.extend_from_slice(&stream.to_le_bytes());
            out.extend_from_slice(&bytes);
        }
        Action::CloseWrite { stream } => {
            out.push(TAG_CLOSE_WRITE);
            out.extend_from_slice(&stream.to_le_bytes());
        }
        Action::Close { stream } => {
            out.push(TAG_CLOSE);
            out.extend_from_slice(&stream.to_le_bytes());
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
    }
    out
}
