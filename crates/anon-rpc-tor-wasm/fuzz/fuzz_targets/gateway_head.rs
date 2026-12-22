#![no_main]

use anon_rpc_tor_wasm::head::{
    self, HEAD_LEN_MAX, HEADERS_MAX, HeadError, INTERIM_MAX, LENGTH_DIGITS_MAX, Parsed,
};
use libfuzzer_sys::fuzz_target;

const HEADERS: usize = HEADERS_MAX as usize;

enum Verdict {
    Partial,
    Refused,
    Complete {
        status: u16,
        head_len: usize,
        content_len: Option<u64>,
        decompressed_len: Option<u64>,
    },
}

fn length(slot: &mut Option<u64>, value: &[u8]) -> Result<(), ()> {
    let digits = value.len() <= LENGTH_DIGITS_MAX as usize
        && !value.is_empty()
        && value.iter().all(u8::is_ascii_digit);
    if slot.is_some() || !digits {
        return Err(());
    }
    *slot = std::str::from_utf8(value)
        .ok()
        .and_then(|text| text.parse().ok());
    Ok(())
}

fn bare_lf(bytes: &[u8]) -> bool {
    bytes
        .iter()
        .enumerate()
        .any(|(at, &byte)| byte == b'\n' && (at == 0 || bytes[at - 1] != b'\r'))
}

fn profile(
    response: &httparse::Response<'_, '_>,
    block: &[u8],
) -> Result<(Option<u64>, Option<u64>), ()> {
    if response.version != Some(1)
        || bare_lf(block)
        || response.code == Some(101)
        || response.code < Some(100)
    {
        return Err(());
    }
    let (mut content_len, mut decompressed_len) = (None, None);
    for header in response.headers.iter() {
        let name = header.name.to_ascii_lowercase();
        match name.as_str() {
            "transfer-encoding" | "upgrade" => return Err(()),
            "content-length" => length(&mut content_len, header.value)?,
            "x-decompressed-content-length" => length(&mut decompressed_len, header.value)?,
            _ => {}
        }
    }
    Ok((content_len, decompressed_len))
}

fn oracle(data: &[u8]) -> Verdict {
    let window = &data[..data.len().min(HEAD_LEN_MAX)];
    let mut at = 0;
    for _ in 0..=INTERIM_MAX {
        if matches!(window.get(at), Some(b'\r' | b'\n')) {
            return Verdict::Refused;
        }
        let mut headers = [httparse::EMPTY_HEADER; HEADERS];
        let mut response = httparse::Response::new(&mut headers);
        let used = match response.parse(&window[at..]) {
            Ok(httparse::Status::Complete(used)) => used,
            Ok(httparse::Status::Partial) if data.len() > HEAD_LEN_MAX => return Verdict::Refused,
            Ok(httparse::Status::Partial) => return Verdict::Partial,
            Err(_) => return Verdict::Refused,
        };
        let Ok((content_len, decompressed_len)) = profile(&response, &window[at..at + used]) else {
            return Verdict::Refused;
        };
        let status = response.code.unwrap_or_default();
        if status >= 200 {
            return Verdict::Complete {
                status,
                head_len: at + used,
                content_len,
                decompressed_len,
            };
        }
        at += used;
    }
    Verdict::Refused
}

fn refused_early(error: HeadError, data: &[u8]) -> bool {
    let strict = matches!(
        error,
        HeadError::Version
            | HeadError::Status
            | HeadError::TransferEncoding
            | HeadError::Upgrade
            | HeadError::ContentLength
            | HeadError::DuplicateLength
    );
    strict || bare_lf(data)
}

fuzz_target!(|data: &[u8]| {
    match (head::parse(data), oracle(data)) {
        (Ok(Parsed::Partial), Verdict::Partial) | (Err(_), Verdict::Refused) => {}
        (Err(error), Verdict::Partial) if refused_early(error, data) => {}
        (
            Ok(Parsed::Complete { head, head_len }),
            Verdict::Complete {
                status,
                head_len: their_len,
                content_len,
                decompressed_len,
            },
        ) => {
            assert_eq!(head.status, status);
            assert_eq!(usize::from(head_len), their_len);
            assert_eq!(head.content_len, content_len);
            assert_eq!(head.decompressed_len, decompressed_len);
        }
        (ours, _) => panic!("ours {ours:?} disagrees with the profile over httparse"),
    }
});
