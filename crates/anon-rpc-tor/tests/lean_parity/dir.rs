use std::fmt::Write;

use anon_rpc_tor::dir::Lexer;
use anon_rpc_tor::dirclient::{Encoding, read_head};

fn unhex(text: &str) -> Vec<u8> {
    assert_eq!(text.len() % 2, 0, "odd hex length");
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).unwrap())
        .collect()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut text, byte| {
        write!(text, "{byte:02x}").unwrap();
        text
    })
}

fn coding(encoding: Option<Encoding>) -> &'static str {
    match encoding {
        None => "none",
        Some(Encoding::Identity) => "identity",
        Some(Encoding::Deflate) => "deflate",
        Some(Encoding::Zstd) => "zstd",
    }
}

fn head(octets: &str) -> String {
    let octets = unhex(octets);
    match read_head(&octets) {
        Ok(None) => "more".into(),
        Err(error) => format!("{error:?}"),
        Ok(Some((head, used))) => {
            let ce = head
                .content_encoding
                .map_or("-".into(), |value| format!("={}", hex(value)));
            format!(
                "ok {} {used} ={} {ce} {} {}",
                head.status,
                hex(head.reason),
                coding(head.encoding(false)),
                coding(head.encoding(true)),
            )
        }
    }
}

/// FNV-1a, 64 bits.
fn fnv(text: &str) -> u64 {
    text.bytes().fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    })
}

/// The lexer's position, which only its `Debug` shows outside the crate.
fn position(lexer: &Lexer<'_>) -> usize {
    let debug = format!("{lexer:?}");
    let (_, tail) = debug.rsplit_once("position: ").unwrap();
    tail.trim_end_matches(" }").parse().unwrap()
}

fn lex(text: &str) -> String {
    let text = String::from_utf8(unhex(text)).unwrap();
    let mut lexer = Lexer::new(&text);
    let mut tokens = Vec::new();
    // Bound: each item takes at least one octet of the text.
    loop {
        match lexer.next_item() {
            Ok(None) => {
                tokens.push("end".to_owned());
                break;
            }
            Err(error) => {
                tokens.push(format!("err:{error:?}:{}", position(&lexer)));
                break;
            }
            Ok(Some(item)) => {
                let mut token = format!(
                    "i{}:{}:{}",
                    position(&lexer),
                    hex(item.keyword().as_bytes()),
                    u8::from(item.has_object()),
                );
                if text.is_ascii() {
                    write!(token, ":{:016x}", fnv(&format!("{item:?}"))).unwrap();
                }
                tokens.push(token);
            }
        }
    }
    tokens.join(" ")
}

pub(super) fn run(kind: &str, fields: &[&str]) -> Option<String> {
    match (kind, fields) {
        ("head", [octets]) => Some(head(octets)),
        ("lex", [text]) => Some(lex(text)),
        _ => None,
    }
}
