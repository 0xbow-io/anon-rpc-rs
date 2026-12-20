//! The link kinds (`lean/AnonRpcTor/Parity/Link.lean` documents them) drive `negotiate`,
//! `versions_body`, `Certs` and `Netinfo::parse`.

use std::fmt::Write;

use anon_rpc_tor::link::{self, Certs, LinkError, NetAddress, Netinfo};

const CERT_TYPES: u8 = 8;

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

fn versions(body: &[u8]) -> String {
    match link::negotiate(body) {
        Ok(version) => format!("ok {version}"),
        Err(LinkError::VersionsOddLength) => "odd".to_owned(),
        Err(LinkError::NoCommonVersion) => "none".to_owned(),
        Err(error) => format!("{error:?}"),
    }
}

fn certs(body: &[u8]) -> String {
    let certs = match Certs::parse(body) {
        Ok(certs) => certs,
        Err(LinkError::Truncated) => return "truncated".to_owned(),
        Err(error) => return format!("{error:?}"),
    };
    let entries: Vec<String> = certs
        .iter()
        .map(|entry| format!("{}:{}", entry.cert_type, hex(entry.body)))
        .collect();
    let entries = if entries.is_empty() {
        "-".to_owned()
    } else {
        entries.join(",")
    };
    let onlys: String = (0..CERT_TYPES)
        .map(|cert_type| match certs.only(cert_type) {
            Ok(_) => 'o',
            Err(LinkError::MissingCert(t)) if t == cert_type => 'm',
            Err(LinkError::DuplicateCert(t)) if t == cert_type => 'd',
            Err(_) => '?',
        })
        .collect();
    let gets: Vec<String> = (0..CERT_TYPES)
        .map(|cert_type| {
            certs
                .get(cert_type)
                .map_or_else(|| "-".to_owned(), |body| format!("={}", hex(body)))
        })
        .collect();
    format!("ok {entries} {onlys} {}", gets.join(","))
}

fn netinfo(body: &[u8]) -> String {
    match Netinfo::parse(body) {
        Ok(netinfo) => {
            let other = match netinfo.other {
                NetAddress::V4(octets) => format!("v4:{}", hex(&octets)),
                NetAddress::V6(octets) => format!("v6:{}", hex(&octets)),
                NetAddress::Other => "other".to_owned(),
            };
            format!("ok {} {other}", netinfo.time_s)
        }
        Err(LinkError::Truncated) => "truncated".to_owned(),
        Err(error) => format!("{error:?}"),
    }
}

pub(super) fn run(kind: &str, fields: &[&str]) -> Option<String> {
    let result = match (kind, fields) {
        ("link-versions", [body]) => versions(&unhex(body)),
        ("link-versions-body", ["-"]) => hex(&link::versions_body()),
        ("link-certs", [body]) => certs(&unhex(body)),
        ("link-netinfo", [body]) => netinfo(&unhex(body)),
        _ => return None,
    };
    Some(format!("{kind} {result}"))
}
