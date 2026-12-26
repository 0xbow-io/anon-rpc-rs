#![expect(
    clippy::expect_used,
    clippy::indexing_slicing,
    reason = "the fixture is the simulator's own: a fixture that fails to build stops the run"
)]

use core::fmt::Write as _;
use std::string::String;
use std::vec::Vec;

use super::Fault;
use crate::bootstrap;

const CONSENSUS_ZST: &[u8] =
    include_bytes!("../../../anon-rpc-tor/fixtures/dir-2026-12-19/consensus-microdesc.zst");
const CERTS_ZST: &[u8] =
    include_bytes!("../../../anon-rpc-tor/fixtures/dir-2026-12-19/authority-certs.zst");
const MICRODESCS_ZST: &[u8] =
    include_bytes!("../../../anon-rpc-tor/fixtures/dir-2026-12-19/microdescs.zst");
const CONSENSUS_LEN: usize = 3_594_933;
const CERTS_LEN: usize = 28_525;
const MICRODESCS_LEN: usize = 4_795_243;
const WINDOW_MAX: u64 = 1 << 23;
const RAW_BLOCK_LEN_MAX: usize = 1 << 17;
const RAW_WINDOW_DESCRIPTOR: u8 = 7 << 3;
const ZSTD_MAGIC: [u8; 4] = [0x28, 0xb5, 0x2f, 0xfd];
const TRUNCATE_LEN: usize = 1_000;

pub struct Fixture {
    pub archive: Vec<u8>,
    pub consensus: Vec<u8>,
    pub certs: Vec<u8>,
    pub microdescs: Vec<u8>,
    pub changed_microdesc: Vec<u8>,
    pub md_starts: Vec<usize>,
    pub fresh_until_s: u64,
    pub corrupt_consensus: Vec<u8>,
    pub corrupt_microdesc: Vec<u8>,
    pub valid_after_s: u64,
    pub valid_until_s: u64,
    pub addresses: std::collections::BTreeSet<std::net::SocketAddr>,
}

fn inflate(frame: &[u8], len: usize) -> Vec<u8> {
    let (text, rest) = zstd_decoder::decode(frame, len, WINDOW_MAX).expect("a fixture decodes");
    assert!(rest.is_empty(), "a fixture is one frame");
    text
}

fn put_u16(out: &mut Vec<u8>, value: usize) {
    out.extend_from_slice(
        &u16::try_from(value)
            .expect("fits a zip field")
            .to_le_bytes(),
    );
}

fn put_u32(out: &mut Vec<u8>, value: usize) {
    out.extend_from_slice(
        &u32::try_from(value)
            .expect("fits a zip field")
            .to_le_bytes(),
    );
}

pub fn stored_zip(files: &[(&str, &[u8])]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut central = Vec::new();
    for &(name, data) in files {
        let offset = out.len();
        for (header, signature) in [(&mut out, 0x0403_4b50), (&mut central, 0x0201_4b50)] {
            put_u32(header, signature);
            put_u16(header, 20);
            if signature == 0x0201_4b50 {
                put_u16(header, 20);
            }
            for field in [0, 0, 0, 0] {
                put_u16(header, field);
            }
            put_u32(header, 0);
            put_u32(header, data.len());
            put_u32(header, data.len());
            put_u16(header, name.len());
            put_u16(header, 0);
            if signature == 0x0201_4b50 {
                for field in [0, 0, 0] {
                    put_u16(header, field);
                }
                put_u32(header, 0);
                put_u32(header, offset);
            }
            header.extend_from_slice(name.as_bytes());
        }
        out.extend_from_slice(data);
    }
    let directory_at = out.len();
    out.extend_from_slice(&central);
    put_u32(&mut out, 0x0605_4b50);
    for field in [0, 0, files.len(), files.len()] {
        put_u16(&mut out, field);
    }
    put_u32(&mut out, central.len());
    put_u32(&mut out, directory_at);
    put_u16(&mut out, 0);
    out
}

pub fn raw_frame(content: &[u8]) -> Vec<u8> {
    let mut frame = ZSTD_MAGIC.to_vec();
    frame.extend_from_slice(&[0, RAW_WINDOW_DESCRIPTOR]);
    let blocks = content.len().div_ceil(RAW_BLOCK_LEN_MAX).max(1);
    for index in 0..blocks {
        let block = content
            .get(index * RAW_BLOCK_LEN_MAX..((index + 1) * RAW_BLOCK_LEN_MAX).min(content.len()))
            .unwrap_or_default();
        let last = u32::from(index + 1 == blocks);
        let header = (u32::try_from(block.len()).expect("a block fits") << 3) | last;
        frame.extend_from_slice(&header.to_le_bytes()[..3]);
        frame.extend_from_slice(block);
    }
    frame
}

fn corrupt_at(text: &[u8], marker: &[u8], pair: [u8; 2]) -> Vec<u8> {
    let at = text
        .windows(marker.len())
        .position(|window| window == marker)
        .expect("the marker is in the fixture")
        + marker.len();
    let mut changed = text.to_vec();
    changed[at] = if changed[at] == pair[0] {
        pair[1]
    } else {
        pair[0]
    };
    changed
}

fn changed_entry(honest: &[u8], changed: &[u8], starts: &[usize]) -> Vec<u8> {
    let at = honest
        .iter()
        .zip(changed)
        .position(|(a, b)| a != b)
        .expect("the corrupt fixture differs");
    let index = starts.partition_point(|&start| start <= at) - 1;
    let end = starts.get(index + 1).copied().unwrap_or(changed.len());
    changed[starts[index]..end].to_vec()
}

impl Fixture {
    pub fn load() -> Self {
        let consensus = inflate(CONSENSUS_ZST, CONSENSUS_LEN);
        let certs = inflate(CERTS_ZST, CERTS_LEN);
        let microdescs = inflate(MICRODESCS_ZST, MICRODESCS_LEN);
        let zip = |consensus: &[u8], microdescs: &[u8]| {
            stored_zip(&[
                (bootstrap::CONSENSUS_NAME, consensus),
                (bootstrap::CERTS_NAME, &certs),
                (bootstrap::MICRODESCS_NAME, microdescs),
            ])
        };
        let archive = zip(&consensus, &microdescs);
        let changed_consensus = corrupt_at(&consensus, b"\nw Bandwidth=", *b"12");
        let changed_microdesc = corrupt_at(&microdescs, b"\nid ed25519 ", *b"AB");
        let corrupt_consensus = zip(&changed_consensus, &microdescs);
        let corrupt_microdesc = zip(&consensus, &changed_microdesc);
        let consensus_text = core::str::from_utf8(&consensus).expect("UTF-8");
        let parsed =
            anon_rpc_tor::dir::Consensus::parse(consensus_text).expect("the fixture parses");
        let valid_after_s = u64::try_from(parsed.valid_after_s).expect("after 1970");
        let valid_until_s = u64::try_from(parsed.valid_until_s).expect("after 1970");
        let fresh_until_s = u64::try_from(parsed.fresh_until_s).expect("after 1970");
        let md_starts: Vec<usize> =
            anon_rpc_tor::dir::microdescs(core::str::from_utf8(&microdescs).expect("UTF-8"))
                .map(|document| document.text.as_ptr().addr() - microdescs.as_ptr().addr())
                .collect();
        let addresses = parsed
            .relays
            .iter()
            .map(|relay| std::net::SocketAddr::from((relay.ipv4, relay.or_port)))
            .chain(
                anon_rpc_tor::dir::FALLBACK_DIRS
                    .iter()
                    .flat_map(|dir| dir.or_ports.iter().copied()),
            )
            .collect();
        let opened = bootstrap::open(archive.clone()).expect("the fixture opens");
        assert!(
            opened.summary.valid_until_s == parsed.valid_until_s,
            "the header lifetime matches the full parse"
        );
        let changed_microdesc = changed_entry(&microdescs, &changed_microdesc, &md_starts);
        Self {
            archive,
            consensus,
            certs,
            microdescs,
            changed_microdesc,
            md_starts,
            fresh_until_s,
            corrupt_consensus,
            corrupt_microdesc,
            valid_after_s,
            valid_until_s,
            addresses,
        }
    }

    pub fn metadata(&self, fault: Fault) -> Vec<u8> {
        let (protocol, capabilities, demo) = match fault {
            Fault::Demo => (
                "kps-http/1",
                r#"["metadata","bootstrap","connect"]"#,
                "true",
            ),
            Fault::NoBootstrap => ("kps-http/1", r#"["metadata","connect"]"#, "false"),
            Fault::NoConnect => ("kps-http/1", r#"["metadata","bootstrap"]"#, "false"),
            Fault::BadMetadata => (
                "kps-http/2",
                r#"["metadata","bootstrap","connect"]"#,
                "false",
            ),
            _ => (
                "kps-http/1",
                r#"["metadata","bootstrap","connect","relay-random"]"#,
                "false",
            ),
        };
        if fault == Fault::Status {
            return b"HTTP/1.1 503 Service Unavailable\r\ncontent-length: 0\r\n\r\n".to_vec();
        }
        let body = std::format!(
            r#"{{"protocol":"{protocol}","software":"tor-js-gateway","capabilities":{capabilities},"addresses":[],"demo":{demo}}}"#
        );
        let mut response = std::format!(
            "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: {}\r\n\r\n",
            body.len()
        )
        .into_bytes();
        response.extend_from_slice(body.as_bytes());
        response
    }

    pub fn archive_response(&self, fault: Fault) -> Vec<u8> {
        let archive = match fault {
            Fault::CorruptConsensus => &self.corrupt_consensus,
            Fault::CorruptMicrodesc => &self.corrupt_microdesc,
            _ => &self.archive,
        };
        let mut frame = raw_frame(archive);
        if fault == Fault::Truncate {
            frame.truncate(frame.len() - TRUNCATE_LEN);
        }
        let mut head =
            String::from("HTTP/1.1 200 OK\r\ncontent-type: application/octet-stream\r\n");
        let archive_len = archive.len() + usize::from(fault == Fault::WrongLength);
        if fault != Fault::NoLength {
            let _ = write!(head, "x-decompressed-content-length: {archive_len}\r\n");
        }
        let _ = write!(head, "content-length: {}\r\n\r\n", frame.len());
        let mut response = head.into_bytes();
        response.extend_from_slice(&frame);
        response
    }
}
