#![no_main]

use anon_rpc_tor::client::{DECODED_LEN_MAX, decode_dir_response};
use libfuzzer_sys::fuzz_target;

const STORED_LEN_MAX: usize = 65_535;
const ZSTD_MAGIC: u32 = 0xFD2F_B528;
const ZSTD_SKIPPABLE_MAGIC: u32 = 0x184D_2A50;
const ADLER_MOD: u32 = 65_521;

fn adler32(data: &[u8]) -> u32 {
    let (mut a, mut b) = (1u32, 0u32);
    for &byte in data {
        a = (a + u32::from(byte)) % ADLER_MOD;
        b = (b + a) % ADLER_MOD;
    }
    (b << 16) | a
}

fn zlib_stored(data: &[u8], out: &mut Vec<u8>) {
    out.extend_from_slice(&[0x78, 0x01]);
    let chunks: Vec<&[u8]> = data.chunks(STORED_LEN_MAX).collect();
    if chunks.is_empty() {
        out.extend_from_slice(&[1, 0, 0, 0xff, 0xff]);
    }
    for (index, chunk) in chunks.iter().enumerate() {
        out.push(u8::from(index + 1 == chunks.len()));
        let len = u16::try_from(chunk.len()).expect("a stored block fits u16");
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(&(!len).to_le_bytes());
        out.extend_from_slice(chunk);
    }
    out.extend_from_slice(&adler32(data).to_be_bytes());
}

fn zstd_raw(data: &[u8], content_size: bool, out: &mut Vec<u8>) {
    out.extend_from_slice(&ZSTD_MAGIC.to_le_bytes());
    if content_size {
        out.push(0b1010_0000);
        out.extend_from_slice(&u32::try_from(data.len()).expect("short").to_le_bytes());
    } else {
        out.extend_from_slice(&[0, 13 << 3]);
    }
    let header = (u32::try_from(data.len()).expect("short") << 3) | 1;
    out.extend_from_slice(&header.to_le_bytes()[..3]);
    out.extend_from_slice(data);
}

fn zstd_frames(data: &[u8], out: &mut Vec<u8>) {
    let (first, second) = data.split_at(data.len() / 2);
    zstd_raw(first, true, out);
    let skipped = &data[..data.len().min(16)];
    let nibble = u32::try_from(data.len() % 16).expect("a nibble");
    out.extend_from_slice(&(ZSTD_SKIPPABLE_MAGIC | nibble).to_le_bytes());
    out.extend_from_slice(&u32::try_from(skipped.len()).expect("short").to_le_bytes());
    out.extend_from_slice(skipped);
    zstd_raw(second, false, out);
}

fuzz_target!(|input: &[u8]| {
    let Some((&mode, data)) = input.split_first() else {
        return;
    };
    let mut response = b"HTTP/1.0 200 OK\r\n".to_vec();
    match mode % 6 {
        0 => {
            if let Ok(body) = decode_dir_response(data) {
                assert!(body.len() <= DECODED_LEN_MAX.max(data.len()));
            }
            return;
        }
        1 => response.extend_from_slice(b"\r\n"),
        2 => {
            response.extend_from_slice(b"Content-Encoding: deflate\r\n\r\n");
            zlib_stored(data, &mut response);
            zlib_stored(&[], &mut response);
        }
        3 => {
            response.extend_from_slice(b"Content-Encoding: x-zstd\r\n\r\n");
            zstd_raw(data, true, &mut response);
        }
        4 => {
            response.extend_from_slice(b"Content-Encoding: x-zstd\r\n\r\n");
            zstd_raw(data, false, &mut response);
        }
        _ => {
            response.extend_from_slice(b"Content-Encoding: x-zstd\r\n\r\n");
            zstd_frames(data, &mut response);
        }
    }
    if mode % 6 == 1 {
        response.extend_from_slice(data);
    }
    assert_eq!(decode_dir_response(&response).as_deref(), Ok(data));
});
