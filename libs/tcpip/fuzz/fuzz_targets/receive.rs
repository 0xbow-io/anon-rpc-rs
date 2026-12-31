#![no_main]
#![expect(
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    reason = "fuzz bytes become signed sequence offsets, which wrap modulo 2^32 as TCP's do"
)]

use libfuzzer_sys::fuzz_target;
use tcpip::tcp::wire::{ACK, FIN};
use tcpip_fuzz::wire::{Header, PAYLOAD_BYTES_MAX, Session, build, content};

const OPS_MAX: usize = 64;

fn word(data: &[u8], at: usize) -> u32 {
    let mut bytes = [0u8; 4];
    for (index, byte) in bytes.iter_mut().enumerate() {
        *byte = data.get(at + index).copied().unwrap_or(0);
    }
    u32::from_le_bytes(bytes)
}

fn segment(session: &mut Session, op: &[u8], rest: &[u8]) -> Result<(), String> {
    let seq_offset = word(op, 1) as i32 >> (op[5] & 31);
    let ack_offset = (word(op, 6) as i32) >> (op[10] & 31);
    let length = usize::from(u16::from_le_bytes([op[11], op[12]])) % (PAYLOAD_BYTES_MAX + 1);
    let options_bytes = usize::from(op[13] % 44);
    let flags = if op[14] & 0x80 == 0 {
        (op[14] & (ACK | FIN | 0x08)) | ACK
    } else {
        op[14] & 0x3f
    };
    let stream_offset = (session.delivered as i64 + i64::from(seq_offset)).max(0) as u64;
    let payload: Vec<u8> = (0..length as u64)
        .map(|index| content(stream_offset + index))
        .collect();
    let options = rest.get(..options_bytes.min(rest.len())).unwrap_or(&[]);
    let header = Header {
        source: session.remote(),
        destination: session.local(),
        source_port: tcpip_fuzz::SERVER_PORT,
        destination_port: session.local_port,
        seq: session.server_base.wrapping_add(stream_offset as u32),
        ack: session.client_next.wrapping_add(ack_offset as u32),
        flags,
        window: u16::from_le_bytes([op[15], op[0]]),
        options,
    };
    let packet = build(&header, &payload, op[5] & 0x40 == 0);
    session.deliver(&packet)
}

fn step(session: &mut Session, op: &[u8], rest: &[u8]) -> Result<(), String> {
    match op[0] % 8 {
        0..=3 => segment(session, op, rest),
        4 => session.advance(u64::from(u16::from_le_bytes([op[1], op[2]])) * 4),
        5 => {
            let wanted = usize::from(op[1]) * 64;
            let data = vec![0x61u8; wanted];
            let _ = session.stack.send(session.id, &data);
            session.drain()
        }
        6 => {
            if op[1] & 1 == 0 {
                let _ = session.stack.finish(session.id);
            } else if op[1] & 0x0f == 0x0f {
                let _ = session.stack.reset(session.id);
            }
            session.drain()
        }
        _ => {
            let raw = rest
                .get(..usize::from(op[1]).min(rest.len()))
                .unwrap_or(&[]);
            session.deliver(raw)
        }
    }
}

fn run(data: &[u8]) -> Result<(), String> {
    let (Some(&family), Some(base)) = (data.first(), data.get(1..5)) else {
        return Ok(());
    };
    let mut session = Session::open(family & 1 == 1, word(base, 0))?;
    let ops = data.get(5..).unwrap_or(&[]);
    // Bound: at most `OPS_MAX` operations per input.
    for index in 0..OPS_MAX {
        let (Some(op), rest) = (
            ops.get(index * 16..index * 16 + 16),
            ops.get(index * 16 + 16..).unwrap_or(&[]),
        ) else {
            break;
        };
        step(&mut session, op, rest)?;
    }
    session.advance(600_000)?;
    session.advance(600_000)
}

fuzz_target!(|data: &[u8]| {
    if let Err(failure) = run(data) {
        panic!("{failure}");
    }
});
