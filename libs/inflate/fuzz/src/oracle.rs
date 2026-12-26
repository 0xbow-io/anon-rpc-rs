use std::fmt::Write;

use flate2::{Decompress, FlushDecompress, Status};
use inflate_decoder::Wrapper;

const GROW_BYTES: usize = 64 << 10;
const PASSES_MAX: usize = 1 << 16;

pub fn decompressor(wrapper: Wrapper) -> Decompress {
    match wrapper {
        Wrapper::Zlib => Decompress::new(true),
        Wrapper::Gzip => Decompress::new_gzip(15),
    }
}

pub fn fault_name(error: &flate2::DecompressError) -> String {
    if error.needs_dictionary().is_some() {
        return "Dictionary".to_owned();
    }
    let message = error.message().unwrap_or("Zlib error");
    inflate_decoder::Error::ALL
        .iter()
        .find(|fault| fault.message() == message)
        .map_or_else(
            || format!("unknown zlib message {message:?}"),
            |fault| format!("{fault:?}"),
        )
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Decoded { out: Vec<u8>, rest: usize },
    Refused(String),
}

impl Verdict {
    pub fn of(result: Result<(Vec<u8>, &[u8]), inflate_decoder::Error>) -> Verdict {
        match result {
            Ok((out, rest)) => Verdict::Decoded {
                out,
                rest: rest.len(),
            },
            Err(fault) => Verdict::Refused(format!("{fault:?}")),
        }
    }

    pub fn bytes(&self) -> Vec<u8> {
        match self {
            Verdict::Decoded { out, rest } => {
                [&[0][..], &(*rest as u64).to_le_bytes(), out].concat()
            }
            Verdict::Refused(name) => [&[1][..], name.as_bytes()].concat(),
        }
    }

    pub fn line(&self) -> String {
        match self {
            Verdict::Decoded { out, rest } => {
                let hex: String = out.iter().fold(String::new(), |mut hex, byte| {
                    write!(hex, "{byte:02x}").expect("a string takes any text");
                    hex
                });
                format!("ok {} {rest}", if hex.is_empty() { "-" } else { &hex })
            }
            Verdict::Refused(name) => format!("err {name}"),
        }
    }
}

pub fn one_shot(wrapper: Wrapper, stream: &[u8], cap_bytes: Option<usize>) -> Verdict {
    let mut decoder = decompressor(wrapper);
    let mut out = Vec::new();
    let room_max = cap_bytes.map_or(usize::MAX, |cap| cap + 1);
    for _ in 0..PASSES_MAX {
        let mut room = vec![0u8; (room_max - out.len()).min(GROW_BYTES)];
        let taken = usize::try_from(decoder.total_in()).expect("taken");
        let given = decoder.total_out();
        let status = decoder.decompress(&stream[taken..], &mut room, FlushDecompress::None);
        let now = usize::try_from(decoder.total_in()).expect("taken");
        let written = usize::try_from(decoder.total_out() - given).expect("written");
        out.extend_from_slice(&room[..written]);
        match status {
            Err(error) => return Verdict::Refused(fault_name(&error)),
            _ if cap_bytes.is_some_and(|cap| out.len() > cap) => {
                return Verdict::Refused("OutputCap".to_owned());
            }
            Ok(Status::StreamEnd) => {
                return Verdict::Decoded {
                    out,
                    rest: stream.len() - now,
                };
            }
            Ok(_) if now == taken && written == 0 => {
                return Verdict::Refused("Truncated".to_owned());
            }
            Ok(_) => {}
        }
    }
    panic!("zlib-rs made no verdict within {PASSES_MAX} passes");
}
