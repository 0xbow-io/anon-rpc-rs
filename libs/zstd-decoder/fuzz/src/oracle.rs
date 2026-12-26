use zstd::bulk::Decompressor;
use zstd::zstd_safe::{DParameter, find_frame_compressed_size};

use crate::CAPACITY;

const TOO_SMALL: &str = "Destination buffer is too small";
const SKIPPABLE_MAGIC: u32 = 0x184d_2a50;

pub(crate) enum Verdict {
    Decodes { bytes: Vec<u8>, frame_len: usize },
    Skippable,
    Refuses { too_small: bool },
}

pub struct Oracle(Decompressor<'static>);

impl Oracle {
    pub fn new() -> Self {
        let mut decompressor = Decompressor::new().expect("a libzstd decompressor");
        decompressor
            .set_parameter(DParameter::ForceIgnoreChecksum(true))
            .expect("libzstd ignores checksums when told");
        Self(decompressor)
    }

    pub(crate) fn decode(&mut self, input: &[u8]) -> Verdict {
        let Ok(frame_len) = find_frame_compressed_size(input) else {
            return Verdict::Refuses { too_small: false };
        };
        let frame = &input[..frame_len];
        if frame
            .first_chunk::<4>()
            .is_some_and(|magic| u32::from_le_bytes(*magic) & !0xf == SKIPPABLE_MAGIC)
        {
            return Verdict::Skippable;
        }
        #[expect(clippy::disallowed_methods, reason = "`CAPACITY` names the maximum")]
        let mut bytes = Vec::with_capacity(CAPACITY);
        match self.0.decompress_to_buffer(frame, &mut bytes) {
            Ok(_) => Verdict::Decodes { bytes, frame_len },
            Err(error) => Verdict::Refuses {
                too_small: error.to_string().contains(TOO_SMALL),
            },
        }
    }
}

impl Default for Oracle {
    fn default() -> Self {
        Self::new()
    }
}
