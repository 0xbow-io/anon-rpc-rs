use super::hash::{LTHASH_BYTES, blake3_32, blake3_xof_lanes};

pub const LTHASH_LANES: usize = LTHASH_BYTES / 2;

#[derive(Clone, PartialEq, Eq)]
pub struct LtHash16 {
    lanes: [u16; LTHASH_LANES],
}

impl core::fmt::Debug for LtHash16 {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("LtHash16")
            .field("digest", &self.digest())
            .finish()
    }
}

impl Default for LtHash16 {
    fn default() -> Self {
        Self::new()
    }
}

impl LtHash16 {
    pub const fn new() -> Self {
        Self {
            lanes: [0; LTHASH_LANES],
        }
    }

    pub fn from_bytes(bytes: &[u8; LTHASH_BYTES]) -> Self {
        let mut lanes = [0u16; LTHASH_LANES];
        let mut index = 0;
        // Bound: one turn per lane, LTHASH_LANES in all.
        while index < LTHASH_LANES {
            if let (Some(lane), Some(low), Some(high)) = (
                lanes.get_mut(index),
                bytes.get(2 * index),
                bytes.get(2 * index + 1),
            ) {
                *lane = u16::from_le_bytes([*low, *high]);
            }
            index += 1;
        }
        Self { lanes }
    }

    pub fn to_bytes(&self) -> [u8; LTHASH_BYTES] {
        let mut bytes = [0u8; LTHASH_BYTES];
        let mut index = 0;
        // Bound: one turn per lane, LTHASH_LANES in all.
        while index < LTHASH_LANES {
            let lane = match self.lanes.get(index) {
                Some(&lane) => lane,
                None => 0,
            };
            let [low, high] = lane.to_le_bytes();
            if let Some(slot) = bytes.get_mut(2 * index) {
                *slot = low;
            }
            if let Some(slot) = bytes.get_mut(2 * index + 1) {
                *slot = high;
            }
            index += 1;
        }
        bytes
    }

    pub fn add(&mut self, element: &[u8], scratch: &mut [u8; LTHASH_BYTES]) {
        blake3_xof_lanes(element, scratch);
        self.add_expanded(scratch);
    }

    pub fn add_expanded(&mut self, expanded: &[u8; LTHASH_BYTES]) {
        let mut index = 0;
        // Bound: one turn per lane, LTHASH_LANES in all.
        while index < LTHASH_LANES {
            if let (Some(lane), Some(low), Some(high)) = (
                self.lanes.get_mut(index),
                expanded.get(2 * index),
                expanded.get(2 * index + 1),
            ) {
                *lane = lane.wrapping_add(u16::from_le_bytes([*low, *high]));
            }
            index += 1;
        }
    }

    pub fn digest(&self) -> [u8; 32] {
        blake3_32(&self.to_bytes())
    }
}
