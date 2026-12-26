use ct_wipe::{Plain, Wipe};

use crate::{EdwardsPoint, FieldElement};

impl Default for EdwardsPoint {
    fn default() -> Self {
        Self::IDENTITY
    }
}

impl Plain for EdwardsPoint {}

impl EdwardsPoint {
    pub fn wipe(&mut self) {
        Wipe::wipe(self);
    }
}

impl Default for FieldElement {
    fn default() -> Self {
        Self::ZERO
    }
}

impl Plain for FieldElement {}

impl FieldElement {
    pub fn wipe(&mut self) {
        Wipe::wipe(self);
    }
}
