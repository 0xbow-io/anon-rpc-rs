use ct_wipe::{Plain, Wipe};

use crate::element::{Fe, FieldParams};

impl<const N: usize, F: FieldParams<N>> Default for Fe<N, F> {
    fn default() -> Self {
        Self::ZERO
    }
}

impl<const N: usize, F: FieldParams<N>> Plain for Fe<N, F> {}

impl<const N: usize, F: FieldParams<N>> Fe<N, F> {
    pub fn wipe(&mut self) {
        Wipe::wipe(self);
        assert!(self.is_zero().to_bool(), "a wiped field element is zero");
    }
}
