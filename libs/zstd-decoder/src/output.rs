use std::mem::MaybeUninit;

#[cfg(kani)]
mod proofs;

pub(crate) struct Out(Vec<u8>);

impl Out {
    pub(crate) fn new(room: usize) -> Option<Out> {
        let mut out = Vec::new();
        out.try_reserve_exact(room).ok()?;
        Some(Out(out))
    }

    pub(crate) fn room(&mut self) -> &mut [MaybeUninit<u8>] {
        self.0.spare_capacity_mut()
    }

    /// # Safety
    ///
    /// The caller wrote each of those bytes through `Out::room` before it
    /// calls this, in order, counting them in `written`: a decoder writes
    /// every byte of its output once, from the first, before the next.
    #[expect(
        unsafe_code,
        reason = "a caller's promise that it wrote the bytes set_len holds"
    )]
    pub(crate) unsafe fn hold(self, written: usize) -> Vec<u8> {
        let Out(mut out) = self;
        assert_eq!(out, [] as [u8; 0]);
        assert!(written <= out.capacity());
        #[expect(
            unsafe_code,
            reason = "set_len over bytes the decoder wrote, so that no zeroes are written first"
        )]
        // SAFETY: the caller wrote each of the first `written` bytes of the
        // capacity, as its contract states, and the capacity holds them.
        unsafe {
            out.set_len(written);
        }
        out
    }
}

pub(crate) fn resize(held: &mut Vec<MaybeUninit<u8>>, len: usize) {
    if held.capacity() < len {
        *held = Vec::new();
        held.reserve_exact(len);
    }
    held.resize(len, MaybeUninit::uninit());
}
