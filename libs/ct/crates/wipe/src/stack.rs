use crate::wipe::Wipe;

#[inline(never)]
pub fn wipe_stack<const OCTETS: usize>() {
    let mut frames = [0u8; OCTETS];
    frames.wipe();
}
