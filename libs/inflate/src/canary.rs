#[cfg(feature = "fuzz")]
pub const NONE: u8 = 0;
pub const PAIRS_KEPT: u8 = 1;

#[cfg(feature = "fuzz")]
#[expect(
    clippy::disallowed_types,
    reason = "a plant reaches every decode of a fuzz build"
)]
static PLANTED: core::sync::atomic::AtomicU8 = core::sync::atomic::AtomicU8::new(NONE);

#[cfg(feature = "fuzz")]
pub fn plant(bug: u8) {
    PLANTED.store(bug, core::sync::atomic::Ordering::Relaxed);
}

#[cfg(feature = "fuzz")]
pub(crate) fn planted(bug: u8) -> bool {
    PLANTED.load(core::sync::atomic::Ordering::Relaxed) == bug
}

#[cfg(not(feature = "fuzz"))]
pub(crate) const fn planted(_bug: u8) -> bool {
    false
}
