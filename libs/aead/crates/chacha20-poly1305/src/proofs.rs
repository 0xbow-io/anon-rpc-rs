use crate::chacha20::{self, BLOCK_BYTES, BLOCKS};

#[kani::proof]
fn fits_is_the_counter_range() {
    let counter: u32 = kani::any();
    let len: usize = kani::any();
    let blocks = (len as u128).div_ceil(BLOCK_BYTES as u128);
    let within = u128::from(counter) + blocks <= u128::from(BLOCKS);
    assert_eq!(chacha20::fits(counter, len), within);
    if within && blocks > 0 {
        assert!(u128::from(counter) + blocks - 1 <= u128::from(u32::MAX));
    }
    kani::cover!(within && u128::from(counter) + blocks == u128::from(BLOCKS));
}

#[cfg(all(target_arch = "aarch64", target_feature = "neon"))]
#[kani::proof]
fn a_row_fits_exactly_inside_its_slice() {
    let len: usize = kani::any();
    let at: usize = kani::any();
    let fits = at as u128 + 16 <= len as u128;
    assert_eq!(chacha20::holds_row(len, at), fits);
    kani::cover!(fits);
    kani::cover!(!fits && at > usize::MAX - 16);
}

#[kani::proof]
fn chacha_p_max_is_the_counter_limit() {
    let len: usize = kani::any();
    assert_eq!(
        crate::chacha20poly1305::check_length(len).is_ok(),
        chacha20::fits(1, len)
    );
}
