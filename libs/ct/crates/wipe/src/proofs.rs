use crate::Wipe;

#[kani::proof]
fn arrays_of_every_width_are_zero() {
    let mut octets: [u8; 37] = kani::any();
    octets.wipe();
    assert!(octets.iter().all(|&b| b == 0));
    let mut halves: [u16; 9] = kani::any();
    halves.wipe();
    assert!(halves.iter().all(|&h| h == 0));
    let mut words: [u32; 5] = kani::any();
    words.wipe();
    assert!(words.iter().all(|&w| w == 0));
    let mut doubles: [u64; 3] = kani::any();
    doubles.wipe();
    assert!(doubles.iter().all(|&d| d == 0));
    let mut wide: [u128; 2] = kani::any();
    wide.wipe();
    assert!(wide.iter().all(|&w| w == 0));
    let mut rows: [[u8; 5]; 3] = kani::any();
    rows.wipe();
    assert!(rows.as_flattened().iter().all(|&b| b == 0));
}

#[kani::proof]
#[kani::unwind(26)]
fn a_slice_of_any_length_is_zero() {
    let mut octets: [u8; 24] = kani::any();
    let before = octets;
    let len: usize = kani::any();
    kani::assume(len <= octets.len());
    octets[..len].wipe();
    assert!(octets[..len].iter().all(|&b| b == 0));
    assert!(octets[len..] == before[len..]);
    kani::cover!(len == 0);
    kani::cover!(len == 16);
    kani::cover!(len == 24);
}

#[kani::proof]
#[kani::unwind(10)]
fn a_str_wipes_to_valid_utf8() {
    let mut text = [b'a'; 8];
    let len: usize = kani::any();
    kani::assume(len <= text.len());
    let s = core::str::from_utf8_mut(&mut text[..len]).expect("ASCII is UTF-8");
    s.wipe();
    assert!(s.bytes().all(|b| b == 0));
    assert!(core::str::from_utf8(&text[..len]).is_ok());
}

#[cfg(feature = "alloc")]
#[kani::proof]
#[kani::unwind(10)]
fn a_vector_and_its_spare_capacity_are_zero() {
    const CAPACITY: usize = 8;
    let len: usize = kani::any();
    kani::assume(len <= CAPACITY);
    let mut v: alloc::vec::Vec<u8> = alloc::vec::Vec::with_capacity(CAPACITY);
    for _ in 0..len {
        v.push(kani::any());
    }
    let before = v.capacity();
    v.wipe();
    assert!(v.is_empty());
    assert_eq!(v.capacity(), before);
    for slot in v.spare_capacity_mut() {
        #[expect(unsafe_code, reason = "reading memory the wipe initialized")]
        // SAFETY: the wipe wrote a zero to every octet of the spare capacity.
        let octet = unsafe { slot.assume_init() };
        assert_eq!(octet, 0);
    }
}

#[cfg(feature = "alloc")]
#[kani::proof]
#[kani::unwind(18)]
fn a_vector_of_words_and_its_spare_capacity_are_zero() {
    const CAPACITY: usize = 4;
    let len: usize = kani::any();
    kani::assume(len <= CAPACITY);
    let mut v: alloc::vec::Vec<u32> = alloc::vec::Vec::with_capacity(CAPACITY);
    for _ in 0..len {
        v.push(kani::any());
    }
    let before = v.capacity();
    v.wipe();
    assert!(v.is_empty());
    assert_eq!(v.capacity(), before);
    for slot in v.spare_capacity_mut() {
        #[expect(unsafe_code, reason = "reading memory the wipe initialized")]
        // SAFETY: the wipe wrote a zero to every octet of the spare capacity.
        let word = unsafe { slot.assume_init() };
        assert_eq!(word, 0);
    }
}

#[cfg(feature = "alloc")]
#[kani::proof]
#[kani::unwind(10)]
fn a_string_and_its_spare_capacity_are_zero() {
    const CAPACITY: usize = 8;
    let len: usize = kani::any();
    kani::assume(len <= CAPACITY);
    let mut text = alloc::string::String::with_capacity(CAPACITY);
    for _ in 0..len {
        text.push('a');
    }
    text.wipe();
    assert!(text.is_empty());
    let mut octets = text.into_bytes();
    assert!(octets.is_empty());
    for slot in octets.spare_capacity_mut() {
        #[expect(unsafe_code, reason = "reading memory the wipe initialized")]
        // SAFETY: the wipe wrote a zero to every octet of the spare capacity.
        let octet = unsafe { slot.assume_init() };
        assert_eq!(octet, 0);
    }
}

#[kani::proof]
fn an_option_is_none() {
    let mut value: Option<[u8; 4]> = kani::any();
    value.wipe();
    assert!(value.is_none());
}
