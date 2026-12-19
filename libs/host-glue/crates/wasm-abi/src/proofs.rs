use crate::buffers::Outstanding;
use crate::handles::{self, CAPACITY, Handles, MAX_HANDLES};
use crate::{HostBytes, RandomError, fill_random};

fn untold(_arguments: core::fmt::Arguments<'_>) -> String {
    String::new()
}

pub(crate) mod glue {
    pub(crate) unsafe fn bytes_len(_held: u32) -> u32 {
        kani::any()
    }

    pub(crate) unsafe fn bytes_new(_len: u32) -> u32 {
        kani::any()
    }

    pub(crate) unsafe fn bytes_read(_held: u32, _offset: u32, ptr: *mut u8, len: usize) -> u32 {
        // SAFETY: the caller's contract, which the proof checks at every place.
        unsafe { write_any(ptr, len) };
        kani::any()
    }

    pub(crate) unsafe fn bytes_write(_held: u32, _offset: u32, ptr: *const u8, len: usize) -> u32 {
        if len > 0 {
            let at = kani::any_where(|&at: &usize| at < len);
            // SAFETY: as above.
            let _ = unsafe { ptr.add(at).read() };
        }
        kani::any()
    }

    pub(crate) unsafe fn random_fill(ptr: *mut u8, len: usize) -> u32 {
        // SAFETY: as above.
        unsafe { write_any(ptr, len) };
        kani::any()
    }

    unsafe fn write_any(ptr: *mut u8, len: usize) {
        if len > 0 {
            let at = kani::any_where(|&at: &usize| at < len);
            // SAFETY: as above.
            unsafe { ptr.add(at).write(kani::any()) };
        }
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn a_buffer_is_taken_once() {
    let mut outstanding = Outstanding::new();
    let first = outstanding.hand_out(2);
    let second = outstanding.hand_out(1);
    // SAFETY: the glue fills the buffer it was handed.
    unsafe { first.add(1).write(7) };
    let taken = outstanding.take(first.addr(), 2);
    assert!(taken.as_deref() == Some(&[0, 7]));
    assert!(outstanding.take(first.addr(), 2).is_none());
    assert!(outstanding.take(second.addr(), 1).is_some());
}

#[kani::proof]
#[kani::unwind(4)]
fn no_other_address_or_length_takes_a_buffer() {
    let mut outstanding = Outstanding::new();
    let first = outstanding.hand_out(2).addr();
    let second = outstanding.hand_out(1).addr();
    let (ptr, len): (usize, usize) = (kani::any(), kani::any());
    kani::assume((ptr, len) != (first, 2) && (ptr, len) != (second, 1));
    assert!(outstanding.take(ptr, len).is_none());
    assert!(
        outstanding
            .hand_out(kani::any_where(|&len| len > isize::MAX.unsigned_abs()))
            .is_null()
    );
}

#[kani::proof]
#[kani::stub(std::fmt::format, untold)]
fn the_glue_s_arrays_cross_inside_their_windows() {
    let mut window: [u8; 4] = kani::any();
    let len = kani::any_where(|&len: &usize| len <= window.len());
    let Ok(held) = HostBytes::new(kani::any()) else {
        return;
    };
    let _ = held.is_empty();
    let window = window.get_mut(..len).unwrap_or_default();
    let _ = held.read(kani::any(), window);
    let _ = held.write(kani::any(), window);
}

#[kani::proof]
fn entropy_fills_inside_the_buffer() {
    let mut window: [u8; 4] = kani::any();
    let len = kani::any_where(|&len: &usize| len <= window.len());
    let filled = fill_random(window.get_mut(..len).unwrap_or_default());
    assert!(matches!(
        filled,
        Ok(()) | Err(RandomError::Unsupported | RandomError::Failed)
    ));
}

#[kani::proof]
fn a_handle_gives_back_its_slot_and_generation() {
    let index = kani::any_where(|&index: &usize| index < MAX_HANDLES);
    let generation = kani::any_where(|&generation: &u32| generation < 4_096);
    let packed = handles::handle(index, generation);
    assert!(packed != 0);
    assert!(handles::unpack(packed) == Some((index, generation)));
    let other: u32 = kani::any();
    assert!(handles::unpack(other) != Some((index, generation)) || other == packed);
}

#[kani::proof]
#[kani::unwind(5)]
#[kani::stub(std::fmt::format, untold)]
fn a_table_takes_its_capacity_and_refuses_one_more() {
    let table = Handles::new("Thing");
    let mut last = None;
    for _ in 0..CAPACITY {
        last = table.insert(()).ok();
    }
    assert!(last == Some(handles::handle(CAPACITY - 1, 0)));
    assert!(table.insert(()).is_err());
}
