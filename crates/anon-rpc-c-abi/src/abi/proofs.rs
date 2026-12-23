use std::panic::{UnwindSafe, catch_unwind};
use std::{mem, ptr, thread};

use super::{
    ANON_RPC_STATUS_INVALID_HANDLE, ANON_RPC_STATUS_OK, ANON_RPC_STATUS_UNSUPPORTED, AnonRpcBuffer,
    anon_rpc_buffer_free, anon_rpc_worker_direct, export, input, output, put, slots,
};
use crate::error::Failure;

const LEN_MAX: usize = 8;

fn catch_unwind_model<F: FnOnce() -> R + UnwindSafe, R>(body: F) -> thread::Result<R> {
    Ok(body())
}

#[kani::proof]
fn put_writes_only_through_a_pointer_it_was_given() {
    let (mut slot, value, given): (u64, u64, bool) = (kani::any(), kani::any(), kani::any());
    let before = slot;
    let out = if given {
        ptr::from_mut(&mut slot)
    } else {
        ptr::null_mut()
    };
    // SAFETY: `out` is null or points at `slot`, which is live and writable.
    unsafe { put(out, value) };
    assert!(slot == if given { value } else { before });
}

#[kani::proof]
#[kani::unwind(10)]
fn output_refuses_a_null_pointer_and_writes_a_given_one() {
    let (mut slot, value, given): (u64, u64, bool) = (kani::any(), kani::any(), kani::any());
    let before = slot;
    let out = if given {
        ptr::from_mut(&mut slot)
    } else {
        ptr::null_mut()
    };
    // SAFETY: `out` is null or points at `slot`, which is live and writable.
    let written = unsafe { output(out, value) };
    assert!(written.is_ok() == given);
    mem::forget(written);
    assert!(slot == if given { value } else { before });
}

#[kani::proof]
#[kani::unwind(10)]
fn input_reads_only_the_bytes_it_was_given() {
    let (bytes, len, given): ([u8; LEN_MAX], usize, bool) = (kani::any(), kani::any(), kani::any());
    kani::assume(len <= LEN_MAX);
    let data = if given { bytes.as_ptr() } else { ptr::null() };
    // SAFETY: `data` is null or points at `bytes`, which holds at least `len` bytes and outlives
    // the slice.
    match unsafe { input(data, len) } {
        Ok(read) => {
            assert!(given || len == 0);
            assert!(read.len() == len);
            assert!(len == 0 || read == &bytes[..len]);
        }
        Err(failure) => {
            assert!(!given && len > 0);
            mem::forget(failure);
        }
    }
}

#[kani::proof]
#[kani::unwind(10)]
fn slots_write_only_the_values_they_were_given() {
    let (mut values, len, given, at, value): ([u64; LEN_MAX], usize, bool, usize, u64) = (
        kani::any(),
        kani::any(),
        kani::any(),
        kani::any(),
        kani::any(),
    );
    kani::assume(len <= LEN_MAX && at < LEN_MAX);
    let before = values;
    let data = if given {
        values.as_mut_ptr()
    } else {
        ptr::null_mut()
    };
    // SAFETY: `data` is null or points at `values`, which holds at least `len` values, outlives
    // the slice and is touched only through it until the slice's last use.
    match unsafe { slots(data, len) } {
        Ok(written) => {
            assert!(given && len > 0);
            assert!(written.len() == len);
            if let Some(slot) = written.get_mut(at) {
                *slot = value;
            }
        }
        Err(failure) => {
            assert!(!given || len == 0);
            mem::forget(failure);
        }
    }
    for i in 0..LEN_MAX {
        let wrote = given && len > 0 && i == at && at < len;
        assert!(values[i] == if wrote { value } else { before[i] });
    }
}

#[kani::proof]
#[kani::unwind(10)]
#[kani::stub(catch_unwind, catch_unwind_model)]
fn a_buffer_holds_its_bytes_and_frees_once() {
    let (bytes, len, at): ([u8; LEN_MAX], usize, usize) = (kani::any(), kani::any(), kani::any());
    kani::assume(len <= LEN_MAX && at < LEN_MAX);
    let buffer = AnonRpcBuffer::new(bytes[..len].to_vec());
    assert!(buffer.len == len && buffer.ptr.is_null() == (len == 0));
    if at < len {
        // SAFETY: `at` is below the length of the boxed slice at `buffer.ptr`.
        let slot = unsafe { buffer.ptr.add(at) };
        // SAFETY: `slot` lies inside the live boxed slice.
        assert!(unsafe { slot.read() } == bytes[at]);
    }
    // SAFETY: `buffer` came from `AnonRpcBuffer::new` and is freed once, here.
    unsafe { anon_rpc_buffer_free(buffer) };
    kani::cover!(len == 0);
    kani::cover!(len == LEN_MAX);
}

fn export_and_check(fails: bool) {
    let given: bool = kani::any();
    let mut slot = AnonRpcBuffer {
        ptr: ptr::NonNull::dangling().as_ptr(),
        len: kani::any(),
    };
    let out = if given {
        ptr::from_mut(&mut slot)
    } else {
        ptr::null_mut()
    };
    // SAFETY: `out` is null or points at `slot`, which is live and writable.
    let status = unsafe {
        export(out, || {
            if fails {
                Err(Failure::InvalidHandle)
            } else {
                Ok(())
            }
        })
    };
    let expected = if fails {
        ANON_RPC_STATUS_INVALID_HANDLE
    } else {
        ANON_RPC_STATUS_OK
    };
    assert!(status == expected);
    assert!(!given || (slot.ptr.is_null() && slot.len == 0));
}

#[kani::proof]
#[kani::unwind(10)]
#[kani::stub(catch_unwind, catch_unwind_model)]
fn an_export_that_succeeds_empties_its_output() {
    export_and_check(false);
}

#[kani::proof]
#[kani::unwind(10)]
#[kani::stub(catch_unwind, catch_unwind_model)]
fn an_export_with_an_invalid_handle_empties_its_output() {
    export_and_check(true);
}

fn direct_model() -> anon_rpc::AnonRpcWorker {
    panic!("the direct constructor started a worker")
}

#[kani::proof]
#[kani::unwind(64)]
#[kani::stub(catch_unwind, catch_unwind_model)]
#[kani::stub(anon_rpc::AnonRpcWorker::direct_for_tests, direct_model)]
fn the_direct_constructor_refuses_a_null_worker_pointer_and_starts_nothing() {
    // SAFETY: `require` refuses the null `out_worker` before any write, and `out_error` may be null.
    let status = unsafe { anon_rpc_worker_direct(ptr::null_mut(), ptr::null_mut()) };
    assert!(status == ANON_RPC_STATUS_UNSUPPORTED);
}
