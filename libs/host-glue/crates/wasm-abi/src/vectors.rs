use ct_wipe::Secret;

use crate::{
    IntoResult, STATUS_OK, STATUS_THROWN, Thrown, finish, take_bytes, take_string, wasm_abi_alloc,
    wasm_abi_free, wasm_abi_result_len, wasm_abi_result_ptr, wasm_abi_result_release,
};

fn result() -> Vec<u8> {
    let ptr = wasm_abi_result_ptr();
    let len = wasm_abi_result_len();
    let bytes = std::ptr::slice_from_raw_parts(ptr, len);
    // SAFETY: the pointer and length are this thread's result, which nothing changes until the
    // release below.
    let copy = unsafe { (*bytes).to_vec() };
    wasm_abi_result_release();
    copy
}

#[test]
fn thrown_errors_encode_code_nul_message() {
    let cases = [
        (
            Thrown::new("invalid_request", "bad"),
            ("invalid_request", "bad"),
            &b"invalid_request\0bad"[..],
        ),
        (Thrown::numbered(4, "graph"), ("4", "graph"), b"4\0graph"),
        (Thrown::plain("freed"), ("", "freed"), b"\0freed"),
        (Thrown::new("a\0b", "m\0n"), ("a\0b", "m\0n"), b"a\0m\0n"),
    ];
    for (thrown, parts, bytes) in cases {
        assert_eq!((thrown.code(), thrown.message()), parts, "{thrown:?}");
        assert_eq!(thrown.encode(), bytes, "{thrown:?}");
        assert_eq!(finish(|| Err::<(), _>(thrown.clone())), STATUS_THROWN);
        assert_eq!(result(), bytes);
    }
}

#[test]
fn answers_encode_as_the_glue_reads_them() {
    assert_eq!(finish(|| Ok(())), STATUS_OK);
    assert_eq!(result(), b"");
    assert_eq!(finish(|| Ok(true)), STATUS_OK);
    assert_eq!(result(), [1]);
    assert_eq!(false.into_result(), [0]);
    assert_eq!(finish(|| Ok(0x0102_0304_u32)), STATUS_OK);
    assert_eq!(result(), [4, 3, 2, 1]);
    assert_eq!(finish(|| Ok("é".to_owned())), STATUS_OK);
    assert_eq!(result(), [0xc3, 0xa9]);
    assert_eq!(Secret::new(vec![7, 8]).into_result(), [7, 8]);
}

#[test]
fn buffers_are_taken_once_and_only_as_allocated() {
    let len = 5;
    let ptr = wasm_abi_alloc(len) as usize;
    assert!(take_bytes(ptr, len + 1).is_err());
    assert_eq!(take_bytes(ptr, len), Ok(vec![0; len]));
    assert!(take_bytes(ptr, len).is_err());

    let ptr = wasm_abi_alloc(2) as usize;
    wasm_abi_free(ptr, 2);
    assert!(take_bytes(ptr, 2).is_err());

    let ptr = wasm_abi_alloc(1);
    // SAFETY: the buffer is one byte, from `wasm_abi_alloc`, and not taken yet.
    unsafe {
        *ptr = 0xff;
    }
    assert!(take_string(ptr as usize, 1).is_err());
}
