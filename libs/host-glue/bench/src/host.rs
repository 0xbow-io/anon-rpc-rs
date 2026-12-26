#![expect(
    unsafe_code,
    reason = "the functions have Node-API's C signatures, and the addon links to them"
)]

use core::ffi::{c_char, c_int, c_void};
use core::ptr;

type Finalize = unsafe extern "C" fn(*mut c_void, *mut c_void, *mut c_void);
type CallJs = unsafe extern "C" fn(*mut c_void, *mut c_void, *mut c_void, *mut c_void);
pub type Callback = unsafe extern "C" fn(*mut c_void, *mut c_void) -> *mut c_void;

const TEXT: [u8; 64] = *b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const FUNCTIONS_MAX: usize = 8;

static mut FUNCTIONS: [Option<(Callback, *mut c_void)>; FUNCTIONS_MAX] = [None; FUNCTIONS_MAX];
static mut REGISTERED: usize = 0;
static mut CURRENT: *mut c_void = ptr::null_mut();
static mut BUFFER: Option<(Finalize, *mut c_void)> = None;
static mut TSFN: (Option<Finalize>, *mut c_void, Option<CallJs>) = (None, ptr::null_mut(), None);

fn token() -> *mut c_void {
    ptr::without_provenance_mut(16)
}

pub fn call(at: usize) {
    // SAFETY: the bench runs on one thread, and the callbacks and their data are the addon's.
    unsafe {
        let Some((callback, data)) = FUNCTIONS[at] else {
            panic!("no function {at}");
        };
        CURRENT = data;
        assert!(!callback(token(), token()).is_null());
        if let Some((finalize, hint)) = (&raw mut BUFFER).replace(None) {
            finalize(token(), ptr::null_mut(), hint);
        }
    }
}

macro_rules! answers {
    ($($name:ident($($arg:ident: $ty:ty),*) $body:block)*) => {
        $(
            #[unsafe(no_mangle)]
            unsafe extern "C" fn $name(_env: *mut c_void $(, $arg: $ty)*) -> c_int {
                // SAFETY: the addon passes writable out-pointers, as Node-API asks.
                unsafe { $body }
                0
            }
        )*
    };
}

macro_rules! accepts {
    ($($name:ident($($arg:ident: $ty:ty),*);)*) => {
        $(
            #[unsafe(no_mangle)]
            extern "C" fn $name(_env: *mut c_void $(, $arg: $ty)*) -> c_int {
                0
            }
        )*
    };
}

answers! {
    napi_create_function(_name: *const c_char, _length: usize, callback: Option<Callback>, data: *mut c_void, result: *mut *mut c_void) {
        FUNCTIONS[REGISTERED] = callback.map(|callback| (callback, data));
        REGISTERED += 1;
        result.write(token());
    }
    napi_get_cb_info(_info: *mut c_void, argc: *mut usize, argv: *mut *mut c_void, _this: *mut *mut c_void, data: *mut *mut c_void) {
        argc.write(1);
        argv.write(token());
        data.write(CURRENT);
    }
    napi_typeof(_value: *mut c_void, result: *mut c_int) { result.write(6); }
    napi_get_undefined(result: *mut *mut c_void) { result.write(token()); }
    napi_get_boolean(_value: bool, result: *mut *mut c_void) { result.write(token()); }
    napi_get_value_bool(_value: *mut c_void, result: *mut bool) { result.write(true); }
    napi_get_value_uint32(_value: *mut c_void, result: *mut u32) { result.write(7); }
    napi_get_value_int64(_value: *mut c_void, result: *mut i64) { result.write(7); }
    napi_create_uint32(_value: u32, result: *mut *mut c_void) { result.write(token()); }
    napi_get_value_string_utf8(_value: *mut c_void, buffer: *mut c_char, _size: usize, result: *mut usize) {
        if !buffer.is_null() {
            ptr::copy_nonoverlapping(TEXT.as_ptr().cast(), buffer, TEXT.len());
        }
        result.write(TEXT.len());
    }
    napi_create_string_utf8(_text: *const c_char, _length: usize, result: *mut *mut c_void) { result.write(token()); }
    napi_create_object(result: *mut *mut c_void) { result.write(token()); }
    napi_get_named_property(_object: *mut c_void, _name: *const c_char, result: *mut *mut c_void) { result.write(token()); }
    napi_get_typedarray_info(_value: *mut c_void, kind: *mut c_int, length: *mut usize, data: *mut *mut c_void, _buffer: *mut *mut c_void, _offset: *mut usize) {
        kind.write(1);
        length.write(TEXT.len());
        data.write(TEXT.as_ptr().cast_mut().cast());
    }
    napi_create_buffer(_length: usize, _data: *mut *mut c_void, result: *mut *mut c_void) { result.write(token()); }
    napi_create_buffer_copy(_length: usize, _data: *const c_void, _copy: *mut *mut c_void, result: *mut *mut c_void) { result.write(token()); }
    napi_create_external_buffer(_length: usize, _data: *mut c_void, finalize: Option<Finalize>, hint: *mut c_void, result: *mut *mut c_void) {
        BUFFER = finalize.map(|finalize| (finalize, hint));
        result.write(token());
    }
    napi_create_external(_data: *mut c_void, _finalize: Option<Finalize>, _hint: *mut c_void, result: *mut *mut c_void) { result.write(token()); }
    napi_get_value_external(_value: *mut c_void, result: *mut *mut c_void) { result.write(ptr::null_mut()); }
    napi_check_object_type_tag(_value: *mut c_void, _tag: *const c_void, result: *mut bool) { result.write(false); }
    napi_create_error(_code: *mut c_void, _message: *mut c_void, result: *mut *mut c_void) { result.write(token()); }
    napi_is_exception_pending(result: *mut bool) { result.write(false); }
    napi_get_and_clear_last_exception(result: *mut *mut c_void) { result.write(token()); }
    napi_create_promise(deferred: *mut *mut c_void, promise: *mut *mut c_void) {
        deferred.write(token());
        promise.write(token());
    }
}

accepts! {
    napi_set_named_property(_object: *mut c_void, _name: *const c_char, _value: *mut c_void);
    napi_define_properties(_object: *mut c_void, _count: usize, _properties: *const c_void);
    napi_type_tag_object(_value: *mut c_void, _tag: *const c_void);
    napi_throw(_error: *mut c_void);
    napi_resolve_deferred(_deferred: *mut c_void, _value: *mut c_void);
    napi_reject_deferred(_deferred: *mut c_void, _value: *mut c_void);
    napi_add_env_cleanup_hook(_hook: *mut c_void, _arg: *mut c_void);
    napi_remove_env_cleanup_hook(_hook: *mut c_void, _arg: *mut c_void);
}

#[unsafe(no_mangle)]
unsafe extern "C" fn napi_create_threadsafe_function(
    _env: *mut c_void,
    _function: *mut c_void,
    _resource: *mut c_void,
    _resource_name: *mut c_void,
    _max_queue_size: usize,
    _initial_thread_count: usize,
    finalize_data: *mut c_void,
    finalize: Option<Finalize>,
    _context: *mut c_void,
    call_js: Option<CallJs>,
    result: *mut *mut c_void,
) -> c_int {
    // SAFETY: as for the functions above.
    unsafe {
        TSFN = (finalize, finalize_data, call_js);
        result.write(token());
    }
    0
}

#[unsafe(no_mangle)]
unsafe extern "C" fn napi_call_threadsafe_function(
    _function: *mut c_void,
    data: *mut c_void,
    _mode: c_int,
) -> c_int {
    // SAFETY: as above; `data` is the addon's, delivered once.
    if let (_, _, Some(call_js)) = unsafe { TSFN } {
        // SAFETY: as above.
        unsafe { call_js(token(), ptr::null_mut(), ptr::null_mut(), data) };
    }
    0
}

static mut RELEASED: bool = false;

#[unsafe(no_mangle)]
unsafe extern "C" fn napi_release_threadsafe_function(
    _function: *mut c_void,
    _mode: c_int,
) -> c_int {
    // SAFETY: as above.
    unsafe { RELEASED = true };
    0
}

pub fn turn() {
    // SAFETY: as above; the data is the addon's, finalized once.
    unsafe {
        if (&raw mut RELEASED).replace(false)
            && let (Some(finalize), data, _) = TSFN
        {
            finalize(token(), data, ptr::null_mut());
        }
    }
}

#[cfg(kani)]
mod proofs {
    use super::{
        Callback, FUNCTIONS_MAX, TEXT, c_int, c_void, call, napi_call_threadsafe_function,
        napi_create_external_buffer, napi_create_function, napi_create_threadsafe_function,
        napi_get_cb_info, napi_get_typedarray_info, napi_get_value_string_utf8,
        napi_release_threadsafe_function, ptr, token, turn,
    };

    static mut CALLED: usize = 0;
    static mut FINALIZED: usize = 0;

    unsafe extern "C" fn callback(env: *mut c_void, info: *mut c_void) -> *mut c_void {
        let (mut argc, mut argv, mut data) = (0_usize, ptr::null_mut(), ptr::null_mut());
        // SAFETY: the out-pointers are this frame's locals.
        let status = unsafe {
            napi_get_cb_info(
                env,
                info,
                &raw mut argc,
                &raw mut argv,
                ptr::null_mut(),
                &raw mut data,
            )
        };
        assert!(status == 0 && argc == 1 && argv == token());
        // SAFETY: the harness runs on one thread.
        unsafe { CALLED += data.addr() };
        token()
    }

    unsafe extern "C" fn finalize(_env: *mut c_void, _data: *mut c_void, _hint: *mut c_void) {
        // SAFETY: the harness runs on one thread.
        unsafe { FINALIZED += 1 };
    }

    unsafe extern "C" fn call_js(
        _env: *mut c_void,
        _f: *mut c_void,
        _c: *mut c_void,
        data: *mut c_void,
    ) {
        // SAFETY: the harness runs on one thread.
        unsafe { CALLED += data.addr() };
    }

    #[kani::proof]
    #[kani::unwind(10)]
    fn registered_functions_are_called_with_their_data() {
        let count: usize = kani::any();
        kani::assume(count >= 1 && count <= FUNCTIONS_MAX);
        let mut made = ptr::null_mut();
        for at in 0..count {
            let data = ptr::without_provenance_mut(at + 1);
            let some: Option<Callback> = Some(callback);
            // SAFETY: `made` is this frame's local, and the name is unused.
            let status = unsafe {
                napi_create_function(ptr::null_mut(), ptr::null(), 0, some, data, &raw mut made)
            };
            assert!(status == 0 && made == token());
        }
        let at: usize = kani::any();
        kani::assume(at < count);
        call(at);
        // SAFETY: the harness runs on one thread.
        assert!(unsafe { CALLED } == at + 1);
    }

    #[kani::proof]
    fn values_are_written_through_the_out_pointers() {
        let mut text = [0_u8; TEXT.len()];
        let mut written = 0_usize;
        let buffer = if kani::any() {
            text.as_mut_ptr().cast()
        } else {
            ptr::null_mut()
        };
        // SAFETY: `buffer` is null or holds TEXT.len() octets, and `written` is a local.
        let status = unsafe {
            napi_get_value_string_utf8(
                ptr::null_mut(),
                ptr::null_mut(),
                buffer,
                0,
                &raw mut written,
            )
        };
        assert!(status == 0 && written == TEXT.len());
        assert!(buffer.is_null() || text == TEXT);
        let (mut kind, mut length, mut data): (c_int, usize, *mut c_void) = (0, 0, ptr::null_mut());
        // SAFETY: the out-pointers are locals, and the unused ones are null.
        let status = unsafe {
            napi_get_typedarray_info(
                ptr::null_mut(),
                ptr::null_mut(),
                &raw mut kind,
                &raw mut length,
                &raw mut data,
                ptr::null_mut(),
                ptr::null_mut(),
            )
        };
        assert!(
            status == 0
                && kind == 1
                && length == TEXT.len()
                && data == TEXT.as_ptr().cast_mut().cast()
        );
    }

    #[kani::proof]
    fn an_external_buffer_is_finalized_once_after_the_call() {
        let mut made = ptr::null_mut();
        let some: Option<Callback> = Some(callback);
        // SAFETY: `made` is a local.
        unsafe {
            napi_create_function(
                ptr::null_mut(),
                ptr::null(),
                0,
                some,
                ptr::null_mut(),
                &raw mut made,
            )
        };
        // SAFETY: `made` is a local, and the buffer's data is never read.
        let status = unsafe {
            napi_create_external_buffer(
                ptr::null_mut(),
                0,
                ptr::null_mut(),
                Some(finalize),
                ptr::null_mut(),
                &raw mut made,
            )
        };
        assert!(status == 0);
        call(0);
        call(0);
        // SAFETY: the harness runs on one thread.
        assert!(unsafe { FINALIZED } == 1);
    }

    #[kani::proof]
    fn a_threadsafe_function_calls_then_finalizes_once() {
        let mut made = ptr::null_mut();
        let data = ptr::without_provenance_mut(3);
        // SAFETY: `made` is a local, and the other pointers are never read.
        let status = unsafe {
            napi_create_threadsafe_function(
                ptr::null_mut(),
                ptr::null_mut(),
                ptr::null_mut(),
                ptr::null_mut(),
                0,
                1,
                ptr::null_mut(),
                Some(finalize),
                ptr::null_mut(),
                Some(call_js),
                &raw mut made,
            )
        };
        assert!(status == 0 && made == token());
        // SAFETY: `data` is delivered to `call_js` once and never dereferenced.
        unsafe { napi_call_threadsafe_function(made, data, 0) };
        // SAFETY: the harness runs on one thread.
        assert!(unsafe { CALLED } == 3);
        turn();
        // SAFETY: as above.
        assert!(unsafe { FINALIZED } == 0);
        // SAFETY: as above.
        unsafe { napi_release_threadsafe_function(made, 0) };
        turn();
        turn();
        // SAFETY: as above.
        assert!(unsafe { FINALIZED } == 1);
    }
}
