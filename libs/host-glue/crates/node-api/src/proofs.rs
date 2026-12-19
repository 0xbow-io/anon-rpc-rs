#![expect(
    clippy::expect_used,
    clippy::panic,
    reason = "a proof fails by panicking"
)]

use core::ffi::c_void;
use core::ptr;
use std::cell::Cell;

use crate::sys::{self, RawEnv, RawValue};
use crate::{
    Args, Buffer, Deferred, Env, External, FromJs, JsResult, MAX_ARGS, Method, Name, Object,
    Promise, SETTLE_RESOURCE, Tagged, Thrown, ToJs, Value, deferred_named, dispatch, register,
};

pub(crate) mod lock {
    use std::cell::{RefCell, RefMut};

    use crate::Slot;

    pub(crate) struct Shared(RefCell<Slot>);

    // SAFETY: a proof runs on one thread.
    unsafe impl Sync for Shared {}

    impl Shared {
        pub(crate) fn new(slot: Slot) -> Self {
            Self(RefCell::new(slot))
        }
    }

    pub(crate) fn lock(shared: &Shared) -> RefMut<'_, Slot> {
        shared.0.borrow_mut()
    }
}

pub(crate) mod host {
    use core::ffi::{c_char, c_void};
    use core::ptr;

    use super::super::sys::{
        CLOSING, CallJs, Callback, CleanupHook, EXTERNAL, Finalize, GENERIC_FAILURE, OK,
        PropertyDescriptor, RawCallbackInfo, RawDeferred, RawEnv, RawTsfn, RawValue, Status,
        TSFN_ABORT, TsfnMode, TypeTag, TypedArrayType, ValueType,
    };

    pub const LENGTH: usize = 3;

    pub struct State {
        pub status: Option<Status>,
        pub fails_in: Option<usize>,
        pub array: [u8; LENGTH],
        pub length: usize,
        pub held: Option<(Finalize, *mut c_void, *mut c_void)>,
        pub data: *mut c_void,
        pub settled: usize,
        pub tsfn: Option<(Finalize, *mut c_void, CallJs)>,
        pub queued: Option<*mut c_void>,
        pub closing: bool,
        pub hook: Option<(CleanupHook, *mut c_void)>,
        pub misused: bool,
    }

    pub static mut STATE: State = State {
        status: None,
        fails_in: None,
        array: [0; LENGTH],
        length: 0,
        held: None,
        data: ptr::null_mut(),
        settled: 0,
        tsfn: None,
        queued: None,
        closing: false,
        hook: None,
        misused: false,
    };

    pub fn state() -> &'static mut State {
        // SAFETY: a proof runs on one thread, and no function here keeps the reference.
        unsafe { &mut *(&raw mut STATE) }
    }

    fn status() -> Status {
        if let Some(left) = state().fails_in {
            state().fails_in = left.checked_sub(1);
            return if left == 0 { GENERIC_FAILURE } else { OK };
        }
        state().status.unwrap_or_else(kani::any)
    }

    pub fn value() -> RawValue {
        ptr::without_provenance_mut(8)
    }

    unsafe fn answer<T>(out: *mut T, answer: T) -> Status {
        let status = status();
        if status == OK {
            // SAFETY: the crate's out-pointers are writable, which the proof checks.
            unsafe { out.write(answer) };
        }
        status
    }

    unsafe fn read_name(name: *const c_char) {
        // SAFETY: the names are NUL-terminated, which the proof checks for the first byte.
        let _ = unsafe { name.read() };
    }

    unsafe fn read_any(data: *const u8, length: usize) {
        if length > 0 {
            let at = kani::any_where(|&at: &usize| at < length);
            // SAFETY: the crate names `length` readable bytes, which the proof checks.
            let _ = unsafe { data.add(at).read() };
        }
    }

    pub unsafe fn napi_create_function(
        _env: RawEnv,
        name: *const c_char,
        length: usize,
        _callback: Option<Callback>,
        data: *mut c_void,
        result: *mut RawValue,
    ) -> Status {
        // SAFETY: as each helper says.
        unsafe {
            read_any(name.cast(), length);
            state().data = data;
            answer(result, value())
        }
    }

    pub unsafe fn napi_get_cb_info(
        _env: RawEnv,
        _info: RawCallbackInfo,
        argc: *mut usize,
        argv: *mut RawValue,
        _this: *mut RawValue,
        data: *mut *mut c_void,
    ) -> Status {
        // SAFETY: as above; Node-API fills as many arguments as it is told there is room for.
        unsafe {
            let room = argc.read();
            let at = kani::any_where(|&at: &usize| at < room);
            argv.add(at).write(value());
            argc.write(kani::any());
            answer(data, state().data)
        }
    }

    pub unsafe fn napi_typeof(_env: RawEnv, _value: RawValue, result: *mut ValueType) -> Status {
        // SAFETY: as above.
        unsafe {
            let kind = if state().data.is_null() {
                kani::any()
            } else {
                EXTERNAL
            };
            answer(result, kind)
        }
    }

    macro_rules! simple {
        ($($name:ident($($arg:ident: $ty:ty),*) -> $out:ty = $answer:expr;)*) => {
            $(pub unsafe fn $name(_env: RawEnv $(, $arg: $ty)*, result: *mut $out) -> Status {
                // SAFETY: as above.
                unsafe { answer(result, $answer) }
            })*
        };
    }

    simple! {
        napi_get_undefined() -> RawValue = value();
        napi_get_boolean(_value: bool) -> RawValue = value();
        napi_get_value_bool(_value: RawValue) -> bool = kani::any();
        napi_get_value_uint32(_value: RawValue) -> u32 = kani::any();
        napi_get_value_int64(_value: RawValue) -> i64 = kani::any();
        napi_create_uint32(_value: u32) -> RawValue = value();
        napi_create_object() -> RawValue = value();
        napi_get_value_external(_value: RawValue) -> *mut c_void = state().data;
        napi_create_error(_code: RawValue, _message: RawValue) -> RawValue = value();
        napi_is_exception_pending() -> bool = kani::any();
        napi_get_and_clear_last_exception() -> RawValue = value();
    }

    pub unsafe fn napi_get_value_string_utf8(
        _env: RawEnv,
        _value: RawValue,
        buffer: *mut c_char,
        size: usize,
        result: *mut usize,
    ) -> Status {
        // SAFETY: as above; Node-API writes at most `size` bytes. It may lie about how many.
        unsafe {
            if buffer.is_null() {
                return answer(result, state().length);
            }
            let at = kani::any_where(|&at: &usize| at < size);
            buffer.add(at).write(kani::any());
            answer(result, kani::any())
        }
    }

    pub unsafe fn napi_create_string_utf8(
        _env: RawEnv,
        text: *const c_char,
        length: usize,
        result: *mut RawValue,
    ) -> Status {
        // SAFETY: as above.
        unsafe {
            read_any(text.cast(), length);
            answer(result, value())
        }
    }

    pub unsafe fn napi_set_named_property(
        _env: RawEnv,
        _object: RawValue,
        name: *const c_char,
        _value: RawValue,
    ) -> Status {
        // SAFETY: as above.
        unsafe { read_name(name) };
        status()
    }

    pub unsafe fn napi_define_properties(
        _env: RawEnv,
        _object: RawValue,
        count: usize,
        properties: *const PropertyDescriptor,
    ) -> Status {
        let at = kani::any_where(|&at: &usize| at < count);
        // SAFETY: as above.
        unsafe { read_name((*properties.add(at)).utf8name) };
        status()
    }

    pub unsafe fn napi_get_named_property(
        _env: RawEnv,
        _object: RawValue,
        name: *const c_char,
        result: *mut RawValue,
    ) -> Status {
        // SAFETY: as above.
        unsafe {
            read_name(name);
            answer(result, value())
        }
    }

    pub unsafe fn napi_get_typedarray_info(
        _env: RawEnv,
        _value: RawValue,
        kind: *mut TypedArrayType,
        length: *mut usize,
        data: *mut *mut c_void,
        buffer: *mut RawValue,
        offset: *mut usize,
    ) -> Status {
        let state = state();
        // SAFETY: as above. A null view can have any length.
        unsafe {
            kind.write(kani::any());
            if kani::any() {
                length.write(kani::any());
                data.write(ptr::null_mut());
            } else {
                length.write(state.length);
                data.write((&raw mut state.array).cast());
            }
            buffer.write(value());
            offset.write(kani::any());
        }
        status()
    }

    pub unsafe fn napi_create_buffer(
        _env: RawEnv,
        _length: usize,
        _data: *mut *mut c_void,
        result: *mut RawValue,
    ) -> Status {
        // SAFETY: as above.
        unsafe { answer(result, value()) }
    }

    pub unsafe fn napi_create_buffer_copy(
        _env: RawEnv,
        length: usize,
        data: *const c_void,
        _copy: *mut *mut c_void,
        result: *mut RawValue,
    ) -> Status {
        // SAFETY: as above.
        unsafe {
            read_any(data.cast(), length);
            answer(result, value())
        }
    }

    pub unsafe fn napi_create_external_buffer(
        _env: RawEnv,
        length: usize,
        data: *mut c_void,
        finalize: Option<Finalize>,
        hint: *mut c_void,
        result: *mut RawValue,
    ) -> Status {
        // SAFETY: as above.
        unsafe {
            read_any(data.cast(), length);
            let status = answer(result, value());
            if status == OK {
                state().length = length;
                state().held = finalize.map(|finalize| (finalize, data, hint));
            }
            status
        }
    }

    pub unsafe fn napi_create_external(
        _env: RawEnv,
        data: *mut c_void,
        finalize: Option<Finalize>,
        hint: *mut c_void,
        result: *mut RawValue,
    ) -> Status {
        // SAFETY: as above.
        let status = unsafe { answer(result, value()) };
        if status == OK {
            state().data = data;
            state().held = finalize.map(|finalize| (finalize, data, hint));
        }
        status
    }

    pub unsafe fn napi_type_tag_object(
        _env: RawEnv,
        _value: RawValue,
        tag: *const TypeTag,
    ) -> Status {
        // SAFETY: as above.
        let _ = unsafe { (*tag).lower };
        status()
    }

    pub unsafe fn napi_check_object_type_tag(
        _env: RawEnv,
        _value: RawValue,
        tag: *const TypeTag,
        result: *mut bool,
    ) -> Status {
        // SAFETY: as above.
        unsafe {
            let _ = (*tag).upper;
            answer(result, kani::any())
        }
    }

    pub unsafe fn napi_throw(_env: RawEnv, _error: RawValue) -> Status {
        status()
    }

    pub unsafe fn napi_create_promise(
        _env: RawEnv,
        deferred: *mut RawDeferred,
        promise: *mut RawValue,
    ) -> Status {
        // SAFETY: as above.
        unsafe {
            let status = answer(promise, value());
            deferred.write(ptr::without_provenance_mut(8));
            status
        }
    }

    pub unsafe fn napi_resolve_deferred(
        _env: RawEnv,
        _deferred: RawDeferred,
        _value: RawValue,
    ) -> Status {
        state().settled = state().settled.wrapping_add(1);
        status()
    }

    pub unsafe fn napi_reject_deferred(
        _env: RawEnv,
        _deferred: RawDeferred,
        _value: RawValue,
    ) -> Status {
        state().settled = state().settled.wrapping_add(1);
        status()
    }

    #[expect(clippy::too_many_arguments, reason = "Node-API's C signature")]
    pub unsafe fn napi_create_threadsafe_function(
        _env: RawEnv,
        _function: RawValue,
        _resource: RawValue,
        _resource_name: RawValue,
        _max_queue_size: usize,
        _initial_thread_count: usize,
        finalize_data: *mut c_void,
        finalize: Option<Finalize>,
        _context: *mut c_void,
        call_js: Option<CallJs>,
        result: *mut RawTsfn,
    ) -> Status {
        // SAFETY: as above.
        let status = unsafe { answer(result, ptr::without_provenance_mut(8)) };
        if status == OK {
            state().tsfn = finalize
                .zip(call_js)
                .map(|(finalize, call_js)| (finalize, finalize_data, call_js));
        }
        status
    }

    pub unsafe fn napi_call_threadsafe_function(
        _function: RawTsfn,
        data: *mut c_void,
        _mode: TsfnMode,
    ) -> Status {
        state().misused |= state().tsfn.is_none() || state().closing;
        let status = status();
        if status == OK {
            state().queued = Some(data);
        } else if status == CLOSING {
            state().closing = true;
        }
        status
    }

    pub unsafe fn napi_release_threadsafe_function(_function: RawTsfn, mode: TsfnMode) -> Status {
        state().misused |= state().tsfn.is_none() || state().closing;
        state().misused |= mode != TSFN_ABORT && state().queued.is_some();
        state().closing = true;
        status()
    }

    pub unsafe fn napi_add_env_cleanup_hook(
        _env: RawEnv,
        hook: Option<CleanupHook>,
        arg: *mut c_void,
    ) -> Status {
        let status = status();
        if status == OK {
            state().hook = hook.map(|hook| (hook, arg));
        }
        status
    }

    pub unsafe fn napi_remove_env_cleanup_hook(
        _env: RawEnv,
        _hook: Option<CleanupHook>,
        arg: *mut c_void,
    ) -> Status {
        state().misused |= state().hook.is_none_or(|(_, held)| held != arg);
        state().hook = None;
        status()
    }
}

use host::state;

fn untold(_arguments: core::fmt::Arguments<'_>) -> String {
    String::new()
}

const ENV: Env = Env(ptr::without_provenance_mut(16));
const VALUE: Value = Value(ptr::without_provenance_mut(24));

fn collect() {
    if let Some((finalize, data, hint)) = state().held.take() {
        // SAFETY: the host runs each finalizer once, with what it was given.
        unsafe { finalize(ENV.0, data, hint) };
    }
}

fn unread(_bytes: Vec<u8>) -> Result<String, std::string::FromUtf8Error> {
    Ok(String::new())
}

#[kani::proof]
#[kani::stub(std::fmt::format, untold)]
#[kani::stub(std::string::String::from_utf8, unread)]
#[kani::unwind(5)]
fn a_string_is_read_inside_its_buffer() {
    let long: bool = kani::any();
    state().length = if long {
        kani::any_where(|&length| length > crate::MAX_STRING_BYTES)
    } else {
        kani::any_where(|&length| length <= host::LENGTH)
    };
    let read = String::from_js(ENV, VALUE);
    assert!(!(long && read.is_ok()));
}

#[kani::proof]
#[kani::stub(std::fmt::format, untold)]
#[kani::unwind(5)]
fn an_array_is_copied_from_its_view() {
    state().length = kani::any_where(|&length: &usize| length <= host::LENGTH);
    state().array = kani::any();
    if let Ok(bytes) = Vec::<u8>::from_js(ENV, VALUE) {
        assert!(bytes.is_empty() || bytes[..] == state().array[..state().length]);
    }
}

#[kani::proof]
#[kani::stub(std::fmt::format, untold)]
#[kani::unwind(5)]
fn a_buffer_is_freed_once() {
    let length = kani::any_where(|&length: &usize| length <= host::LENGTH);
    let _ = Buffer(vec![7; length]).to_js(ENV);
    collect();
}

struct Counted<'a>(&'a Cell<u32>);

impl Tagged for Counted<'static> {
    const TAG: (u64, u64) = (1, 2);
}

impl Drop for Counted<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

#[kani::proof]
#[kani::stub(std::fmt::format, untold)]
fn an_external_is_read_alive_and_freed_once() {
    let drops: &'static Cell<u32> = Box::leak(Box::new(Cell::new(0)));
    let made = External(Counted(drops)).to_js(ENV);
    let read = External::<Counted<'static>>::with(ENV, VALUE, |counted| counted.0.get());
    assert!(read.is_err() || read.ok() == Some(0));
    assert!(made.is_err() || drops.get() == 0);
    collect();
    assert!(drops.get() == 1);
}

#[kani::proof]
#[kani::stub(std::fmt::format, untold)]
#[kani::unwind(4)]
fn properties_are_named() {
    const NAME: Name = Name::new("a\0");
    if let Ok(object) = Object::with(ENV, [(NAME, VALUE), (NAME, VALUE)]) {
        let _: JsResult<u32> = object.get(ENV, NAME);
        let _ = object.set(ENV, NAME, VALUE);
    }
}

static METHOD: Method = Method::new(Name::new("m\0"), |_env, args: &mut Args| {
    for _ in 0..MAX_ARGS {
        let _: Value = args.read_next()?;
    }
    assert!(args.read_next::<Value>().is_err());
    Ok(VALUE)
});

#[kani::proof]
#[kani::stub(std::fmt::format, untold)]
#[kani::unwind(10)]
fn a_call_reaches_its_method() {
    state().status = Some(sys::OK);
    assert!(register(ENV, VALUE, &METHOD).is_ok());
    if kani::any() {
        state().status = None;
    }
    // SAFETY: the model takes any callback info.
    let answer = unsafe { dispatch(ENV.0, ptr::null_mut()) };
    assert!(answer.is_null() || answer == VALUE.0);
}

fn takes(_wide: i64, flag: bool, _maybe: Option<u32>) -> bool {
    flag
}

fn kind(env: Env, value: Value) -> JsResult<u32> {
    let _ = Object::new(env)?.into_value();
    Ok(u32::from(value.is_string(env)?))
}

static VALUES: [Method; 2] = [
    crate::method!("takes" => takes(i64, bool, Option<u32>)),
    crate::method!("kind" => env kind(Value)),
];

#[kani::proof]
#[kani::stub(std::fmt::format, untold)]
#[kani::unwind(10)]
fn a_call_reads_and_answers_each_type() {
    state().status = Some(sys::OK);
    let method = if kani::any() { &VALUES[0] } else { &VALUES[1] };
    assert!(register(ENV, VALUE, method).is_ok());
    if kani::any() {
        state().status = None;
    }
    // SAFETY: the model takes any callback info.
    let answer = unsafe { dispatch(ENV.0, ptr::null_mut()) };
    assert!(answer.is_null() || answer == host::value());
}

fn addon_methods() -> [&'static [Method]; 2] {
    [
        core::slice::from_ref(&METHOD),
        core::slice::from_ref(&VALUES[1]),
    ]
}

crate::module!(addon_methods);

#[kani::proof]
#[kani::stub(std::fmt::format, untold)]
#[kani::unwind(4)]
fn the_entry_point_registers_every_method() {
    // SAFETY: the model takes any environment and exports object.
    let answer = unsafe { napi_register_module_v1(ENV.0, VALUE.0) };
    assert!(answer.is_null() || answer == VALUE.0);
    let last = ptr::from_ref(&VALUES[1]).cast_mut().cast::<c_void>();
    assert!(answer.is_null() || state().data == last);
}

#[kani::proof]
#[kani::stub(std::fmt::format, untold)]
fn a_thrown_error_crosses() {
    Thrown::Error {
        code: "GenericFailure",
        message: String::new(),
    }
    .throw(ENV);
    Thrown::Pending.throw(ENV);
}

fn deliver(env: RawEnv) {
    if let (Some((_, _, call_js)), Some(data)) = (state().tsfn, state().queued.take()) {
        // SAFETY: the host delivers each item once.
        unsafe { call_js(env, ptr::null_mut(), ptr::null_mut(), data) };
    }
}

fn finalize(env: RawEnv) {
    if !state().closing && !env.is_null() {
        return;
    }
    if let Some((finalize, data, _)) = state().tsfn.take() {
        // SAFETY: the host finalizes a function once.
        unsafe { finalize(env, data, ptr::null_mut()) };
    }
}

fn teardown() {
    if let Some((hook, arg)) = state().hook.take() {
        // SAFETY: the host runs a hook once, before it finalizes the function.
        unsafe { hook(arg) };
    }
}

const MAKING: usize = 4;

fn make(fails: usize) -> Option<(Deferred, Promise)> {
    state().fails_in = Some(fails);
    deferred_named(ENV, SETTLE_RESOURCE).ok()
}

fn end(worker: Deferred, resolves: bool) {
    if resolves {
        worker.resolve(());
    } else {
        drop(worker);
    }
}

fn nothing_left() -> bool {
    let state = state();
    state.tsfn.is_none() && state.hook.is_none() && state.queued.is_none() && !state.misused
}

fn settles_once(fails: usize, resolves: bool) {
    let made = make(fails);
    let is_made = made.is_some();
    if let Some((worker, _promise)) = made {
        end(worker, resolves);
        deliver(ENV.0);
        state().fails_in = Some(usize::MAX);
    }
    finalize(ENV.0);
    let unsettled = fails == 0 || fails == MAKING;
    assert!(is_made == (fails >= MAKING));
    assert!(state().settled == usize::from(!unsettled));
    assert!(nothing_left());
}

fn teardown_settles_nothing(worker_first: bool, drains_first: bool) {
    if let Some((worker, _promise)) = make(usize::MAX) {
        let late = if worker_first {
            end(worker, true);
            None
        } else {
            Some(worker)
        };
        teardown();
        if drains_first {
            deliver(ptr::null_mut());
        }
        let kept = state().tsfn;
        finalize(ptr::null_mut());
        if !drains_first {
            state().tsfn = kept;
            state().closing = false;
            deliver(ptr::null_mut());
            state().tsfn = None;
        }
        if let Some(worker) = late {
            end(worker, true);
        }
    }
    assert!(state().settled == 0);
    assert!(nothing_left());
}

macro_rules! promises {
    ($($name:ident: $fails:expr, $resolves:literal;)*) => {
        $(
            #[kani::proof]
            #[kani::stub(std::fmt::format, untold)]
            #[kani::unwind(4)]
            fn $name() {
                settles_once($fails, $resolves);
            }
        )*
    };
}

promises! {
    a_promise_resolves_once: usize::MAX, true;
    a_dropped_worker_rejects_once: usize::MAX, false;
    a_promise_that_is_not_made_settles_nothing: 0, true;
    a_promise_without_a_name_is_abandoned: 1, true;
    a_promise_without_a_function_is_abandoned: 2, true;
    a_promise_without_a_hook_is_abandoned: 3, true;
    a_refused_settlement_is_dropped: 4, true;
    an_answer_that_fails_rejects_once: 5, true;
    an_error_without_a_code_rejects_once: 5, false;
}

macro_rules! teardowns {
    ($($name:ident: $worker_first:literal, $drains_first:literal;)*) => {
        $(
            #[kani::proof]
            #[kani::stub(std::fmt::format, untold)]
            #[kani::unwind(4)]
            fn $name() {
                teardown_settles_nothing($worker_first, $drains_first);
            }
        )*
    };
}

teardowns! {
    a_teardown_before_the_worker_ends_settles_nothing: false, true;
    a_teardown_drains_the_queue_before_finalizing: true, true;
    a_teardown_drains_the_queue_after_finalizing: true, false;
}
