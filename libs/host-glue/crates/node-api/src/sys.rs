use core::ffi::{c_char, c_int, c_void};

macro_rules! opaque {
    ($($record:ident => $pointer:ident),* $(,)?) => {
        $(
            #[repr(C)]
            pub struct $record {
                _private: [u8; 0],
            }
            pub type $pointer = *mut $record;
        )*
    };
}

opaque! {
    EnvRecord => RawEnv,
    ValueRecord => RawValue,
    CallbackInfoRecord => RawCallbackInfo,
    DeferredRecord => RawDeferred,
    ThreadsafeFunctionRecord => RawTsfn,
}

pub type Status = c_int;
pub const OK: Status = 0;
pub const GENERIC_FAILURE: Status = 9;
pub const PENDING_EXCEPTION: Status = 10;
pub const CLOSING: Status = 16;
pub const NO_EXTERNAL_BUFFERS_ALLOWED: Status = 22;

pub type ValueType = c_int;
pub const UNDEFINED: ValueType = 0;
pub const NULL: ValueType = 1;
pub const STRING: ValueType = 4;
pub const OBJECT: ValueType = 6;
pub const EXTERNAL: ValueType = 8;

pub type TypedArrayType = c_int;
pub const UINT8_ARRAY: TypedArrayType = 1;

pub type TsfnMode = c_int;
pub const TSFN_BLOCKING: TsfnMode = 1;
pub const TSFN_RELEASE: TsfnMode = 0;
pub const TSFN_ABORT: TsfnMode = 1;

pub type PropertyAttributes = c_int;
pub const PLAIN_PROPERTY: PropertyAttributes = 1 | 2 | 4;

pub type Callback = unsafe extern "C" fn(RawEnv, RawCallbackInfo) -> RawValue;
pub type Finalize = unsafe extern "C" fn(RawEnv, *mut c_void, *mut c_void);
pub type CallJs = unsafe extern "C" fn(RawEnv, RawValue, *mut c_void, *mut c_void);
pub type CleanupHook = unsafe extern "C" fn(*mut c_void);

#[repr(C)]
pub struct TypeTag {
    pub lower: u64,
    pub upper: u64,
}

#[repr(C)]
pub struct PropertyDescriptor {
    pub utf8name: *const c_char,
    pub name: RawValue,
    pub method: Option<Callback>,
    pub getter: Option<Callback>,
    pub setter: Option<Callback>,
    pub value: RawValue,
    pub attributes: PropertyAttributes,
    pub data: *mut c_void,
}

#[cfg(kani)]
pub use crate::proofs::host::*;

macro_rules! declare {
    ($($(#[$wrapper:meta])* fn $name:ident($($arg:ident: $ty:ty),* $(,)?);)*) => {
        #[cfg(not(any(windows, kani)))]
        unsafe extern "C" {
            $(pub fn $name($($arg: $ty),*) -> Status;)*
        }

        #[cfg(any(not(windows), kani))]
        pub fn resolve() {}

        #[cfg(all(windows, not(kani)))]
        struct Table {
            $($name: Option<unsafe extern "C" fn($($ty),*) -> Status>,)*
        }

        #[cfg(all(windows, not(kani)))]
        #[expect(
            clippy::disallowed_types,
            reason = "Node-API's functions are resolved once per process from the host executable"
        )]
        static TABLE: std::sync::OnceLock<Table> = std::sync::OnceLock::new();

        #[cfg(all(windows, not(kani)))]
        pub fn resolve() {
            TABLE.get_or_init(|| {
                // SAFETY: a null name asks for the module that started the process, which stays
                // loaded for the process's life.
                let host = unsafe { windows::GetModuleHandleW(core::ptr::null()) };
                Table {
                    $($name: windows::lookup(host, concat!(stringify!($name), "\0")).map(|symbol| {
                        // SAFETY: the host exports this Node-API function with the signature its
                        // header declares, which the declaration above transcribes.
                        unsafe {
                            core::mem::transmute::<
                                *mut c_void,
                                unsafe extern "C" fn($($ty),*) -> Status,
                            >(symbol)
                        }
                    }),)*
                }
            });
        }

        $(
            #[cfg(all(windows, not(kani)))]
            $(#[$wrapper])*
            pub unsafe fn $name($($arg: $ty),*) -> Status {
                match TABLE.get().and_then(|table| table.$name) {
                    // SAFETY: the caller upholds the function's Node-API contract.
                    Some(function) => unsafe { function($($arg),*) },
                    None => GENERIC_FAILURE,
                }
            }
        )*
    };
}

declare! {
    fn napi_create_function(
        env: RawEnv,
        name: *const c_char,
        length: usize,
        callback: Option<Callback>,
        data: *mut c_void,
        result: *mut RawValue,
    );
    fn napi_get_cb_info(
        env: RawEnv,
        info: RawCallbackInfo,
        argc: *mut usize,
        argv: *mut RawValue,
        this: *mut RawValue,
        data: *mut *mut c_void,
    );
    fn napi_typeof(env: RawEnv, value: RawValue, result: *mut ValueType);
    fn napi_get_undefined(env: RawEnv, result: *mut RawValue);
    fn napi_get_boolean(env: RawEnv, value: bool, result: *mut RawValue);
    fn napi_get_value_bool(env: RawEnv, value: RawValue, result: *mut bool);
    fn napi_get_value_uint32(env: RawEnv, value: RawValue, result: *mut u32);
    fn napi_get_value_int64(env: RawEnv, value: RawValue, result: *mut i64);
    fn napi_create_uint32(env: RawEnv, value: u32, result: *mut RawValue);
    fn napi_get_value_string_utf8(
        env: RawEnv,
        value: RawValue,
        buffer: *mut c_char,
        size: usize,
        result: *mut usize,
    );
    fn napi_create_string_utf8(
        env: RawEnv,
        text: *const c_char,
        length: usize,
        result: *mut RawValue,
    );
    fn napi_create_object(env: RawEnv, result: *mut RawValue);
    fn napi_set_named_property(
        env: RawEnv,
        object: RawValue,
        name: *const c_char,
        value: RawValue,
    );
    fn napi_define_properties(
        env: RawEnv,
        object: RawValue,
        count: usize,
        properties: *const PropertyDescriptor,
    );
    fn napi_get_named_property(
        env: RawEnv,
        object: RawValue,
        name: *const c_char,
        result: *mut RawValue,
    );
    fn napi_get_typedarray_info(
        env: RawEnv,
        value: RawValue,
        kind: *mut TypedArrayType,
        length: *mut usize,
        data: *mut *mut c_void,
        buffer: *mut RawValue,
        offset: *mut usize,
    );
    fn napi_create_buffer(
        env: RawEnv,
        length: usize,
        data: *mut *mut c_void,
        result: *mut RawValue,
    );
    fn napi_create_buffer_copy(
        env: RawEnv,
        length: usize,
        data: *const c_void,
        copy: *mut *mut c_void,
        result: *mut RawValue,
    );
    fn napi_create_external_buffer(
        env: RawEnv,
        length: usize,
        data: *mut c_void,
        finalize: Option<Finalize>,
        hint: *mut c_void,
        result: *mut RawValue,
    );
    fn napi_create_external(
        env: RawEnv,
        data: *mut c_void,
        finalize: Option<Finalize>,
        hint: *mut c_void,
        result: *mut RawValue,
    );
    fn napi_get_value_external(env: RawEnv, value: RawValue, result: *mut *mut c_void);
    fn napi_type_tag_object(env: RawEnv, value: RawValue, tag: *const TypeTag);
    fn napi_check_object_type_tag(
        env: RawEnv,
        value: RawValue,
        tag: *const TypeTag,
        result: *mut bool,
    );
    fn napi_create_error(env: RawEnv, code: RawValue, message: RawValue, result: *mut RawValue);
    fn napi_throw(env: RawEnv, error: RawValue);
    fn napi_is_exception_pending(env: RawEnv, result: *mut bool);
    fn napi_get_and_clear_last_exception(env: RawEnv, result: *mut RawValue);
    fn napi_create_promise(env: RawEnv, deferred: *mut RawDeferred, promise: *mut RawValue);
    fn napi_resolve_deferred(env: RawEnv, deferred: RawDeferred, value: RawValue);
    fn napi_reject_deferred(env: RawEnv, deferred: RawDeferred, value: RawValue);
    #[expect(clippy::too_many_arguments, reason = "Node-API's C signature")]
    fn napi_create_threadsafe_function(
        env: RawEnv,
        function: RawValue,
        resource: RawValue,
        resource_name: RawValue,
        max_queue_size: usize,
        initial_thread_count: usize,
        finalize_data: *mut c_void,
        finalize: Option<Finalize>,
        context: *mut c_void,
        call_js: Option<CallJs>,
        result: *mut RawTsfn,
    );
    fn napi_call_threadsafe_function(function: RawTsfn, data: *mut c_void, mode: TsfnMode);
    fn napi_release_threadsafe_function(function: RawTsfn, mode: TsfnMode);
    fn napi_add_env_cleanup_hook(env: RawEnv, hook: Option<CleanupHook>, arg: *mut c_void);
    fn napi_remove_env_cleanup_hook(env: RawEnv, hook: Option<CleanupHook>, arg: *mut c_void);
}

#[cfg(all(windows, not(kani)))]
mod windows {
    use core::ffi::{c_char, c_void};

    #[link(name = "kernel32")]
    unsafe extern "system" {
        pub fn GetModuleHandleW(name: *const u16) -> *mut c_void;
        fn GetProcAddress(module: *mut c_void, name: *const c_char) -> *mut c_void;
    }

    pub fn lookup(module: *mut c_void, name: &'static str) -> Option<*mut c_void> {
        assert!(name.ends_with('\0'), "a symbol name is NUL-terminated");
        if module.is_null() {
            return None;
        }
        // SAFETY: `module` is the live executable module and `name` is NUL-terminated.
        let symbol = unsafe { GetProcAddress(module, name.as_ptr().cast()) };
        (!symbol.is_null()).then_some(symbol)
    }
}
