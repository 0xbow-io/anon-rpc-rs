#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::multiple_unsafe_ops_per_block,
        clippy::panic,
        clippy::todo,
        clippy::undocumented_unsafe_blocks,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used
    )
)]
#![expect(
    unsafe_code,
    reason = "the crate is the crossing into Node-API, each `unsafe` block under its SAFETY note"
)]

#[cfg(kani)]
mod proofs;
mod sys;

use core::ffi::{c_char, c_void};
use core::ptr;
#[cfg(not(kani))]
use std::panic::{self, AssertUnwindSafe};
use std::sync::Arc;
#[cfg(not(kani))]
use std::sync::PoisonError;

use sys::{RawCallbackInfo, RawDeferred, RawTsfn, Status};
#[doc(hidden)]
pub use sys::{RawEnv, RawValue};

pub const MAX_ARGS: usize = 8;

pub const MAX_STRING_BYTES: usize = 3 << 29;

#[derive(Clone, Copy)]
pub struct Env(RawEnv);

#[derive(Clone, Copy)]
pub struct Value(RawValue);

#[derive(Debug)]
pub enum Thrown {
    Pending,
    Error { code: &'static str, message: String },
}

pub type JsResult<T> = Result<T, Thrown>;

impl Thrown {
    pub fn generic(message: impl Into<String>) -> Self {
        Self::Error {
            code: status_name(sys::GENERIC_FAILURE),
            message: message.into(),
        }
    }

    fn into_error(self, env: Env) -> Option<RawValue> {
        match self {
            Self::Pending => {
                let mut exception = ptr::null_mut();
                // SAFETY: `env` is the live environment of this JavaScript-thread call.
                let status =
                    unsafe { sys::napi_get_and_clear_last_exception(env.0, &raw mut exception) };
                (status == sys::OK && !exception.is_null()).then_some(exception)
            }
            Self::Error { code, message } => {
                let code = code.to_js(env).ok()?;
                let message = message.to_js(env).ok()?;
                let mut error = ptr::null_mut();
                // SAFETY: as above; `code` and `message` are strings made in this call.
                let status =
                    unsafe { sys::napi_create_error(env.0, code.0, message.0, &raw mut error) };
                (status == sys::OK).then_some(error)
            }
        }
    }

    fn throw(self, env: Env) {
        if let Some(error) = self.into_error(env) {
            // SAFETY: as above; `error` is a value made in this call.
            unsafe { sys::napi_throw(env.0, error) };
        }
    }
}

const STATUS_NAMES: [&str; 24] = [
    "Ok",
    "InvalidArg",
    "ObjectExpected",
    "StringExpected",
    "NameExpected",
    "FunctionExpected",
    "NumberExpected",
    "BooleanExpected",
    "ArrayExpected",
    "GenericFailure",
    "PendingException",
    "Cancelled",
    "EscapeCalledTwice",
    "HandleScopeMismatch",
    "CallbackScopeMismatch",
    "QueueFull",
    "Closing",
    "BigintExpected",
    "DateExpected",
    "ArrayBufferExpected",
    "DetachableArraybufferExpected",
    "WouldDeadlock",
    "NoExternalBuffersAllowed",
    "CannotRunJs",
];

pub fn status_name(status: Status) -> &'static str {
    usize::try_from(status)
        .ok()
        .and_then(|index| STATUS_NAMES.get(index))
        .copied()
        .unwrap_or("Unknown")
}

fn check(env: Env, status: Status, doing: &str) -> JsResult<()> {
    if status == sys::OK {
        Ok(())
    } else {
        Err(failure(env, status, doing))
    }
}

fn failure(env: Env, status: Status, doing: &str) -> Thrown {
    let mut pending = false;
    // SAFETY: `env` is the live environment of this JavaScript-thread call.
    let asked = unsafe { sys::napi_is_exception_pending(env.0, &raw mut pending) };
    if status == sys::PENDING_EXCEPTION || (asked == sys::OK && pending) {
        return Thrown::Pending;
    }
    Thrown::Error {
        code: status_name(status),
        message: format!("Failed to {doing}"),
    }
}

#[derive(Clone, Copy)]
pub struct Name(&'static str);

impl Name {
    pub const fn new(terminated: &'static str) -> Self {
        let mut rest = terminated.as_bytes();
        assert!(!rest.is_empty(), "a name is NUL-terminated");
        // Bound: each step drops one byte of the name.
        while let [byte, tail @ ..] = rest {
            assert!(
                (*byte == 0) == tail.is_empty(),
                "a name is NUL-terminated and holds no other NUL"
            );
            rest = tail;
        }
        Self(terminated)
    }

    fn as_ptr(self) -> *const c_char {
        self.0.as_ptr().cast()
    }

    fn text(self) -> &'static str {
        self.0.trim_end_matches('\0')
    }
}

pub trait ToJs {
    fn to_js(self, env: Env) -> JsResult<Value>;
}

pub trait FromJs: Sized {
    fn from_js(env: Env, value: Value) -> JsResult<Self>;
}

impl ToJs for Value {
    fn to_js(self, _env: Env) -> JsResult<Value> {
        Ok(self)
    }
}

impl FromJs for Value {
    fn from_js(_env: Env, value: Value) -> JsResult<Self> {
        Ok(value)
    }
}

impl<T: ToJs> ToJs for JsResult<T> {
    fn to_js(self, env: Env) -> JsResult<Value> {
        self?.to_js(env)
    }
}

impl ToJs for &str {
    fn to_js(self, env: Env) -> JsResult<Value> {
        let mut value = ptr::null_mut();
        // SAFETY: `env` is live; the pointer and length name `self`'s UTF-8 bytes.
        let status = unsafe {
            sys::napi_create_string_utf8(env.0, self.as_ptr().cast(), self.len(), &raw mut value)
        };
        check(env, status, "create a JavaScript string")?;
        Ok(Value(value))
    }
}

impl ToJs for String {
    fn to_js(self, env: Env) -> JsResult<Value> {
        self.as_str().to_js(env)
    }
}

impl ToJs for () {
    fn to_js(self, env: Env) -> JsResult<Value> {
        let mut value = ptr::null_mut();
        // SAFETY: `env` is the live environment of this JavaScript-thread call.
        let status = unsafe { sys::napi_get_undefined(env.0, &raw mut value) };
        check(env, status, "read undefined")?;
        Ok(Value(value))
    }
}

impl ToJs for bool {
    fn to_js(self, env: Env) -> JsResult<Value> {
        let mut value = ptr::null_mut();
        // SAFETY: `env` is the live environment of this JavaScript-thread call.
        let status = unsafe { sys::napi_get_boolean(env.0, self, &raw mut value) };
        check(env, status, "create a JavaScript boolean")?;
        Ok(Value(value))
    }
}

impl ToJs for u32 {
    fn to_js(self, env: Env) -> JsResult<Value> {
        let mut value = ptr::null_mut();
        // SAFETY: `env` is the live environment of this JavaScript-thread call.
        let status = unsafe { sys::napi_create_uint32(env.0, self, &raw mut value) };
        check(env, status, "create a JavaScript number")?;
        Ok(Value(value))
    }
}

impl Value {
    pub fn is_string(self, env: Env) -> JsResult<bool> {
        Ok(type_of(env, self)? == sys::STRING)
    }
}

fn type_of(env: Env, value: Value) -> JsResult<sys::ValueType> {
    let mut kind = sys::UNDEFINED;
    // SAFETY: `env` is live and `value` belongs to this call.
    let status = unsafe { sys::napi_typeof(env.0, value.0, &raw mut kind) };
    check(env, status, "read a JavaScript value's type")?;
    Ok(kind)
}

impl FromJs for String {
    fn from_js(env: Env, value: Value) -> JsResult<Self> {
        let mut length = 0;
        // SAFETY: `env` is live and `value` belongs to this call; a null buffer asks for the
        // length alone.
        let status = unsafe {
            sys::napi_get_value_string_utf8(env.0, value.0, ptr::null_mut(), 0, &raw mut length)
        };
        check(env, status, "convert a JavaScript value into a Rust String")?;
        if length > MAX_STRING_BYTES {
            return Err(Thrown::generic(
                "Failed to convert an oversized JavaScript string",
            ));
        }
        let size = length + 1;
        let mut bytes = vec![0_u8; size];
        let mut written = 0;
        // SAFETY: as above; `bytes` holds `size` writable bytes, room for the string and the NUL
        // Node-API writes after it.
        let status = unsafe {
            sys::napi_get_value_string_utf8(
                env.0,
                value.0,
                bytes.as_mut_ptr().cast(),
                size,
                &raw mut written,
            )
        };
        check(env, status, "convert a JavaScript value into a Rust String")?;
        if written > length {
            return Err(Thrown::generic(
                "Failed to convert a JavaScript string that grew while it was read",
            ));
        }
        bytes.truncate(written);
        String::from_utf8(bytes)
            .map_err(|_| Thrown::generic("Failed to read a JavaScript string as UTF-8"))
    }
}

macro_rules! number {
    ($ty:ty, $call:ident, $doing:literal) => {
        impl FromJs for $ty {
            fn from_js(env: Env, value: Value) -> JsResult<Self> {
                let mut number = <$ty>::default();
                // SAFETY: `env` is live and `value` belongs to this call.
                let status = unsafe { sys::$call(env.0, value.0, &raw mut number) };
                check(env, status, $doing)?;
                Ok(number)
            }
        }
    };
}

number!(
    i64,
    napi_get_value_int64,
    "convert a JavaScript value into a Rust i64"
);
number!(
    u32,
    napi_get_value_uint32,
    "convert a JavaScript value into a Rust u32"
);
number!(
    bool,
    napi_get_value_bool,
    "convert a JavaScript value into a Rust bool"
);

impl<T: FromJs> FromJs for Option<T> {
    fn from_js(env: Env, value: Value) -> JsResult<Self> {
        match type_of(env, value)? {
            sys::UNDEFINED | sys::NULL => Ok(None),
            _ => T::from_js(env, value).map(Some),
        }
    }
}

impl FromJs for Vec<u8> {
    fn from_js(env: Env, value: Value) -> JsResult<Self> {
        let mut kind = sys::UINT8_ARRAY;
        let mut length = 0;
        let mut data = ptr::null_mut();
        let mut buffer = ptr::null_mut();
        let mut offset = 0;
        // SAFETY: `env` is live and `value` belongs to this call; every out-pointer is writable.
        let status = unsafe {
            sys::napi_get_typedarray_info(
                env.0,
                value.0,
                &raw mut kind,
                &raw mut length,
                &raw mut data,
                &raw mut buffer,
                &raw mut offset,
            )
        };
        check(env, status, "read a JavaScript TypedArray")?;
        if kind != sys::UINT8_ARRAY {
            return Err(Thrown::Error {
                code: status_name(1),
                message: format!("Expected a Uint8Array, got TypedArray type {kind}"),
            });
        }
        if length == 0 || data.is_null() {
            return Ok(Vec::new());
        }
        if length > isize::MAX.unsigned_abs() {
            return Err(Thrown::generic("Failed to read an oversized Uint8Array"));
        }
        // SAFETY: Node-API reports `length` readable bytes at `data`, the array's live view,
        // which nothing on this thread changes before the copy ends.
        Ok(unsafe { core::slice::from_raw_parts(data.cast::<u8>(), length) }.to_vec())
    }
}

pub struct Buffer(pub Vec<u8>);

impl ToJs for Buffer {
    fn to_js(self, env: Env) -> JsResult<Value> {
        let mut value = ptr::null_mut();
        let length = self.0.len();
        if length == 0 {
            // SAFETY: `env` is live; a null data out-pointer is allowed.
            let status =
                unsafe { sys::napi_create_buffer(env.0, 0, ptr::null_mut(), &raw mut value) };
            check(env, status, "create an empty Buffer")?;
            return Ok(Value(value));
        }
        let mut bytes = Box::new(self.0);
        let data = bytes.as_mut_ptr().cast::<c_void>();
        let hint = Box::into_raw(bytes);
        // SAFETY: `data` addresses `length` bytes owned by `hint`, which only `free_bytes` frees,
        // once Node-API no longer reads them.
        let status = unsafe {
            sys::napi_create_external_buffer(
                env.0,
                length,
                data,
                Some(free_bytes),
                hint.cast(),
                &raw mut value,
            )
        };
        if status == sys::OK {
            return Ok(Value(value));
        }
        // SAFETY: Node-API took no ownership, so the box is still ours.
        let bytes = unsafe { Box::from_raw(hint) };
        if status != sys::NO_EXTERNAL_BUFFERS_ALLOWED {
            check(env, status, "create a Buffer")?;
        }
        // SAFETY: `env` is live; the source names `length` readable bytes.
        let status = unsafe {
            sys::napi_create_buffer_copy(
                env.0,
                length,
                bytes.as_ptr().cast(),
                ptr::null_mut(),
                &raw mut value,
            )
        };
        check(env, status, "create a Buffer")?;
        Ok(Value(value))
    }
}

impl FromJs for Buffer {
    fn from_js(env: Env, value: Value) -> JsResult<Self> {
        Vec::from_js(env, value).map(Self)
    }
}

unsafe extern "C" fn free_bytes(_env: RawEnv, _data: *mut c_void, hint: *mut c_void) {
    // SAFETY: `hint` is the boxed vector `Buffer::to_js` gave Node-API, freed only here.
    drop(unsafe { Box::from_raw(hint.cast::<Vec<u8>>()) });
}

pub trait Tagged: 'static {
    const TAG: (u64, u64);
}

pub struct External<T: Tagged>(pub T);

impl<T: Tagged> ToJs for External<T> {
    fn to_js(self, env: Env) -> JsResult<Value> {
        let data = Box::into_raw(Box::new(self.0));
        let mut value = ptr::null_mut();
        // SAFETY: `env` is live; `data` is a boxed `T` that only `free_external::<T>` frees, once
        // Node-API collects the external.
        let status = unsafe {
            sys::napi_create_external(
                env.0,
                data.cast(),
                Some(free_external::<T>),
                ptr::null_mut(),
                &raw mut value,
            )
        };
        if status != sys::OK {
            // SAFETY: Node-API took no ownership, so the box is still ours.
            drop(unsafe { Box::from_raw(data) });
            return Err(failure(env, status, "create a JavaScript external"));
        }
        let tag = type_tag::<T>();
        // SAFETY: `env` is live, `value` is the external just made and `tag` outlives the call.
        let status = unsafe { sys::napi_type_tag_object(env.0, value, &raw const tag) };
        check(env, status, "tag a JavaScript external")?;
        Ok(Value(value))
    }
}

impl<T: Tagged> External<T> {
    pub fn with<R>(env: Env, value: Value, read: impl FnOnce(&T) -> R) -> JsResult<R> {
        let wrong = || Thrown::Error {
            code: status_name(1),
            message: format!("Expected a {}", core::any::type_name::<T>()),
        };
        if type_of(env, value)? != sys::EXTERNAL {
            return Err(wrong());
        }
        let tag = type_tag::<T>();
        let mut tagged = false;
        // SAFETY: `env` is live, `value` belongs to this call and `tag` outlives the call.
        let status = unsafe {
            sys::napi_check_object_type_tag(env.0, value.0, &raw const tag, &raw mut tagged)
        };
        check(env, status, "read a JavaScript external's tag")?;
        if !tagged {
            return Err(wrong());
        }
        let mut data = ptr::null_mut();
        // SAFETY: as above; `data` is writable.
        let status = unsafe { sys::napi_get_value_external(env.0, value.0, &raw mut data) };
        check(env, status, "read a JavaScript external")?;
        if data.is_null() {
            return Err(wrong());
        }
        // SAFETY: only `External::<T>::to_js` tags an external with `T`'s tag, and it holds a
        // boxed `T` that stays alive while `value`, an argument of this call, is reachable.
        Ok(read(unsafe { &*data.cast::<T>() }))
    }
}

fn type_tag<T: Tagged>() -> sys::TypeTag {
    sys::TypeTag {
        lower: T::TAG.0,
        upper: T::TAG.1,
    }
}

unsafe extern "C" fn free_external<T: Tagged>(_env: RawEnv, data: *mut c_void, _hint: *mut c_void) {
    // SAFETY: `data` is the boxed `T` that `External::<T>::to_js` gave Node-API, freed only here.
    drop(unsafe { Box::from_raw(data.cast::<T>()) });
}

pub enum Either<A, B> {
    A(A),
    B(B),
}

impl<A: ToJs, B: ToJs> ToJs for Either<A, B> {
    fn to_js(self, env: Env) -> JsResult<Value> {
        match self {
            Self::A(value) => value.to_js(env),
            Self::B(value) => value.to_js(env),
        }
    }
}

#[derive(Clone, Copy)]
pub struct Object(Value);

impl Object {
    pub fn new(env: Env) -> JsResult<Self> {
        let mut value = ptr::null_mut();
        // SAFETY: `env` is the live environment of this JavaScript-thread call.
        let status = unsafe { sys::napi_create_object(env.0, &raw mut value) };
        check(env, status, "create a JavaScript object")?;
        Ok(Self(Value(value)))
    }

    pub fn with<const N: usize>(env: Env, properties: [(Name, Value); N]) -> JsResult<Self> {
        let object = Self::new(env)?;
        let descriptors = properties.map(|(name, value)| sys::PropertyDescriptor {
            utf8name: name.as_ptr(),
            name: ptr::null_mut(),
            method: None,
            getter: None,
            setter: None,
            value: value.0,
            attributes: sys::PLAIN_PROPERTY,
            data: ptr::null_mut(),
        });
        // SAFETY: `env` is live, the object and every value belong to this call, each name is
        // NUL-terminated, and `descriptors` holds `N` descriptors.
        let status =
            unsafe { sys::napi_define_properties(env.0, object.0.0, N, descriptors.as_ptr()) };
        check(env, status, "set a JavaScript property")?;
        Ok(object)
    }

    fn set(self, env: Env, name: Name, value: Value) -> JsResult<()> {
        // SAFETY: `env` is live, both values belong to this call and `name` is NUL-terminated.
        let status =
            unsafe { sys::napi_set_named_property(env.0, self.0.0, name.as_ptr(), value.0) };
        check(env, status, "set a JavaScript property")
    }

    pub fn get<T: FromJs>(self, env: Env, name: Name) -> JsResult<T> {
        let mut value = ptr::null_mut();
        // SAFETY: as above.
        let status =
            unsafe { sys::napi_get_named_property(env.0, self.0.0, name.as_ptr(), &raw mut value) };
        check(env, status, "read a JavaScript property")?;
        T::from_js(env, Value(value)).map_err(|thrown| match thrown {
            Thrown::Error { code, message } => Thrown::Error {
                code,
                message: format!("{message} (field `{}`)", name.text()),
            },
            Thrown::Pending => Thrown::Pending,
        })
    }

    pub fn into_value(self) -> Value {
        self.0
    }
}

impl FromJs for Object {
    fn from_js(env: Env, value: Value) -> JsResult<Self> {
        if type_of(env, value)? != sys::OBJECT {
            return Err(Thrown::Error {
                code: status_name(2),
                message: "Expected an object".to_owned(),
            });
        }
        Ok(Self(value))
    }
}

#[macro_export]
macro_rules! js_object {
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident {
            $($(#[$field_meta:meta])* $field_vis:vis $field:ident as $js:literal: $ty:ty),* $(,)?
        }
    ) => {
        $(#[$meta])*
        $vis struct $name {
            $($(#[$field_meta])* $field_vis $field: $ty,)*
        }

        impl $crate::ToJs for $name {
            fn to_js(
                self,
                env: $crate::Env,
            ) -> $crate::JsResult<$crate::Value> {
                let object = $crate::Object::with(env, [$((
                    const { $crate::Name::new(concat!($js, "\0")) },
                    $crate::ToJs::to_js(self.$field, env)?,
                )),*])?;
                Ok(object.into_value())
            }
        }

        impl $crate::FromJs for $name {
            fn from_js(
                env: $crate::Env,
                value: $crate::Value,
            ) -> $crate::JsResult<Self> {
                let object = <$crate::Object as $crate::FromJs>::from_js(env, value)?;
                Ok(Self {
                    $($field: object.get(env, const { $crate::Name::new(concat!($js, "\0")) })?,)*
                })
            }
        }
    };
}

pub struct Args {
    env: Env,
    values: [RawValue; MAX_ARGS],
    next: usize,
}

impl Args {
    pub fn read_next<T: FromJs>(&mut self) -> JsResult<T> {
        let Some(&value) = self.values.get(self.next) else {
            return Err(Thrown::generic("a method reads at most MAX_ARGS arguments"));
        };
        self.next += 1;
        T::from_js(self.env, Value(value))
    }
}

pub struct Method {
    name: Name,
    call: fn(Env, &mut Args) -> JsResult<Value>,
}

impl Method {
    pub const fn new(name: Name, call: fn(Env, &mut Args) -> JsResult<Value>) -> Self {
        Self { name, call }
    }
}

#[macro_export]
macro_rules! method {
    ($js:literal => env $function:ident ($($arg:ty),* $(,)?)) => {
        $crate::Method::new(
            const { $crate::Name::new(concat!($js, "\0")) },
            |env, _args| {
                const { assert!(<[&str]>::len(&[$(stringify!($arg)),*]) <= $crate::MAX_ARGS) };
                let answer = $function(env, $(_args.read_next::<$arg>()?),*);
                $crate::ToJs::to_js(answer, env)
            },
        )
    };
    ($js:literal => $function:ident ($($arg:ty),* $(,)?)) => {
        $crate::Method::new(
            const { $crate::Name::new(concat!($js, "\0")) },
            |env, _args| {
                const { assert!(<[&str]>::len(&[$(stringify!($arg)),*]) <= $crate::MAX_ARGS) };
                let answer = $function($(_args.read_next::<$arg>()?),*);
                $crate::ToJs::to_js(answer, env)
            },
        )
    };
}

#[cfg(not(kani))]
fn contain<R>(body: impl FnOnce() -> R) -> std::thread::Result<R> {
    panic::catch_unwind(AssertUnwindSafe(body))
}

#[cfg(kani)]
fn contain<R>(body: impl FnOnce() -> R) -> std::thread::Result<R> {
    Ok(body())
}

unsafe extern "C" fn dispatch(env: RawEnv, info: RawCallbackInfo) -> RawValue {
    let env = Env(env);
    let outcome = contain(|| {
        let mut args = Args {
            env,
            values: [ptr::null_mut(); MAX_ARGS],
            next: 0,
        };
        let mut count = MAX_ARGS;
        let mut data = ptr::null_mut();
        // SAFETY: Node-API calls this with a live environment and callback info; `values` has
        // room for `count` arguments.
        let status = unsafe {
            sys::napi_get_cb_info(
                env.0,
                info,
                &raw mut count,
                args.values.as_mut_ptr(),
                ptr::null_mut(),
                &raw mut data,
            )
        };
        check(env, status, "read a method's arguments")?;
        assert!(
            !data.is_null(),
            "every function is registered with its method"
        );
        // SAFETY: `register` passed a `&'static Method` as the function's data.
        let method = unsafe { &*data.cast::<Method>() };
        (method.call)(env, &mut args)
    });
    match outcome {
        Ok(Ok(value)) => value.0,
        Ok(Err(thrown)) => {
            thrown.throw(env);
            ptr::null_mut()
        }
        Err(_) => {
            Thrown::generic("native bridge call failed").throw(env);
            ptr::null_mut()
        }
    }
}

fn register(env: Env, exports: Value, method: &'static Method) -> JsResult<()> {
    let mut function = ptr::null_mut();
    let name = method.name.text();
    // SAFETY: `env` is live; the name is `name.len()` UTF-8 bytes; the data pointer is a
    // `&'static Method`, which `dispatch` reads back.
    let status = unsafe {
        sys::napi_create_function(
            env.0,
            name.as_ptr().cast(),
            name.len(),
            Some(dispatch),
            ptr::from_ref(method).cast_mut().cast(),
            &raw mut function,
        )
    };
    check(env, status, "create a JavaScript function")?;
    Object(exports).set(env, method.name, Value(function))
}

#[macro_export]
macro_rules! module {
    ($exports:path) => {
        /// # Safety
        ///
        /// Node-API calls it on the JavaScript thread with a live environment and exports object.
        #[unsafe(no_mangle)]
        #[expect(
            unsafe_code,
            reason = "Node looks the addon's entry point up by this name"
        )]
        unsafe extern "C" fn napi_register_module_v1(
            env: $crate::RawEnv,
            exports: $crate::RawValue,
        ) -> $crate::RawValue {
            // SAFETY: Node-API calls the entry point on the JavaScript thread with a live
            // environment and exports object, as `register_module` requires.
            unsafe { $crate::register_module(env, exports, $exports) }
        }
    };
}

/// # Safety
///
/// Call it on the JavaScript thread with a live environment and exports object, as Node-API
/// calls the module entry point.
#[doc(hidden)]
pub unsafe fn register_module<L>(env: RawEnv, exports: RawValue, lists: fn() -> L) -> RawValue
where
    L: IntoIterator<Item = &'static [Method]>,
{
    sys::resolve();
    let env = Env(env);
    let outcome = contain(|| {
        lists()
            .into_iter()
            .flatten()
            .try_for_each(|method| register(env, Value(exports), method))
    });
    match outcome {
        Ok(Ok(())) => exports,
        Ok(Err(thrown)) => {
            thrown.throw(env);
            ptr::null_mut()
        }
        Err(_) => {
            Thrown::generic("native module registration failed").throw(env);
            ptr::null_mut()
        }
    }
}

struct Slot {
    tsfn: Option<RawTsfn>,
    hooked: bool,
}

// SAFETY: Node-API's threadsafe-function calls may be made from any thread; the slot's lock
// orders the settling thread against the teardown hook.
unsafe impl Send for Slot {}

#[cfg_attr(
    not(kani),
    expect(
        clippy::disallowed_types,
        reason = "a worker settles a promise while the JavaScript thread can tear its environment \
              down; the lock orders the two"
    )
)]
#[cfg(not(kani))]
type Shared = std::sync::Mutex<Slot>;

#[cfg(not(kani))]
fn lock(shared: &Shared) -> std::sync::MutexGuard<'_, Slot> {
    shared.lock().unwrap_or_else(PoisonError::into_inner)
}

#[cfg(kani)]
use proofs::lock::{Shared, lock};

pub struct Deferred {
    shared: Arc<Shared>,
    raw: RawDeferred,
    settled: bool,
}

// SAFETY: `raw` is only used on the JavaScript thread, inside `settle`, after a threadsafe call
// carries it there.
unsafe impl Send for Deferred {}

pub struct Promise(Value);

impl ToJs for Promise {
    fn to_js(self, _env: Env) -> JsResult<Value> {
        Ok(self.0)
    }
}

trait Answer: Send {
    fn answer(self: Box<Self>, env: Env) -> JsResult<Value>;
}

impl<T: ToJs + Send> Answer for T {
    fn answer(self: Box<Self>, env: Env) -> JsResult<Value> {
        (*self).to_js(env)
    }
}

struct Settlement {
    raw: RawDeferred,
    tsfn: RawTsfn,
    outcome: Result<Box<dyn Answer>, Thrown>,
}

pub const SETTLE_RESOURCE: &str = "node_api_settle";

pub fn deferred(env: Env) -> JsResult<(Deferred, Promise)> {
    deferred_named(env, SETTLE_RESOURCE)
}

pub fn deferred_named(env: Env, resource: &'static str) -> JsResult<(Deferred, Promise)> {
    let mut raw = ptr::null_mut();
    let mut promise = ptr::null_mut();
    // SAFETY: `env` is the live environment of this JavaScript-thread call.
    let status = unsafe { sys::napi_create_promise(env.0, &raw mut raw, &raw mut promise) };
    check(env, status, "create a promise")?;
    let name = resource
        .to_js(env)
        .map_err(|thrown| abandon(env, raw, thrown))?;
    let shared = Arc::new(Shared::new(Slot {
        tsfn: None,
        hooked: false,
    }));
    let finalize_data = settler(env, &name, &shared).map_err(|thrown| abandon(env, raw, thrown))?;
    watch_teardown(env, &shared, finalize_data).map_err(|thrown| abandon(env, raw, thrown))?;
    let deferred = Deferred {
        shared,
        raw,
        settled: false,
    };
    Ok((deferred, Promise(Value(promise))))
}

fn abandon(env: Env, raw: RawDeferred, thrown: Thrown) -> Thrown {
    let mut undefined = ptr::null_mut();
    // SAFETY: `env` is the live environment of this JavaScript-thread call.
    unsafe { sys::napi_get_undefined(env.0, &raw mut undefined) };
    // SAFETY: the promise never reaches JavaScript; rejecting it frees its resolver.
    unsafe { sys::napi_reject_deferred(env.0, raw, undefined) };
    thrown
}

fn settler(env: Env, name: &Value, shared: &Arc<Shared>) -> JsResult<*mut c_void> {
    let finalize_data = Arc::into_raw(Arc::clone(shared))
        .cast_mut()
        .cast::<c_void>();
    let mut tsfn = ptr::null_mut();
    // SAFETY: `env` is live; with no JavaScript function, `settle` is the call. The function
    // owns one count of `shared`, which `finalized` drops.
    let status = unsafe {
        sys::napi_create_threadsafe_function(
            env.0,
            ptr::null_mut(),
            ptr::null_mut(),
            name.0,
            0,
            1,
            finalize_data,
            Some(finalized),
            ptr::null_mut(),
            Some(settle),
            &raw mut tsfn,
        )
    };
    if status != sys::OK {
        // SAFETY: Node-API took no ownership of the count.
        drop(unsafe { Arc::from_raw(finalize_data.cast::<Shared>()) });
        return Err(failure(env, status, "create a threadsafe function"));
    }
    lock(shared).tsfn = Some(tsfn);
    Ok(finalize_data)
}

fn watch_teardown(env: Env, shared: &Shared, finalize_data: *mut c_void) -> JsResult<()> {
    // SAFETY: `env` is live; `finalize_data` stays valid until `finalized`, which Node-API runs
    // after this hook, since hooks run in reverse order of registration.
    let status = unsafe { sys::napi_add_env_cleanup_hook(env.0, Some(teardown), finalize_data) };
    if status != sys::OK {
        if let Some(tsfn) = lock(shared).tsfn.take() {
            // SAFETY: the function is ours and unused; aborting it runs `finalized`.
            unsafe { sys::napi_release_threadsafe_function(tsfn, sys::TSFN_ABORT) };
        }
        return Err(failure(env, status, "watch the environment's teardown"));
    }
    lock(shared).hooked = true;
    Ok(())
}

impl Deferred {
    pub fn resolve<T: ToJs + Send + 'static>(mut self, value: T) {
        self.send(Ok(Box::new(value)));
    }

    fn send(&mut self, outcome: Result<Box<dyn Answer>, Thrown>) {
        self.settled = true;
        let mut slot = lock(&self.shared);
        let Some(tsfn) = slot.tsfn.take() else {
            return;
        };
        let settlement = Box::into_raw(Box::new(Settlement {
            raw: self.raw,
            tsfn,
            outcome,
        }));
        // SAFETY: `tsfn` is live while the slot holds it, and the lock keeps the teardown hook
        // from aborting it during the call.
        let status = unsafe {
            sys::napi_call_threadsafe_function(tsfn, settlement.cast(), sys::TSFN_BLOCKING)
        };
        if status != sys::OK {
            // SAFETY: Node-API queued nothing, so the settlement is still ours.
            drop(unsafe { Box::from_raw(settlement) });
            if status != sys::CLOSING {
                // SAFETY: as above; a refused call kept this thread's count.
                unsafe { sys::napi_release_threadsafe_function(tsfn, sys::TSFN_ABORT) };
            }
        }
        drop(slot);
    }
}

impl Drop for Deferred {
    fn drop(&mut self) {
        if !self.settled {
            self.send(Err(Thrown::generic(
                "the native call ended without settling its promise",
            )));
        }
    }
}

unsafe extern "C" fn settle(
    env: RawEnv,
    _function: RawValue,
    _context: *mut c_void,
    data: *mut c_void,
) {
    if data.is_null() {
        return;
    }
    // SAFETY: `data` is the settlement `Deferred::send` queued, delivered once.
    let settlement = unsafe { Box::from_raw(data.cast::<Settlement>()) };
    let tsfn = settlement.tsfn;
    if !env.is_null() {
        let env = Env(env);
        let raw = settlement.raw;
        let completed = contain(|| {
            let answer = settlement.outcome.and_then(|answer| answer.answer(env));
            match answer {
                Ok(value) => {
                    // SAFETY: Node-API runs this on the JavaScript thread with a live
                    // environment; `raw` is settled once.
                    unsafe { sys::napi_resolve_deferred(env.0, raw, value.0) };
                }
                Err(thrown) => reject(env, raw, thrown),
            }
        });
        if completed.is_err() {
            reject(env, raw, Thrown::generic("native bridge call failed"));
        }
    }
    // SAFETY: this settlement held the worker's count of `tsfn`, released once here, on the
    // JavaScript thread or in the teardown drain.
    unsafe { sys::napi_release_threadsafe_function(tsfn, sys::TSFN_RELEASE) };
}

fn reject(env: Env, raw: RawDeferred, thrown: Thrown) {
    let mut error = thrown.into_error(env).unwrap_or_else(ptr::null_mut);
    if error.is_null() {
        // SAFETY: `env` is live on the JavaScript thread.
        unsafe { sys::napi_get_undefined(env.0, &raw mut error) };
    }
    // SAFETY: as above; `raw` is settled once.
    unsafe { sys::napi_reject_deferred(env.0, raw, error) };
}

unsafe extern "C" fn teardown(data: *mut c_void) {
    // SAFETY: `data` is the count `finalized` owns and drops after this hook has run.
    let shared = unsafe { &*data.cast::<Shared>() };
    let tsfn = {
        let mut slot = lock(shared);
        slot.hooked = false;
        slot.tsfn.take()
    };
    if let Some(tsfn) = tsfn {
        // SAFETY: the function is live and no worker can reach it once the slot is empty.
        unsafe { sys::napi_release_threadsafe_function(tsfn, sys::TSFN_ABORT) };
    }
}

unsafe extern "C" fn finalized(env: RawEnv, data: *mut c_void, _hint: *mut c_void) {
    // SAFETY: `data` is the count `deferred` gave the threadsafe function, dropped only here.
    let shared = unsafe { Arc::from_raw(data.cast::<Shared>()) };
    let hooked = core::mem::replace(&mut lock(&shared).hooked, false);
    if hooked && !env.is_null() {
        // SAFETY: the hook was registered with this function and data, and has not run.
        unsafe { sys::napi_remove_env_cleanup_hook(env, Some(teardown), data) };
    }
}

#[cfg(test)]
mod vectors;
