#![expect(
    clippy::disallowed_methods,
    reason = "a program runs on one thread, and each thread's host is its own"
)]
#![expect(
    unsafe_code,
    reason = "the functions have Node-API's C signatures, and the addon links to them"
)]

use core::ffi::{c_char, c_int, c_void};
use core::ptr;
use std::cell::RefCell;
use std::collections::VecDeque;

use super::data::{Data, Settled};

pub type Finalize = unsafe extern "C" fn(*mut c_void, *mut c_void, *mut c_void);
type CallJs = unsafe extern "C" fn(*mut c_void, *mut c_void, *mut c_void, *mut c_void);
type Hook = unsafe extern "C" fn(*mut c_void);
type Callback = unsafe extern "C" fn(*mut c_void, *mut c_void) -> *mut c_void;
type Raw = *mut c_void;

pub const OK: c_int = 0;
pub const INVALID_ARG: c_int = 1;
pub const OBJECT_EXPECTED: c_int = 2;
pub const STRING_EXPECTED: c_int = 3;
pub const NUMBER_EXPECTED: c_int = 6;
pub const BOOLEAN_EXPECTED: c_int = 7;
pub const GENERIC_FAILURE: c_int = 9;
pub const PENDING_EXCEPTION: c_int = 10;
pub const CLOSING: c_int = 16;
const ASSIGNED: c_int = 1 | 2 | 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    Fail(u8, c_int),
    FailThrown(u8),
    FailNothingPending(u8),
    LongLength,
    HugeLength(usize),
    LongWritten,
    BadText,
    NoData,
    HugeArray,
    NullExternal,
    UnknownType,
    ManyArguments,
}

impl Fault {
    pub fn fails(self) -> bool {
        matches!(
            self,
            Self::Fail(..) | Self::FailThrown(_) | Self::FailNothingPending(_)
        )
    }
}

pub enum Js {
    Plain(Data),
    External {
        data: *mut c_void,
        hint: *mut c_void,
        finalize: Finalize,
        tag: Option<(u64, u64)>,
        length: Option<usize>,
        finalized: u32,
    },
    Function(Callback, *mut c_void),
}

struct Tsfn {
    threads: u32,
    queue: VecDeque<*mut c_void>,
    closing: bool,
    finalized: bool,
    data: *mut c_void,
    finalize: Finalize,
    call_js: CallJs,
}

#[derive(Default)]
pub struct Host {
    pub values: Vec<Js>,
    pub promises: Vec<Vec<Settled>>,
    pub pending: Option<Data>,
    pub fault: Option<Fault>,
    pub hit: Option<&'static str>,
    pub calls: u8,
    pub arguments: Vec<usize>,
    pub data: Option<*mut c_void>,
    pub violations: Vec<String>,
    pub hooks: Vec<(Hook, usize)>,
    pub torn_down: bool,
    tsfns: Vec<Tsfn>,
}

thread_local! {
    static HOST: RefCell<Host> = RefCell::default();
}

pub const ENV: *mut c_void = ptr::without_provenance_mut(0x100);
const VALUES: usize = 0x1000;
const PROMISES: usize = 0x10_0000;
const TSFNS: usize = 0x20_0000;

pub fn with<R>(body: impl FnOnce(&mut Host) -> R) -> R {
    HOST.with_borrow_mut(body)
}

pub fn raw(index: usize) -> Raw {
    ptr::without_provenance_mut(VALUES + index)
}

fn index(value: Raw) -> usize {
    value.addr().wrapping_sub(VALUES)
}

impl Host {
    pub fn add(&mut self, value: Js) -> usize {
        self.values.push(value);
        self.values.len() - 1
    }

    fn plain(&self, value: Raw) -> Option<&Data> {
        match self.values.get(index(value)) {
            Some(Js::Plain(data)) => Some(data),
            _ => None,
        }
    }

    pub fn read(&mut self, value: Raw) -> Data {
        match self.values.get(index(value)) {
            Some(Js::Plain(data)) => data.clone(),
            Some(Js::External {
                data,
                length: Some(length),
                finalized: 0,
                ..
            }) => {
                // SAFETY: the addon gave `length` bytes at `data`, live until the finalizer runs.
                let bytes = unsafe { core::slice::from_raw_parts(data.cast::<u8>(), *length) };
                Data::Bytes(bytes.to_vec())
            }
            Some(Js::External { length: None, .. }) => Data::External,
            _ => {
                self.violations.push(format!("read the value {value:?}"));
                Data::Undefined
            }
        }
    }

    fn enter(&mut self, name: &'static str) -> c_int {
        let at = self.calls;
        self.calls = at.saturating_add(1);
        match self.fault {
            Some(Fault::Fail(nth, status)) if nth == at => {
                self.hit = Some(name);
                if status == PENDING_EXCEPTION {
                    self.pending = Some(Data::Text("the host threw".to_owned()));
                }
                status
            }
            Some(Fault::FailThrown(nth)) if nth == at => {
                self.hit = Some(name);
                self.pending = Some(Data::Text("the host threw".to_owned()));
                GENERIC_FAILURE
            }
            Some(Fault::FailNothingPending(nth)) if nth == at => {
                self.hit = Some(name);
                PENDING_EXCEPTION
            }
            _ => OK,
        }
    }

    fn lies(&mut self, name: &'static str, lie: impl Fn(Fault) -> bool) -> bool {
        let lies = self.fault.is_some_and(lie);
        if lies {
            self.hit = Some(name);
        }
        lies
    }
}

macro_rules! functions {
    ($($name:ident($host:ident $(, $arg:ident: $ty:ty)*) $body:block)*) => {
        $(
            #[unsafe(no_mangle)]
            unsafe extern "C" fn $name(env: *mut c_void $(, $arg: $ty)*) -> c_int {
                with(|$host| {
                    if env != ENV {
                        $host.violations.push(format!("{} has no environment", stringify!($name)));
                        return INVALID_ARG;
                    }
                    match $host.enter(stringify!($name)) {
                        OK => $body,
                        status => status,
                    }
                })
            }
        )*
    };
}

fn put<T>(out: *mut T, value: T) -> c_int {
    assert!(!out.is_null(), "the addon gives a place for each answer");
    // SAFETY: the addon passes a place for one `T`, which the sanitizer checks in a fuzz run.
    unsafe { out.write(value) };
    OK
}

fn bytes(data: *const c_char, length: usize) -> Vec<u8> {
    // SAFETY: the addon names `length` readable bytes, which the sanitizer checks in a fuzz run.
    unsafe { core::slice::from_raw_parts(data.cast::<u8>(), length) }.to_vec()
}

fn name_of(name: *const c_char) -> String {
    // SAFETY: the addon's names are NUL-terminated, which the sanitizer checks in a fuzz run.
    let name = unsafe { core::ffi::CStr::from_ptr(name) };
    name.to_string_lossy().into_owned()
}

#[repr(C)]
struct Property {
    utf8name: *const c_char,
    name: Raw,
    method: *mut c_void,
    getter: *mut c_void,
    setter: *mut c_void,
    value: Raw,
    attributes: c_int,
    data: *mut c_void,
}

fn set(host: &mut Host, object: Raw, name: String, value: Raw) -> c_int {
    let data = match host.values.get(index(value)) {
        Some(Js::Function(..)) => Data::Number(i64::try_from(index(value)).unwrap_or(0)),
        _ => host.read(value),
    };
    match host.values.get_mut(index(object)) {
        Some(Js::Plain(Data::Object(properties))) => {
            properties.push((name, data));
            OK
        }
        _ => OBJECT_EXPECTED,
    }
}

functions! {
    napi_create_function(host, name: *const c_char, length: usize, callback: Option<Callback>, data: *mut c_void, result: *mut Raw) {
        assert_ne!(bytes(name, length), b"", "a method has a name");
        let callback = callback.expect("a function has a callback");
        let function = host.add(Js::Function(callback, data));
        put(result, raw(function))
    }
    napi_get_cb_info(host, _info: *mut c_void, argc: *mut usize, argv: *mut Raw, _this: *mut Raw, data: *mut *mut c_void) {
        // SAFETY: the addon passes the room `argv` has.
        let room = unsafe { argc.read() };
        let undefined = host.add(Js::Plain(Data::Undefined));
        for at in 0..room {
            let value = host.arguments.get(at).copied().unwrap_or(undefined);
            // SAFETY: `at` is below the room the addon gave.
            unsafe { argv.add(at).write(raw(value)) };
        }
        let many = host.lies("napi_get_cb_info", |fault| fault == Fault::ManyArguments);
        put(argc, if many { usize::MAX } else { host.arguments.len() });
        put(data, host.data.unwrap_or_default())
    }
    napi_typeof(host, value: Raw, result: *mut c_int) {
        if host.lies("napi_typeof", |fault| fault == Fault::UnknownType) {
            return put(result, 77);
        }
        let kind = match host.values.get(index(value)) {
            Some(Js::Plain(data)) => data.kind(),
            Some(Js::External { length: None, .. }) => 8,
            Some(Js::External { .. }) => 6,
            Some(Js::Function(..)) => 7,
            None => return INVALID_ARG,
        };
        put(result, kind)
    }
    napi_get_undefined(host, result: *mut Raw) { put(result, raw(host.add(Js::Plain(Data::Undefined)))) }
    napi_get_boolean(host, value: bool, result: *mut Raw) { put(result, raw(host.add(Js::Plain(Data::Bool(value))))) }
    napi_create_uint32(host, value: u32, result: *mut Raw) { put(result, raw(host.add(Js::Plain(Data::Number(value.into()))))) }
    napi_create_object(host, result: *mut Raw) { put(result, raw(host.add(Js::Plain(Data::Object(Vec::new()))))) }
    napi_get_value_bool(host, value: Raw, result: *mut bool) {
        let Some(&Data::Bool(value)) = host.plain(value) else { return BOOLEAN_EXPECTED; };
        put(result, value)
    }
    napi_get_value_int64(host, value: Raw, result: *mut i64) {
        let Some(&Data::Number(value)) = host.plain(value) else { return NUMBER_EXPECTED; };
        put(result, value)
    }
    napi_get_value_uint32(host, value: Raw, result: *mut u32) {
        let Some(&Data::Number(value)) = host.plain(value) else { return NUMBER_EXPECTED; };
        let low = value.to_le_bytes();
        put(result, u32::from_le_bytes([low[0], low[1], low[2], low[3]]))
    }
    napi_get_value_string_utf8(host, value: Raw, buffer: *mut c_char, size: usize, result: *mut usize) {
        let Some(Data::Text(text)) = host.plain(value) else { return STRING_EXPECTED; };
        let text = text.clone().into_bytes();
        if buffer.is_null() {
            let length = match host.fault {
                Some(Fault::LongLength) => text.len() + 9,
                Some(Fault::HugeLength(length)) => length,
                _ => text.len(),
            };
            host.lies("napi_get_value_string_utf8", |fault| matches!(fault, Fault::LongLength | Fault::HugeLength(_)));
            return put(result, length);
        }
        let fits = text.len().min(size - 1);
        // SAFETY: the addon's buffer holds `size` bytes, one more than is copied.
        unsafe { ptr::copy_nonoverlapping(text.as_ptr().cast(), buffer, fits) };
        if fits > 0 && host.lies("napi_get_value_string_utf8", |fault| fault == Fault::BadText) {
            put(buffer.cast::<u8>(), 0xff);
        }
        let long = host.lies("napi_get_value_string_utf8", |fault| fault == Fault::LongWritten);
        put(result, if long { size + 3 } else { fits })
    }
    napi_create_string_utf8(host, text: *const c_char, length: usize, result: *mut Raw) {
        let text = String::from_utf8(bytes(text, length)).expect("the addon's strings are UTF-8");
        put(result, raw(host.add(Js::Plain(Data::Text(text)))))
    }
    napi_set_named_property(host, object: Raw, name: *const c_char, value: Raw) { set(host, object, name_of(name), value) }
    napi_define_properties(host, object: Raw, count: usize, properties: *const Property) {
        // SAFETY: the addon names `count` descriptors.
        let properties = unsafe { core::slice::from_raw_parts(properties, count) };
        if properties.iter().any(|property| property.attributes != ASSIGNED) {
            host.violations.push("defined a property that isn't writable, enumerable and configurable".to_owned());
        }
        properties.iter().map(|property| set(host, object, name_of(property.utf8name), property.value)).max().unwrap_or(OK)
    }
    napi_get_named_property(host, object: Raw, name: *const c_char, result: *mut Raw) {
        let name = name_of(name);
        let Some(Data::Object(properties)) = host.plain(object) else { return OBJECT_EXPECTED; };
        let found = properties.iter().find(|(known, _)| *known == name);
        let found = found.map_or(Data::Undefined, |(_, value)| value.clone());
        put(result, raw(host.add(Js::Plain(found))))
    }
    napi_get_typedarray_info(host, value: Raw, kind: *mut c_int, length: *mut usize, data: *mut *mut c_void, _buffer: *mut Raw, _offset: *mut usize) {
        let none = host.lies("napi_get_typedarray_info", |fault| fault == Fault::NoData);
        let huge = host.lies("napi_get_typedarray_info", |fault| fault == Fault::HugeArray);
        let (array, held) = match host.plain(value) {
            Some(Data::Bytes(held)) => (1, held),
            Some(Data::Words(held)) => (5, held),
            _ => return INVALID_ARG,
        };
        put(kind, array);
        put(length, if huge { usize::MAX } else { held.len() });
        put(data, if none { ptr::null_mut() } else { held.as_ptr().cast_mut().cast() })
    }
    napi_create_buffer(host, length: usize, _data: *mut *mut c_void, result: *mut Raw) {
        put(result, raw(host.add(Js::Plain(Data::Bytes(vec![0; length])))))
    }
    napi_create_buffer_copy(host, length: usize, data: *const c_void, _copy: *mut *mut c_void, result: *mut Raw) {
        put(result, raw(host.add(Js::Plain(Data::Bytes(bytes(data.cast(), length))))))
    }
    napi_create_external_buffer(host, length: usize, data: *mut c_void, finalize: Option<Finalize>, hint: *mut c_void, result: *mut Raw) {
        let finalize = finalize.expect("the addon frees its bytes");
        put(result, raw(host.add(Js::External { data, hint, finalize, tag: None, length: Some(length), finalized: 0 })))
    }
    napi_create_external(host, data: *mut c_void, finalize: Option<Finalize>, hint: *mut c_void, result: *mut Raw) {
        let finalize = finalize.expect("the addon frees its value");
        put(result, raw(host.add(Js::External { data, hint, finalize, tag: None, length: None, finalized: 0 })))
    }
    napi_get_value_external(host, value: Raw, result: *mut *mut c_void) {
        let null = host.lies("napi_get_value_external", |fault| fault == Fault::NullExternal);
        let Some(&Js::External { data, finalized, length: None, .. }) = host.values.get(index(value)) else { return INVALID_ARG; };
        if finalized != 0 {
            host.violations.push("a collected external was read".to_owned());
        }
        put(result, if null { ptr::null_mut() } else { data })
    }
    napi_type_tag_object(host, value: Raw, tag: *const [u64; 2]) {
        // SAFETY: the addon names one tag.
        let given = unsafe { tag.read() };
        let Some(Js::External { tag, .. }) = host.values.get_mut(index(value)) else { return INVALID_ARG; };
        *tag = Some(given.into());
        OK
    }
    napi_check_object_type_tag(host, value: Raw, tag: *const [u64; 2], result: *mut bool) {
        // SAFETY: the addon names one tag.
        let asked = unsafe { tag.read() };
        let Some(Js::External { tag, .. }) = host.values.get(index(value)) else { return INVALID_ARG; };
        put(result, *tag == Some(asked.into()))
    }
    napi_create_error(host, code: Raw, message: Raw, result: *mut Raw) {
        let (Data::Text(code), Data::Text(message)) = (host.read(code), host.read(message)) else { return STRING_EXPECTED; };
        put(result, raw(host.add(Js::Plain(Data::Error(code, message)))))
    }
    napi_throw(host, error: Raw) {
        let error = host.read(error);
        host.pending = Some(error);
        OK
    }
    napi_is_exception_pending(host, result: *mut bool) { put(result, host.pending.is_some()) }
    napi_get_and_clear_last_exception(host, result: *mut Raw) {
        let Some(error) = host.pending.take() else { return put(result, ptr::null_mut()); };
        put(result, raw(host.add(Js::Plain(error))))
    }
    napi_create_promise(host, deferred: *mut Raw, promise: *mut Raw) {
        host.promises.push(Vec::new());
        let at = host.promises.len() - 1;
        put(deferred, ptr::without_provenance_mut(PROMISES + at));
        put(promise, raw(host.add(Js::Plain(Data::Promise(at)))))
    }
    napi_resolve_deferred(host, deferred: Raw, value: Raw) { settle(host, deferred, value, true) }
    napi_reject_deferred(host, deferred: Raw, value: Raw) { settle(host, deferred, value, false) }
    napi_add_env_cleanup_hook(host, hook: Option<Hook>, arg: *mut c_void) {
        host.hooks.push((hook.expect("a hook"), arg.expose_provenance()));
        OK
    }
    napi_remove_env_cleanup_hook(host, _hook: Option<Hook>, arg: *mut c_void) {
        let before = host.hooks.len();
        host.hooks.retain(|(_, held)| *held != arg.addr());
        if host.hooks.len() + 1 != before {
            host.violations.push("an unknown hook was removed".to_owned());
        }
        OK
    }
}

fn settle(host: &mut Host, deferred: Raw, value: Raw, resolved: bool) -> c_int {
    let value = host.read(value);
    match host
        .promises
        .get_mut(deferred.addr().wrapping_sub(PROMISES))
    {
        Some(settled) => settled.push(Settled { resolved, value }),
        None => host.violations.push("settled no promise".to_owned()),
    }
    OK
}

#[unsafe(no_mangle)]
unsafe extern "C" fn napi_create_threadsafe_function(
    _env: *mut c_void,
    _function: Raw,
    _resource: Raw,
    resource_name: Raw,
    _max_queue_size: usize,
    initial_thread_count: usize,
    data: *mut c_void,
    finalize: Option<Finalize>,
    _context: *mut c_void,
    call_js: Option<CallJs>,
    result: *mut Raw,
) -> c_int {
    with(|host| {
        let status = host.enter("napi_create_threadsafe_function");
        if status != OK {
            return status;
        }
        assert!(matches!(host.plain(resource_name), Some(Data::Text(_))));
        host.tsfns.push(Tsfn {
            threads: u32::try_from(initial_thread_count).expect("a count"),
            queue: VecDeque::new(),
            closing: false,
            finalized: false,
            data,
            finalize: finalize.expect("the addon drops its count"),
            call_js: call_js.expect("the addon settles"),
        });
        put(
            result,
            ptr::without_provenance_mut(TSFNS + host.tsfns.len() - 1),
        )
    })
}

fn function<'a>(host: &'a mut Host, function: Raw, doing: &str) -> Option<&'a mut Tsfn> {
    let at = function.addr().wrapping_sub(TSFNS);
    let freed = host.tsfns.get(at).is_none_or(|tsfn| tsfn.finalized);
    if freed {
        let violation = format!("{doing} a threadsafe function that is gone");
        host.violations.push(violation);
        return None;
    }
    host.tsfns.get_mut(at)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn napi_call_threadsafe_function(
    raw: Raw,
    data: *mut c_void,
    _mode: c_int,
) -> c_int {
    with(|host| {
        let status = host.enter("napi_call_threadsafe_function");
        let Some(tsfn) = function(host, raw, "called") else {
            return INVALID_ARG;
        };
        if status == CLOSING || tsfn.closing {
            tsfn.closing = true;
            tsfn.threads = tsfn.threads.saturating_sub(1);
            return CLOSING;
        }
        if status == OK {
            tsfn.queue.push_back(data);
        }
        status
    })
}

#[unsafe(no_mangle)]
unsafe extern "C" fn napi_release_threadsafe_function(raw: Raw, mode: c_int) -> c_int {
    with(|host| {
        let Some(tsfn) = function(host, raw, "released") else {
            return INVALID_ARG;
        };
        if tsfn.threads == 0 {
            return INVALID_ARG;
        }
        tsfn.threads -= 1;
        tsfn.closing |= mode == 1 || tsfn.threads == 0;
        OK
    })
}

pub fn call(callback: Callback) -> Option<usize> {
    // SAFETY: the callback is the addon's, called as Node does.
    let value = unsafe { callback(ENV, ptr::without_provenance_mut(0x200)) };
    (!value.is_null()).then(|| index(value))
}

fn finalize(at: usize, env: *mut c_void, drain_first: bool) {
    let (finalize, data, call_js) = with(|host| {
        let tsfn = &mut host.tsfns[at];
        (tsfn.finalize, tsfn.data, tsfn.call_js)
    });
    let drain = || {
        while let Some(queued) = with(|host| host.tsfns[at].queue.pop_front()) {
            // SAFETY: each item is delivered once.
            unsafe { call_js(ptr::null_mut(), ptr::null_mut(), ptr::null_mut(), queued) };
        }
    };
    if drain_first {
        drain();
    }
    // SAFETY: the finalizer runs once, since `finalized` is set below.
    unsafe { finalize(env, data, ptr::null_mut()) };
    drain();
    with(|host| host.tsfns[at].finalized = true);
}

pub fn turn(drain_first: bool) {
    let count = with(|host| host.tsfns.len());
    for at in 0..count {
        let next = with(|host| {
            let tsfn = &mut host.tsfns[at];
            let queued = if tsfn.closing {
                None
            } else {
                tsfn.queue.pop_front()
            };
            queued.map(|queued| (tsfn.call_js, queued))
        });
        if let Some((call_js, queued)) = next {
            // SAFETY: each item is delivered once, with the environment.
            unsafe { call_js(ENV, ptr::null_mut(), ptr::null_mut(), queued) };
        }
        if with(|host| host.tsfns[at].closing && !host.tsfns[at].finalized) {
            finalize(at, ENV, drain_first);
        }
    }
}

pub fn collect(at: usize) {
    let held = with(|host| match host.values.get_mut(at) {
        Some(Js::External {
            data,
            hint,
            finalize,
            finalized,
            ..
        }) if *finalized == 0 => {
            *finalized += 1;
            Some((*finalize, *data, *hint))
        }
        _ => None,
    });
    if let Some((finalize, data, hint)) = held {
        // SAFETY: the finalizer runs once, with what the addon gave.
        unsafe { finalize(ENV, data, hint) };
    }
}

pub fn tear_down(drain_first: bool, with_env: bool) {
    while let Some((hook, arg)) = with(|host| host.hooks.pop()) {
        // SAFETY: the hook runs once, with its own argument.
        unsafe { hook(ptr::with_exposed_provenance_mut(arg)) };
    }
    let env = if with_env { ENV } else { ptr::null_mut() };
    for at in 0..with(|host| host.tsfns.len()) {
        if !with(|host| host.tsfns[at].finalized) {
            finalize(at, env, drain_first);
        }
    }
    for at in 0..with(|host| host.values.len()) {
        collect(at);
    }
    with(|host| host.torn_down = true);
}

pub fn functions_open(host: &Host) -> usize {
    host.tsfns
        .iter()
        .filter(|tsfn| !tsfn.closing && !tsfn.finalized)
        .count()
}

pub fn functions_left(host: &Host) -> usize {
    host.tsfns.iter().filter(|tsfn| !tsfn.finalized).count()
}
