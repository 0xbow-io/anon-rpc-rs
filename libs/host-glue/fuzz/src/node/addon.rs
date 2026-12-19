#![expect(
    clippy::disallowed_methods,
    reason = "the addon's state is its thread's own, and it panics without a message"
)]

use core::ffi::c_void;
use std::cell::{Cell, RefCell};

use node_api::{
    Buffer, Deferred, Env, External, JsResult, Method, Promise, Tagged, Thrown, ToJs, Value,
    deferred, js_object, method,
};

js_object! {
    pub struct Point {
        pub x as "x": u32,
        pub name as "name": String,
        pub flag as "flag": bool,
    }
}

js_object! {
    pub struct Answer {
        pub x as "x": u32,
        pub name as "name": String,
    }
}

pub struct Held(pub u32);

impl Tagged for Held {
    const TAG: (u64, u64) = (0x5eed, 1);
}

pub struct Other;

impl Tagged for Other {
    const TAG: (u64, u64) = (0x5eed, 2);
}

thread_local! {
    static DROPS: Cell<u32> = const { Cell::new(0) };
    static WAITING: RefCell<Vec<Deferred>> = const { RefCell::new(Vec::new()) };
}

impl Drop for Held {
    fn drop(&mut self) {
        DROPS.set(DROPS.get() + 1);
    }
}

pub fn drops() -> u32 {
    DROPS.take()
}

pub const THROWN: &str = "the addon threw";
pub const PANICKED: &str = "the addon panicked";

fn text(text: String) -> String {
    text
}

fn bytes(bytes: Vec<u8>) -> Buffer {
    Buffer(bytes)
}

fn numbers(a: u32, b: i64, flag: bool, skipped: Option<u32>) -> u32 {
    let b = u32::from(b < 0);
    (a ^ b ^ (u32::from(flag) << 1)).wrapping_add(skipped.unwrap_or(5))
}

fn object(point: Point) -> Answer {
    Answer {
        x: point.x ^ u32::from(point.flag),
        name: point.name,
    }
}

fn hold(value: u32) -> External<Held> {
    External(Held(value))
}

fn held(env: Env, value: Value) -> JsResult<u32> {
    External::<Held>::with(env, value, |held| held.0)
}

fn other(env: Env, value: Value) -> JsResult<bool> {
    if value.is_string(env)? {
        return Ok(false);
    }
    External::<Other>::with(env, value, |_| true)
}

fn throws() -> JsResult<()> {
    Err(Thrown::generic(THROWN))
}

pub fn panics() {
    std::panic::resume_unwind(Box::new(PANICKED));
}

fn later(env: Env) -> JsResult<Promise> {
    let (worker, promise) = deferred(env)?;
    WAITING.with_borrow_mut(|waiting| waiting.push(worker));
    Ok(promise)
}

pub static METHODS: [Method; 10] = [
    method!("text" => text(String)),
    method!("bytes" => bytes(Vec<u8>)),
    method!("numbers" => numbers(u32, i64, bool, Option<u32>)),
    method!("object" => object(Point)),
    method!("hold" => hold(u32)),
    method!("held" => env held(Value)),
    method!("other" => env other(Value)),
    method!("throws" => throws()),
    method!("panics" => panics()),
    method!("later" => env later()),
];

fn lists() -> [&'static [Method]; 1] {
    [&METHODS]
}

node_api::module!(lists);

#[expect(
    unsafe_code,
    reason = "the harness stands in for Node, which calls the entry point"
)]
pub fn load(env: *mut c_void, exports: *mut c_void) -> bool {
    // SAFETY: the host takes its own environment and the exports it made.
    let answer = unsafe { napi_register_module_v1(env.cast(), exports.cast()) };
    !answer.is_null()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    Text,
    Throws,
    Panics,
    Drops,
}

struct Panics;

impl ToJs for Panics {
    fn to_js(self, _env: Env) -> JsResult<Value> {
        std::panic::resume_unwind(Box::new(PANICKED))
    }
}

pub fn end(at: usize, end: End) {
    let worker = WAITING.with_borrow_mut(|waiting| waiting.remove(at));
    match end {
        End::Text => worker.resolve(THROWN.to_owned()),
        End::Throws => worker.resolve(throws()),
        End::Panics => worker.resolve(Panics),
        End::Drops => drop(worker),
    }
}

pub fn close() {
    assert_eq!(WAITING.take().len(), 0);
}
