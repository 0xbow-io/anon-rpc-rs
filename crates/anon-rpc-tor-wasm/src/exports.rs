#![expect(
    unsafe_code,
    reason = "the glue calls each export by its unmangled name, which `#[unsafe(no_mangle)]` keeps; \
              the module has no `unsafe` block"
)]

use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;

use anon_rpc_tor::rng::SEED_LEN;
use wasm_abi::{Handles, Table, Thrown, finish, take_bytes, take_string};

use crate::codec;
use crate::driver::{self, CallId, Driver, Event, StorageError, StreamId};
use crate::gateway::Gateway;
use crate::http::{self, Request, Scheme};
use crate::provider;

thread_local! {
    static DRIVERS: Handles<Driver> = const { Handles::new("Tor bundle driver") };
}

const LOADED_ABSENT: u32 = 0;
const LOADED_PRESENT: u32 = 1;

const TIME_MS_MAX: f64 = 9_007_199_254_740_991.0;

#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    reason = "the value is checked to be a whole number in u64's range first"
)]
fn time_ms(now_ms: f64) -> Result<u64, Thrown> {
    if !(0.0..=TIME_MS_MAX).contains(&now_ms) || now_ms.fract() != 0.0 {
        return Err(Thrown::plain(
            "the time is not a whole number of milliseconds",
        ));
    }
    Ok(now_ms as u64)
}

fn handle_event(driver: u32, now_ms: f64, event: Event) -> u32 {
    finish(|| {
        let now_ms = time_ms(now_ms)?;
        DRIVERS.using(driver, |driver| {
            driver.handle(now_ms, event);
            Ok(())
        })
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn tor_bundle_new(
    seed_ptr: usize,
    seed_len: usize,
    gateways_ptr: usize,
    gateways_len: usize,
    now_ms: f64,
) -> u32 {
    finish(|| {
        let seed = take_bytes(seed_ptr, seed_len)?;
        let gateways = take_string(gateways_ptr, gateways_len)?;
        let seed: [u8; SEED_LEN] = seed
            .as_slice()
            .try_into()
            .map_err(|_| Thrown::plain("the seed has the wrong length"))?;
        let addresses: Vec<&str> = gateways.split('\n').collect();
        let gateways = Gateway::list(&addresses).map_err(|error| {
            Thrown::new("bad-config", alloc::format!("config.gateways: {error:?}"))
        })?;
        DRIVERS.add(Driver::new(
            gateways,
            &provider::HOST,
            &seed,
            time_ms(now_ms)?,
        ))
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn tor_bundle_free(driver: u32) {
    DRIVERS.release(driver);
}

#[unsafe(no_mangle)]
pub extern "C" fn tor_bundle_poll(driver: u32) -> u32 {
    finish(|| {
        DRIVERS.using(driver, |driver| {
            Ok(driver.poll().map(codec::encode).unwrap_or_default())
        })
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn tor_bundle_tick(driver: u32, now_ms: f64) -> u32 {
    handle_event(driver, now_ms, Event::Tick)
}

#[unsafe(no_mangle)]
pub extern "C" fn tor_bundle_opened(driver: u32, now_ms: f64, stream: StreamId) -> u32 {
    handle_event(driver, now_ms, Event::Opened { stream })
}

#[unsafe(no_mangle)]
pub extern "C" fn tor_bundle_open_failed(driver: u32, now_ms: f64, stream: StreamId) -> u32 {
    handle_event(driver, now_ms, Event::OpenFailed { stream })
}

#[unsafe(no_mangle)]
pub extern "C" fn tor_bundle_received(
    driver: u32,
    now_ms: f64,
    stream: StreamId,
    ptr: usize,
    len: usize,
) -> u32 {
    match take_bytes(ptr, len) {
        Ok(bytes) => handle_event(driver, now_ms, Event::Received { stream, bytes }),
        Err(thrown) => finish(|| Err::<(), _>(thrown)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn tor_bundle_ended(driver: u32, now_ms: f64, stream: StreamId) -> u32 {
    handle_event(driver, now_ms, Event::Ended { stream })
}

#[unsafe(no_mangle)]
pub extern "C" fn tor_bundle_reset(driver: u32, now_ms: f64, stream: StreamId) -> u32 {
    handle_event(driver, now_ms, Event::Reset { stream })
}

fn loaded_result(
    status: u32,
    ptr: usize,
    len: usize,
) -> Result<Result<Option<Vec<u8>>, StorageError>, Thrown> {
    match status {
        LOADED_ABSENT => Ok(Ok(None)),
        LOADED_PRESENT if len > driver::STORED_VALUE_LEN_MAX => {
            drop(take_bytes(ptr, len)?);
            Ok(Err(StorageError))
        }
        LOADED_PRESENT => Ok(Ok(Some(take_bytes(ptr, len)?))),
        _ => Ok(Err(StorageError)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn tor_bundle_loaded(
    driver: u32,
    now_ms: f64,
    key_ptr: usize,
    key_len: usize,
    status: u32,
    ptr: usize,
    len: usize,
) -> u32 {
    let event = take_string(key_ptr, key_len).and_then(|key| {
        let result = loaded_result(status, ptr, len)?;
        Ok(Event::Loaded { key, result })
    });
    match event {
        Ok(event) => handle_event(driver, now_ms, event),
        Err(thrown) => finish(|| Err::<(), _>(thrown)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn tor_bundle_stored(
    driver: u32,
    now_ms: f64,
    key_ptr: usize,
    key_len: usize,
    stored: u32,
) -> u32 {
    match take_string(key_ptr, key_len) {
        Ok(key) => {
            let result = if stored == 1 {
                Ok(())
            } else {
                Err(StorageError)
            };
            handle_event(driver, now_ms, Event::Stored { key, result })
        }
        Err(thrown) => finish(|| Err::<(), _>(thrown)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn tor_directory_load(
    ptr: usize,
    len: usize,
    archive_len: u32,
    seed_ptr: usize,
    seed_len: usize,
    now_ms: f64,
) -> u32 {
    finish(|| {
        let packed = take_bytes(ptr, len)?;
        let seed = take_bytes(seed_ptr, seed_len)?;
        let seed: [u8; SEED_LEN] = seed
            .as_slice()
            .try_into()
            .map_err(|_| Thrown::plain("the seed has the wrong length"))?;
        let outcome = driver::load_directory(
            &packed,
            archive_len,
            &provider::HOST,
            &seed,
            time_ms(now_ms)?,
        );
        outcome.map_err(|text| Thrown::new("directory", text))
    })
}

const SCHEME_HTTP: u32 = 0;
const SCHEME_HTTPS: u32 = 1;
const ISOLATION_PRESENT: u32 = 1;

pub struct FetchArgs {
    method: (usize, usize),
    scheme: u32,
    host: (usize, usize),
    port: u32,
    authority: (usize, usize),
    target: (usize, usize),
    headers: (usize, usize),
    body: (usize, usize),
}

fn request(args: &FetchArgs) -> Result<Result<Box<Request>, http::FetchError>, Thrown> {
    let method = take_string(args.method.0, args.method.1)?;
    let host = take_string(args.host.0, args.host.1)?;
    let authority = take_string(args.authority.0, args.authority.1)?;
    let target = take_string(args.target.0, args.target.1)?;
    let headers = take_bytes(args.headers.0, args.headers.1)?;
    let body = take_bytes(args.body.0, args.body.1)?;
    let scheme = match args.scheme {
        SCHEME_HTTP => Scheme::Http,
        SCHEME_HTTPS => Scheme::Https,
        _ => return Ok(Err(http::FetchError::BadHost)),
    };
    let Ok(port) = u16::try_from(args.port) else {
        return Ok(Err(http::FetchError::BadHost));
    };
    Ok(http::decode_headers(&headers).map(|headers| {
        Box::new(Request {
            method,
            scheme,
            host,
            port,
            authority,
            target,
            headers,
            body,
        })
    }))
}

#[unsafe(no_mangle)]
pub extern "C" fn tor_bundle_fetch(
    driver: u32,
    now_ms: f64,
    call: CallId,
    method_ptr: usize,
    method_len: usize,
    scheme: u32,
    host_ptr: usize,
    host_len: usize,
    port: u32,
    authority_ptr: usize,
    authority_len: usize,
    target_ptr: usize,
    target_len: usize,
    headers_ptr: usize,
    headers_len: usize,
    body_ptr: usize,
    body_len: usize,
    isolation_status: u32,
    isolation_ptr: usize,
    isolation_len: usize,
) -> u32 {
    let args = FetchArgs {
        method: (method_ptr, method_len),
        scheme,
        host: (host_ptr, host_len),
        port,
        authority: (authority_ptr, authority_len),
        target: (target_ptr, target_len),
        headers: (headers_ptr, headers_len),
        body: (body_ptr, body_len),
    };
    let isolation = if isolation_status == ISOLATION_PRESENT {
        take_string(isolation_ptr, isolation_len).map(Some)
    } else {
        Ok(None::<String>)
    };
    match request(&args).and_then(|request| Ok((request, isolation?))) {
        Ok((request, isolation)) => handle_event(
            driver,
            now_ms,
            Event::Fetch {
                call,
                request,
                isolation,
            },
        ),
        Err(thrown) => finish(|| Err::<(), _>(thrown)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn tor_bundle_cancel(driver: u32, now_ms: f64, call: CallId) -> u32 {
    handle_event(driver, now_ms, Event::Cancel { call })
}

#[unsafe(no_mangle)]
pub extern "C" fn tor_bundle_read(driver: u32, now_ms: f64, call: CallId, bytes: u32) -> u32 {
    let bytes = u64::from(bytes);
    handle_event(driver, now_ms, Event::Read { call, bytes })
}
