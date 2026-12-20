#![expect(
    unsafe_code,
    reason = "the glue calls each export by its unmangled name, which `#[unsafe(no_mangle)]` keeps; \
              the module has no `unsafe` block"
)]

use alloc::vec::Vec;

use anon_rpc_tor::rng::SEED_LEN;
use wasm_abi::{Handles, Table, Thrown, finish, take_bytes, take_string};

use crate::bootstrap;
use crate::codec;
use crate::driver::{Driver, Event, StorageError, StreamId};
use crate::gateway::Gateway;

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
        DRIVERS.add(Driver::new(gateways, &seed, time_ms(now_ms)?))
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
pub extern "C" fn tor_directory_verify(
    ptr: usize,
    len: usize,
    archive_len: u32,
    now_ms: f64,
) -> u32 {
    finish(|| {
        let packed = take_bytes(ptr, len)?;
        let archive = bootstrap::unpack(&packed, archive_len)
            .map_err(|error| Thrown::new("directory", alloc::format!("{error:?}")))?;
        drop(packed);
        let unix_s = time_ms(now_ms)? / crate::driver::MS_PER_S;
        let directory = bootstrap::verify_archive(archive, unix_s)
            .map_err(|error| Thrown::new("directory", alloc::format!("{error:?}")))?;
        let summary = directory.summary;
        Ok(alloc::format!(
            "{} {} {} {}",
            summary.certs,
            summary.relays,
            summary.microdescs,
            summary.valid_until_s
        ))
    })
}
