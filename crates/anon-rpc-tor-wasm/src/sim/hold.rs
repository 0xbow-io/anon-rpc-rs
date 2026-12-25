use std::boxed::Box;
use std::collections::BTreeMap;
use std::format;
use std::rc::Rc;
use std::string::{String, ToString};
use std::vec::Vec;

use anon_rpc_tor::client::StreamId;
use anon_rpc_tor::kind::Kind;

use crate::driver::{Action, CallId};
use crate::http::{FetchError, Request, Scheme};
use crate::known::KnownChains;
use crate::provider;
use crate::route::{Order, Router, UNREAD_BYTES_MAX};

pub const CROWD_CALLS: u32 = 4;
pub const CROWD_BODY_BYTES: usize = 512 * 1024;
pub const CROWD_HELD_BYTES_MAX: usize = 1 << 20;
pub const CROWD_PIECE_BYTES: usize = 4_096;
const ORDERS_MAX: usize = 4_096;
const CROWD_PORT: u16 = 8_080;

#[derive(Debug, Default)]
struct Seen {
    streams: BTreeMap<CallId, StreamId>,
    bodies: BTreeMap<CallId, usize>,
    failed: BTreeMap<CallId, FetchError>,
    paced: Vec<StreamId>,
}

fn request(call: CallId) -> Request {
    Request {
        method: "GET".to_string(),
        scheme: Scheme::Http,
        host: "crowd.test".to_string(),
        port: CROWD_PORT,
        authority: format!("crowd.test:{CROWD_PORT}"),
        target: format!("/{call}"),
        headers: Vec::new(),
        body: Vec::new(),
    }
}

fn answer(call: CallId) -> Vec<u8> {
    let mut bytes =
        format!("HTTP/1.1 200 OK\r\nContent-Length: {CROWD_BODY_BYTES}\r\n\r\n").into_bytes();
    let fill = u8::try_from(call % 251).unwrap_or(0);
    bytes.resize(bytes.len() + CROWD_BODY_BYTES, fill);
    bytes
}

fn settle(router: &mut Router, seen: &mut Seen, mut out: Vec<Action>) -> Result<(), String> {
    for _ in 0..ORDERS_MAX {
        for action in core::mem::take(&mut out) {
            match action {
                Action::Body { call, bytes } => {
                    *seen.bodies.entry(call).or_default() += bytes.len();
                }
                Action::CallFailed { call, error, .. } => {
                    seen.failed.insert(call, error);
                }
                _ => {}
            }
        }
        let Some(order) = router.take_order() else {
            return Ok(());
        };
        match order {
            Order::Open { call, .. } => {
                let stream = StreamId(call + 1);
                seen.streams.insert(call, stream);
                router.opened(call, stream, &mut out);
                router.connected(stream);
            }
            Order::Start(call) => router.start(call, &mut out),
            Order::Pace(stream) => seen.paced.push(stream),
            Order::Write(..) | Order::Read(..) | Order::Release(_) => {}
        }
    }
    Err(String::from("the router never ran out of orders"))
}

fn deliver(router: &mut Router, seen: &mut Seen, call: CallId) -> Result<(), String> {
    let stream = *seen
        .streams
        .get(&call)
        .ok_or_else(|| format!("call {call} opened no stream"))?;
    for piece in answer(call).chunks(CROWD_PIECE_BYTES) {
        if seen.failed.contains_key(&call) {
            break;
        }
        let mut out = Vec::new();
        router.data(stream, piece, &mut out);
        settle(router, seen, out)?;
        if router.held_bytes() > CROWD_HELD_BYTES_MAX {
            return Err(format!(
                "the router held {} bytes, past its bound {CROWD_HELD_BYTES_MAX}",
                router.held_bytes()
            ));
        }
    }
    Ok(())
}

fn judge(seen: &Seen) -> Result<(), String> {
    let newest = CROWD_CALLS - 1;
    let internal = FetchError::Lost(Kind::Internal);
    if let Some((call, error)) = seen.failed.iter().find(|(_, error)| **error != internal) {
        return Err(format!("call {call} failed with {error:?}"));
    }
    let ended: Vec<CallId> = seen.failed.keys().copied().collect();
    if ended.is_empty() {
        return Err(String::from(
            "no call failed though the crowd passed the bound",
        ));
    }
    if ended.contains(&newest) {
        return Err(format!(
            "the newest call failed under pressure, with {ended:?}"
        ));
    }
    if ended
        .iter()
        .zip(0..)
        .any(|(call, expected)| *call != expected)
    {
        return Err(format!(
            "the calls that failed skip an older one: {ended:?}"
        ));
    }
    if seen.paced.len() < usize::try_from(CROWD_CALLS).unwrap_or(0) {
        return Err(format!(
            "only {} of {CROWD_CALLS} unread calls paced",
            seen.paced.len()
        ));
    }
    let unread_bytes_max = usize::try_from(UNREAD_BYTES_MAX).unwrap_or(usize::MAX);
    let short = (0..CROWD_CALLS)
        .filter(|call| !ended.contains(call))
        .find(|call| seen.bodies.get(call).copied().unwrap_or(0) < unread_bytes_max);
    if let Some(call) = short {
        return Err(format!("call {call} was handed less than its read mark"));
    }
    Ok(())
}

pub fn judge_crowd() -> Result<(), String> {
    let mut router = Router::new(&provider::SIM, Rc::new(KnownChains::default()), 0);
    router.held_bytes_max = CROWD_HELD_BYTES_MAX;
    let mut seen = Seen::default();
    for call in 0..CROWD_CALLS {
        let mut out = Vec::new();
        router.fetch(call, Box::new(request(call)), u64::from(call), &mut out);
        settle(&mut router, &mut seen, out)?;
    }
    for call in 0..CROWD_CALLS {
        deliver(&mut router, &mut seen, call)?;
    }
    judge(&seen).map_err(|why| format!("crowd: {why}"))
}
