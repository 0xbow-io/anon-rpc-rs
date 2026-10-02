//! The JSON that crosses the ABI, parsed and rendered by `anon-rpc-wire`.

use std::sync::Arc;

use anon_rpc::{Body, TorConfig};
use anon_rpc_wire::{LogEntry, RequestHead, ResponseHead, TorInit, parse};
use http::Request;

use crate::{
    error::AbiError,
    handles::{Object, insert},
    operation::{Done, ResponseBody},
};

pub(crate) fn tor_config(bytes: &[u8]) -> Result<TorConfig, AbiError> {
    Ok(parse::<TorInit>(bytes, "Tor configuration")?.config())
}

pub(crate) fn request(head: &[u8], body: Body) -> Result<Request<Body>, AbiError> {
    Ok(parse::<RequestHead>(head, "request head")?.request(body)?)
}

/// The JSON result of a finished operation.
pub(crate) fn render(done: Done) -> Vec<u8> {
    match done {
        Done::Ready => b"null".to_vec(),
        Done::Log(entry) => anon_rpc_wire::render(&LogEntry::new(&entry)),
        Done::Response(response) => {
            let (parts, body) = response.into_parts();
            let body = insert(Object::Body(Arc::new(ResponseBody::new(body))));
            anon_rpc_wire::render(&ResponseHead::new(&parts, body))
        }
    }
}
