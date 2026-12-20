use std::sync::Arc;

use anon_rpc::{Body, Error, Request, TorConfig};
use anon_rpc_wire::{
    BufferedRequest, BufferedResponse, HttpProviderInit, LogEntry, NO_BUNDLE_HOST, PoolGroup,
    PoolInit, ProviderRequest, ProviderResponse, ReplacingInit, RequestHead, ResponseHead, RpcCall,
    SpecifierInit, TorInit, Value, WorkerSettings, parse,
};

use crate::{
    error::AbiError,
    handles::{Object, insert},
    operation::{Done, ResponseBody},
};

pub(crate) fn tor_config(bytes: &[u8]) -> Result<TorConfig, AbiError> {
    let config = parse::<TorInit>(bytes, "Tor configuration")?.config();
    #[cfg(target_os = "ios")]
    crate::exclude_from_backup(&config.state_dir)?;
    Ok(config)
}
pub(crate) fn worker_init(bytes: &[u8]) -> Result<(), AbiError> {
    parse::<SpecifierInit>(bytes, "worker init")?;
    Err(AbiError::unsupported(NO_BUNDLE_HOST))
}
pub(crate) fn bundle_init(bytes: &[u8]) -> Result<(), AbiError> {
    parse::<WorkerSettings>(bytes, "bundle init")?;
    Err(AbiError::unsupported(NO_BUNDLE_HOST))
}

pub(crate) fn replacing_init(bytes: &[u8]) -> Result<ReplacingInit, AbiError> {
    Ok(parse(bytes, "replacing worker init")?)
}

pub(crate) fn pool_init(bytes: &[u8]) -> Result<PoolInit, AbiError> {
    Ok(parse(bytes, "pool init")?)
}

pub(crate) fn pool_group(bytes: &[u8]) -> Result<PoolGroup, AbiError> {
    Ok(parse(bytes, "pool group")?)
}

pub(crate) fn provider_response(
    bytes: &[u8],
) -> Result<Result<serde_json::Value, Error>, AbiError> {
    let response = parse::<ProviderResponse>(bytes, "provider response")?.into_result();
    Ok(response.map(|result| to_rpc(&result)))
}

pub(crate) fn to_rpc(value: &Value) -> serde_json::Value {
    serde_json::from_slice(&anon_rpc_wire::render(value)).unwrap_or(serde_json::Value::Null)
}

pub(crate) fn from_rpc(value: &serde_json::Value) -> Value {
    parse(value.to_string().as_bytes(), "RPC value").unwrap_or(Value::Null)
}

pub(crate) fn request(head: &[u8], body: Body) -> Result<Request, AbiError> {
    Ok(parse::<RequestHead>(head, "request head")?.request(body)?)
}

pub(crate) fn buffered_request(bytes: &[u8]) -> Result<Request, AbiError> {
    Ok(parse::<BufferedRequest>(bytes, "buffered request")?.request()?)
}

pub(crate) fn http_provider_url(bytes: &[u8]) -> Result<String, AbiError> {
    Ok(parse::<HttpProviderInit>(bytes, "HTTP provider init")?.url)
}

pub(crate) fn rpc_call(bytes: &[u8]) -> Result<RpcCall, AbiError> {
    Ok(parse(bytes, "RPC call")?)
}

pub(crate) fn render(done: Done) -> Vec<u8> {
    match done {
        Done::Ready => b"null".to_vec(),
        Done::Log(entry) => anon_rpc_wire::render(&LogEntry::new(&entry)),
        Done::Response(response) => {
            let (parts, body) = response.into_parts();
            let body = insert(Object::Body(Arc::new(ResponseBody::new(body))));
            anon_rpc_wire::render(&ResponseHead::new(&parts, body))
        }
        Done::Buffered(parts, body) => anon_rpc_wire::render(&BufferedResponse::new(&parts, &body)),
        Done::ProviderRequest { id, method, params } => {
            anon_rpc_wire::render(&ProviderRequest { id, method, params })
        }
        Done::RpcResult(result) => anon_rpc_wire::render(&result),
    }
}
