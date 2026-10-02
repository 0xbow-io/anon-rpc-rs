//! The JSON that crosses anon-rpc's native bindings, the C ABI and the
//! Node add-on, and the [`catalog`] that describes it.
//!
//! This crate's serde types are the reference codec: the C ABI and the Node
//! add-on parse and render every document through them. Each lane's own
//! codec is generated from the catalog by `cargo xtask generate`, and the
//! tests hold these types to the catalog and every codec to the shared
//! conformance cases in `conformance/`.

pub mod catalog;
mod tagged;

#[cfg(test)]
mod tests;

use std::{fmt, path::PathBuf, sync::Arc};

use anon_rpc::{
    Address, Body, BundleInit, ErrorCode, ResponseUrl, RpcProvider, TorConfig, WorkerInit,
};
use http::{HeaderMap, HeaderName, HeaderValue, Method, Request, response::Parts};
use serde::{Deserialize, Deserializer, Serialize, de::DeserializeOwned};
use serde_json::Value;

pub use tagged::{log_arg, log_arg_json, value, value_json};

/// A document that its type refuses, or a value that the library refuses.
/// The message names the position of a fault and never the input, which can
/// carry credentials.
#[derive(Clone, Debug)]
pub struct WireError {
    code: ErrorCode,
    message: String,
}

impl WireError {
    pub(crate) fn unsupported(message: impl Into<String>) -> Self {
        Self {
            code: ErrorCode::Unsupported,
            message: message.into(),
        }
    }

    /// The reason for the failure.
    pub fn code(&self) -> ErrorCode {
        self.code
    }

    /// A diagnostic message.
    pub fn message(&self) -> &str {
        &self.message
    }
}

impl fmt::Display for WireError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for WireError {}

impl From<anon_rpc::Error> for WireError {
    fn from(error: anon_rpc::Error) -> Self {
        Self {
            code: error.code(),
            message: error.to_string(),
        }
    }
}

/// Parse `bytes` as `T`, a document called `what` in an error.
pub fn parse<T: DeserializeOwned>(bytes: &[u8], what: &str) -> Result<T, WireError> {
    serde_json::from_slice(bytes).map_err(|error| {
        WireError::unsupported(format!(
            "invalid {what} JSON at line {}, column {}",
            error.line(),
            error.column()
        ))
    })
}

/// The JSON of `document`.
pub fn render<T: Serialize>(document: &T) -> Vec<u8> {
    serde_json::to_vec(document).expect("a wire document always renders")
}

/// Deserialize a field that may be absent as `None` and present, even as
/// `null`, as `Some`.
fn present<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Option<Value>, D::Error> {
    Value::deserialize(deserializer).map(Some)
}

/// The redirect mode of a request.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Redirect {
    #[default]
    Follow,
    Manual,
    Error,
}

impl From<Redirect> for anon_rpc::Redirect {
    fn from(redirect: Redirect) -> Self {
        match redirect {
            Redirect::Follow => Self::Follow,
            Redirect::Manual => Self::Manual,
            Redirect::Error => Self::Error,
        }
    }
}

/// The severity of a log entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum LogLevel {
    Debug,
    Info,
    Warn,
    Error,
}

/// One log entry of a worker, its arguments tagged.
#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct LogEntry {
    pub level: LogLevel,
    pub args: Vec<Value>,
}

impl LogEntry {
    pub fn new(entry: &anon_rpc::LogEntry) -> Self {
        Self {
            level: match entry.level {
                anon_rpc::LogLevel::Debug => LogLevel::Debug,
                anon_rpc::LogLevel::Info => LogLevel::Info,
                anon_rpc::LogLevel::Warn => LogLevel::Warn,
                anon_rpc::LogLevel::Error => LogLevel::Error,
            },
            args: entry.args.iter().map(log_arg_json).collect(),
        }
    }
}

/// The configuration of `anon_rpc_worker_tor`.
#[derive(Clone, Debug, Default, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct TorInit {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub state_dir: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cache_dir: Option<String>,
}

impl TorInit {
    /// The Tor configuration, an absent directory at its default.
    pub fn config(self) -> TorConfig {
        let default = TorConfig::default();
        TorConfig {
            state_dir: self.state_dir.map_or(default.state_dir, PathBuf::from),
            cache_dir: self.cache_dir.map_or(default.cache_dir, PathBuf::from),
        }
    }
}

/// The configuration of `anon_rpc_worker_from_bundle`.
#[derive(Clone, Debug, Default, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct WorkerSettings {
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub config: Option<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub storage_dir: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub allow_private_networks: Option<bool>,
}

impl WorkerSettings {
    /// The bundle constructor's options.
    pub fn bundle_init(self) -> Result<BundleInit, WireError> {
        let mut init = BundleInit::default();
        init.config = self.config.as_ref().map(value).transpose()?;
        if let Some(dir) = self.storage_dir {
            init.storage_dir = dir.into();
        }
        init.allow_private_networks = self.allow_private_networks.unwrap_or(false);
        Ok(init)
    }
}

/// The configuration of `anon_rpc_worker_new`.
#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SpecifierInit {
    pub address: String,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub config: Option<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub storage_dir: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub allow_private_networks: Option<bool>,
}

impl SpecifierInit {
    /// The specifier constructor's options, reading through `provider`.
    pub fn worker_init(self, provider: Arc<dyn RpcProvider>) -> Result<WorkerInit, WireError> {
        let address: Address = self.address.parse()?;
        let mut init = WorkerInit::new(address, provider);
        init.config = self.config.as_ref().map(value).transpose()?;
        if let Some(dir) = self.storage_dir {
            init.storage_dir = dir.into();
        }
        init.allow_private_networks = self.allow_private_networks.unwrap_or(false);
        Ok(init)
    }
}

/// A request without its body.
#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RequestHead {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub method: Option<String>,
    pub url: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub headers: Option<Vec<(String, String)>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub redirect: Option<Redirect>,
}

impl RequestHead {
    /// The request, with `body`.
    pub fn request(self, body: Body) -> Result<Request<Body>, WireError> {
        let method = match &self.method {
            Some(method) => Method::from_bytes(method.as_bytes())
                .map_err(|_| WireError::unsupported("invalid request method"))?,
            None => Method::GET,
        };
        let mut request = Request::builder()
            .method(method)
            .uri(self.url)
            .body(body)
            .map_err(|_| WireError::unsupported("invalid request URL"))?;
        for (name, value) in self.headers.unwrap_or_default() {
            let name = HeaderName::from_bytes(name.as_bytes())
                .map_err(|_| WireError::unsupported("invalid request header name"))?;
            let value = HeaderValue::from_str(&value)
                .map_err(|_| WireError::unsupported("invalid request header value"))?;
            request.headers_mut().append(name, value);
        }
        request
            .extensions_mut()
            .insert(anon_rpc::Redirect::from(self.redirect.unwrap_or_default()));
        Ok(request)
    }
}

/// `headers` as `[name, value]` pairs, in order, with repeats kept apart.
pub fn header_pairs(headers: &HeaderMap) -> Vec<(String, String)> {
    headers
        .iter()
        .map(|(name, value)| {
            (
                name.as_str().to_owned(),
                String::from_utf8_lossy(value.as_bytes()).into_owned(),
            )
        })
        .collect()
}

/// A response once its headers arrive, with a handle to its body.
#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ResponseHead {
    pub status: u16,
    pub headers: Vec<(String, String)>,
    pub url: Option<String>,
    pub body: u64,
}

impl ResponseHead {
    /// The head of a response with `parts`, whose body has handle `body`.
    pub fn new(parts: &Parts, body: u64) -> Self {
        Self {
            status: parts.status.as_u16(),
            headers: header_pairs(&parts.headers),
            url: parts
                .extensions
                .get::<ResponseUrl>()
                .map(|url| url.0.to_string()),
            body,
        }
    }
}

/// A whole response, as the React Native module hands it to JavaScript.
#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct BufferedResponse {
    pub status: u16,
    pub headers: Vec<(String, String)>,
    pub url: Option<String>,
    pub body: String,
}

/// A worker's request to read its specifier through the caller's provider.
#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ProviderRequest {
    pub id: u64,
    pub method: String,
    pub params: Value,
}

/// A provider's answer to one request.
#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields, rename_all = "lowercase")]
pub enum ProviderResponse {
    Result(Value),
    Error(String),
}

impl ProviderResponse {
    /// The JSON-RPC result, or the provider's failure.
    pub fn into_result(self) -> Result<Value, anon_rpc::Error> {
        match self {
            Self::Result(result) => Ok(result),
            Self::Error(message) => Err(anon_rpc::Error::provider(message)),
        }
    }
}

/// The configuration of `anon_rpc_http_provider_new`.
#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct HttpProviderInit {
    pub url: String,
}

/// One JSON-RPC request: a method and its params.
#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RpcCall {
    pub method: String,
    pub params: Value,
}

/// A failure: an error code, a diagnostic message, and the code a worker
/// failed with when there is one.
#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Failure {
    pub code: String,
    pub message: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub worker_code: Option<String>,
}

impl Failure {
    pub fn new(code: ErrorCode, message: impl Into<String>, worker_code: Option<&str>) -> Self {
        Self {
            code: code.as_str().to_owned(),
            message: message.into(),
            worker_code: worker_code.map(str::to_owned),
        }
    }
}

impl From<&anon_rpc::Error> for Failure {
    fn from(error: &anon_rpc::Error) -> Self {
        Self::new(error.code(), error.to_string(), error.worker_code())
    }
}

impl From<&WireError> for Failure {
    fn from(error: &WireError) -> Self {
        Self::new(error.code, error.message.clone(), None)
    }
}
