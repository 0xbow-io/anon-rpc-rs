#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::panic,
        clippy::todo,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used,
    )
)]
pub mod host;
mod tagged;

use std::{
    fmt,
    path::{Path, PathBuf},
    sync::Arc,
    time::Duration,
};

use anon_rpc::{
    Address, AnonRpcWorker, Body, BundleInit, ErrorCode, ReplacingOptions, RequestFields,
    ResponseUrl, RpcProvider, TorConfig, WorkerInit, WorkerPoolOptions, paths,
};
use base64::{Engine as _, engine::general_purpose::STANDARD};
use http::{HeaderMap, HeaderName, HeaderValue, Method, Request, response::Parts};
use serde::{Deserialize, Deserializer, Serialize, de::DeserializeOwned};
use serde_json::Value;

pub use tagged::{log_arg, log_arg_json, value, value_json};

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

    pub fn code(&self) -> ErrorCode {
        self.code
    }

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

pub fn parse<T: DeserializeOwned>(bytes: &[u8], what: &str) -> Result<T, WireError> {
    serde_json::from_slice(bytes).map_err(|error| {
        WireError::unsupported(format!(
            "invalid {what} JSON at line {}, column {}",
            error.line(),
            error.column()
        ))
    })
}

pub fn render<T: Serialize>(document: &T) -> Vec<u8> {
    #[expect(
        clippy::expect_used,
        reason = "a wire document holds no map with non-string keys, so it always renders"
    )]
    serde_json::to_vec(document).expect("a wire document always renders")
}

fn present<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Option<Value>, D::Error> {
    Value::deserialize(deserializer).map(Some)
}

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

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum LogLevel {
    Debug,
    Info,
    Warn,
    Error,
}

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

#[derive(Clone, Debug, Default, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct TorInit {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub state_dir: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cache_dir: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub data_root: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cache_root: Option<String>,
}

impl TorInit {
    pub fn config(self) -> TorConfig {
        TorConfig {
            state_dir: self.state_dir.map_or_else(
                || paths::tor_state_dir(self.data_root.as_deref().map(Path::new)),
                PathBuf::from,
            ),
            cache_dir: self.cache_dir.map_or_else(
                || paths::tor_cache_dir(self.cache_root.as_deref().map(Path::new)),
                PathBuf::from,
            ),
        }
    }
}

fn storage_dir(storage_dir: Option<String>, data_root: Option<&str>) -> PathBuf {
    storage_dir.map_or_else(
        || paths::worker_storage_dir(data_root.map(Path::new)),
        PathBuf::from,
    )
}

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
    pub data_root: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub allow_private_networks: Option<bool>,
}

impl WorkerSettings {
    pub fn bundle_init(self) -> Result<BundleInit, WireError> {
        let mut init = BundleInit::default();
        init.config = self.config.as_ref().map(value).transpose()?;
        init.storage_dir = storage_dir(self.storage_dir, self.data_root.as_deref());
        init.allow_private_networks = self.allow_private_networks.unwrap_or(false);
        Ok(init)
    }
}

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
    pub specifier_chain_id: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expected_worker_hash: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub storage_dir: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub data_root: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub allow_private_networks: Option<bool>,
}

impl SpecifierInit {
    pub fn worker_init(self, provider: Arc<dyn RpcProvider>) -> Result<WorkerInit, WireError> {
        let address: Address = self.address.parse()?;
        if self.specifier_chain_id == Some(0) {
            return Err(WireError::unsupported(
                "specifier_chain_id must be a positive integer",
            ));
        }
        let expected_worker_hash = self
            .expected_worker_hash
            .as_deref()
            .map(|text| {
                anon_rpc::specifier::parse_hash(text).ok_or_else(|| {
                    WireError::unsupported("expected_worker_hash must be 0x and 64 hex digits")
                })
            })
            .transpose()?;
        let mut init = WorkerInit::new(address, provider);
        init.config = self.config.as_ref().map(value).transpose()?;
        init.specifier_chain_id = self.specifier_chain_id;
        init.expected_worker_hash = expected_worker_hash;
        init.storage_dir = storage_dir(self.storage_dir, self.data_root.as_deref());
        init.allow_private_networks = self.allow_private_networks.unwrap_or(false);
        Ok(init)
    }
}

#[derive(Clone, Debug, Default, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct WorkerStart {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tor: Option<TorInit>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub specifier: Option<SpecifierInit>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub bundle: Option<WorkerSettings>,
}

pub type Starter = Arc<dyn Fn() -> AnonRpcWorker + Send + Sync>;

impl WorkerStart {
    pub fn reads_specifier(&self) -> bool {
        self.specifier.is_some()
    }

    pub fn data_dirs(&self) -> Vec<PathBuf> {
        let settings = |storage: &Option<String>, data_root: &Option<String>| {
            storage_dir(storage.clone(), data_root.as_deref())
        };
        [
            self.tor.clone().map(|tor| tor.config().state_dir),
            self.specifier
                .as_ref()
                .map(|init| settings(&init.storage_dir, &init.data_root)),
            self.bundle
                .as_ref()
                .map(|init| settings(&init.storage_dir, &init.data_root)),
        ]
        .into_iter()
        .flatten()
        .collect()
    }

    pub fn starter(
        self,
        bundle: Vec<u8>,
        provider: Option<Arc<dyn RpcProvider>>,
    ) -> Result<Starter, WireError> {
        if !bundle.is_empty() && self.bundle.is_none() {
            return Err(WireError::unsupported("bundle bytes need a bundle start"));
        }
        Ok(match (self.tor, self.specifier, self.bundle) {
            (Some(tor), None, None) => {
                let config = tor.config();
                Arc::new(move || AnonRpcWorker::tor(config.clone()))
            }
            (None, Some(specifier), None) => {
                let provider = provider.ok_or_else(|| {
                    WireError::unsupported("a specifier start needs an RPC provider")
                })?;
                let init = specifier.worker_init(provider)?;
                Arc::new(move || AnonRpcWorker::new(init.clone()))
            }
            (None, None, Some(settings)) => {
                let init = settings.bundle_init()?;
                Arc::new(move || AnonRpcWorker::from_bundle(bundle.clone(), init.clone()))
            }
            _ => {
                return Err(WireError::unsupported(
                    "start names exactly one of tor, specifier and bundle",
                ));
            }
        })
    }
}

fn deadline(name: &str, ms: Option<f64>) -> Result<Option<Duration>, WireError> {
    let Some(ms) = ms else { return Ok(None) };
    if !(ms.is_finite() && ms >= 0.0) {
        return Err(WireError::unsupported(format!(
            "{name} must be a number of milliseconds, not negative"
        )));
    }
    Duration::try_from_secs_f64(ms / 1000.0)
        .map(Some)
        .map_err(|_| WireError::unsupported(format!("{name} is too long")))
}

fn count(name: &str, count: f64, least: u32) -> Result<usize, WireError> {
    let refused =
        || WireError::unsupported(format!("{name} must be a whole number of at least {least}"));
    if count.fract() != 0.0 || count < f64::from(least) || count > f64::from(u32::MAX) {
        return Err(refused());
    }
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "count is whole and between least and u32::MAX"
    )]
    let whole = count as u32;
    usize::try_from(whole).map_err(|_| refused())
}

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ReplacingInit {
    pub start: WorkerStart,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub call_timeout_ms: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ready_timeout_ms: Option<f64>,
}

impl ReplacingInit {
    pub fn options(&self) -> Result<ReplacingOptions, WireError> {
        let mut options = ReplacingOptions::default();
        options.call_timeout = deadline("call_timeout_ms", self.call_timeout_ms)?;
        options.ready_timeout = deadline("ready_timeout_ms", self.ready_timeout_ms)?;
        Ok(options)
    }
}

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PoolInit {
    pub start: WorkerStart,
    pub max_workers: f64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub spare: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub idle_close_ms: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub call_timeout_ms: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ready_timeout_ms: Option<f64>,
}

impl PoolInit {
    pub fn options(&self) -> Result<WorkerPoolOptions, WireError> {
        let mut options = WorkerPoolOptions::new(count("max_workers", self.max_workers, 1)?);
        options.spare = self.spare.map_or(Ok(0), |spare| count("spare", spare, 0))?;
        options.idle_close = deadline("idle_close_ms", self.idle_close_ms)?;
        options.call_timeout = deadline("call_timeout_ms", self.call_timeout_ms)?;
        options.ready_timeout = deadline("ready_timeout_ms", self.ready_timeout_ms)?;
        Ok(options)
    }
}

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PoolGroup {
    pub key: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub idle_close_ms: Option<f64>,
}

impl PoolGroup {
    pub fn idle_close(&self) -> Result<Option<Duration>, WireError> {
        deadline("idle_close_ms", self.idle_close_ms)
    }
}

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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fields: Option<Value>,
}

fn normalize_method(method: &str) -> Result<Method, WireError> {
    let upper = method.to_ascii_uppercase();
    let method = match upper.as_str() {
        "CONNECT" | "TRACE" | "TRACK" => {
            return Err(WireError::unsupported(format!(
                "{method} is a forbidden method"
            )));
        }
        "DELETE" | "GET" | "HEAD" | "OPTIONS" | "POST" | "PUT" => &upper,
        _ => method,
    };
    Method::from_bytes(method.as_bytes())
        .map_err(|_| WireError::unsupported("invalid request method"))
}

impl RequestHead {
    pub fn request(self, body: Body) -> Result<Request<Body>, WireError> {
        let method = match &self.method {
            Some(method) => normalize_method(method)?,
            None => Method::GET,
        };
        let fields = match self.fields.as_ref().map(value).transpose()? {
            None => None,
            Some(anon_rpc::Value::Map(entries)) => Some(RequestFields(entries)),
            Some(_) => return Err(WireError::unsupported("request fields are a map")),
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
        if let Some(fields) = fields {
            request.extensions_mut().insert(fields);
        }
        Ok(request)
    }
}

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

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ResponseHead {
    pub status: u16,
    pub headers: Vec<(String, String)>,
    pub url: String,
    pub body: u64,
}

impl ResponseHead {
    pub fn new(parts: &Parts, body: u64) -> Self {
        Self {
            status: parts.status.as_u16(),
            headers: header_pairs(&parts.headers),
            url: response_url(parts),
            body,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct BufferedRequest {
    pub head: RequestHead,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub body: Option<String>,
}

impl BufferedRequest {
    pub fn request(self) -> Result<Request<Body>, WireError> {
        let body = match self.body {
            None => Body::empty(),
            Some(encoded) => Body::from(
                STANDARD
                    .decode(encoded)
                    .map_err(|_| WireError::unsupported("the request body is not base64"))?,
            ),
        };
        self.head.request(body)
    }
}

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct BufferedResponse {
    pub status: u16,
    pub headers: Vec<(String, String)>,
    pub url: String,
    pub body: String,
}

impl BufferedResponse {
    pub fn new(parts: &Parts, body: &[u8]) -> Self {
        Self {
            status: parts.status.as_u16(),
            headers: header_pairs(&parts.headers),
            url: response_url(parts),
            body: STANDARD.encode(body),
        }
    }
}

fn response_url(parts: &Parts) -> String {
    parts
        .extensions
        .get::<ResponseUrl>()
        .map(|url| url.0.to_string())
        .unwrap_or_default()
}

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ProviderRequest {
    pub id: u64,
    pub method: String,
    pub params: Value,
}

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields, rename_all = "lowercase")]
pub enum ProviderResponse {
    Result(Value),
    Error(String),
}

impl ProviderResponse {
    pub fn into_result(self) -> Result<Value, anon_rpc::Error> {
        match self {
            Self::Result(result) => Ok(result),
            Self::Error(message) => Err(anon_rpc::Error::provider(message)),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct HttpProviderInit {
    pub url: String,
}

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RpcCall {
    pub method: String,
    pub params: Value,
}

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Failure {
    pub code: String,
    pub message: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub worker_code: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub details: Option<Value>,
}

impl Failure {
    pub fn new(code: ErrorCode, message: impl Into<String>, worker_code: Option<&str>) -> Self {
        Self {
            code: code.as_str().to_owned(),
            message: message.into(),
            worker_code: worker_code.map(str::to_owned),
            details: None,
        }
    }
}

impl From<&anon_rpc::Error> for Failure {
    fn from(error: &anon_rpc::Error) -> Self {
        let details = error.details();
        Self {
            details: (!details.is_empty())
                .then(|| value_json(&anon_rpc::Value::Map(details.to_vec()))),
            ..Self::new(error.code(), error.to_string(), error.worker_code())
        }
    }
}

impl From<&WireError> for Failure {
    fn from(error: &WireError) -> Self {
        Self::new(error.code, error.message.clone(), None)
    }
}
