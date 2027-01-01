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
mod codec;
pub mod host;
mod tagged;

use std::{
    fmt,
    path::{Path, PathBuf},
    sync::Arc,
    time::Duration,
};

use anon_rpc::{
    AnonRpcWorker, Body, ErrorCode, GroupOptions, Headers, Method, Parts, ReplacingOptions,
    Request, RequestFields, WorkerPoolOptions, paths,
};
use ct_base64::Alphabet;
pub use json::Value;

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

pub fn parse<T: json::Decode>(bytes: &[u8], what: &str) -> Result<T, WireError> {
    json::from_slice(bytes).map_err(|error| {
        WireError::unsupported(format!(
            "invalid {what} JSON at line {}, column {}",
            error.line(),
            error.column()
        ))
    })
}

pub trait Document: json::Encode {
    fn room(&self) -> usize;
}

pub fn render<T: Document + ?Sized>(document: &T) -> Vec<u8> {
    let mut writer = json::Writer::with_capacity(document.room());
    document.encode(&mut writer);
    writer.into_string().into_bytes()
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogLevel {
    Debug,
    Info,
    Warn,
    Error,
}

#[derive(Clone, Debug, PartialEq)]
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

#[derive(Clone, Debug, Default, PartialEq)]
pub struct TorInit {
    pub state_dir: Option<String>,
    pub cache_dir: Option<String>,
    pub data_root: Option<String>,
    pub cache_root: Option<String>,
}

impl TorInit {
    pub fn state_dir(&self) -> PathBuf {
        self.state_dir.as_ref().map_or_else(
            || paths::tor_state_dir(self.data_root.as_deref().map(Path::new)),
            PathBuf::from,
        )
    }

    pub fn cache_dir(&self) -> PathBuf {
        self.cache_dir.as_ref().map_or_else(
            || paths::tor_cache_dir(self.cache_root.as_deref().map(Path::new)),
            PathBuf::from,
        )
    }

    #[cfg(feature = "tor")]
    pub fn config(&self) -> anon_rpc::TorConfig {
        anon_rpc::TorConfig {
            state_dir: self.state_dir(),
            cache_dir: self.cache_dir(),
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum NymCover {
    #[default]
    Full,
    Reduced,
}

#[cfg(feature = "nym")]
impl From<NymCover> for anon_rpc::NymCover {
    fn from(cover: NymCover) -> Self {
        match cover {
            NymCover::Full => Self::Full,
            NymCover::Reduced => Self::Reduced,
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct NymInit {
    pub state_dir: Option<String>,
    pub cache_dir: Option<String>,
    pub data_root: Option<String>,
    pub cache_root: Option<String>,
    pub max_clients: Option<f64>,
    pub cover: Option<NymCover>,
}

impl NymInit {
    pub fn state_dir(&self) -> PathBuf {
        self.state_dir.as_ref().map_or_else(
            || paths::nym_state_dir(self.data_root.as_deref().map(Path::new)),
            PathBuf::from,
        )
    }

    pub fn cache_dir(&self) -> PathBuf {
        self.cache_dir.as_ref().map_or_else(
            || paths::nym_cache_dir(self.cache_root.as_deref().map(Path::new)),
            PathBuf::from,
        )
    }

    #[cfg(feature = "nym")]
    pub fn config(&self) -> Result<anon_rpc::NymConfig, WireError> {
        let mut config = anon_rpc::NymConfig {
            state_dir: self.state_dir(),
            cache_dir: self.cache_dir(),
            cover: self.cover.unwrap_or_default().into(),
            ..anon_rpc::NymConfig::default()
        };
        if let Some(clients) = self.max_clients {
            config.max_clients = count("max_clients", clients, 1)?;
        }
        Ok(config)
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct NoxInit {
    pub state_dir: Option<String>,
    pub cache_dir: Option<String>,
    pub data_root: Option<String>,
    pub cache_root: Option<String>,
    pub max_clients: Option<f64>,
}

impl NoxInit {
    pub fn state_dir(&self) -> PathBuf {
        self.state_dir.as_ref().map_or_else(
            || paths::nox_state_dir(self.data_root.as_deref().map(Path::new)),
            PathBuf::from,
        )
    }

    pub fn cache_dir(&self) -> PathBuf {
        self.cache_dir.as_ref().map_or_else(
            || paths::nox_cache_dir(self.cache_root.as_deref().map(Path::new)),
            PathBuf::from,
        )
    }

    #[cfg(feature = "nox")]
    pub fn config(&self) -> Result<anon_rpc::NoxConfig, WireError> {
        let mut config = anon_rpc::NoxConfig {
            state_dir: self.state_dir(),
            cache_dir: self.cache_dir(),
            ..anon_rpc::NoxConfig::default()
        };
        if let Some(clients) = self.max_clients {
            config.max_clients = count("max_clients", clients, 1)?;
        }
        Ok(config)
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct WorkerSettings {
    pub config: Option<Value>,
    pub storage_dir: Option<String>,
    pub data_root: Option<String>,
    pub allow_private_networks: Option<bool>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SpecifierInit {
    pub address: String,
    pub config: Option<Value>,
    pub specifier_chain_id: Option<u64>,
    pub expected_worker_hash: Option<String>,
    pub storage_dir: Option<String>,
    pub data_root: Option<String>,
    pub allow_private_networks: Option<bool>,
}

pub const NO_BUNDLE_HOST: &str = "this build runs no worker bundles: start with tor, nym, nox or direct, or run the bundle in a browser lane";

#[derive(Clone, Debug, Default, PartialEq)]
pub struct WorkerStart {
    pub tor: Option<TorInit>,
    pub specifier: Option<SpecifierInit>,
    pub bundle: Option<WorkerSettings>,
    pub direct: Option<bool>,
    pub nym: Option<NymInit>,
    pub nox: Option<NoxInit>,
}

pub type Starter = Arc<dyn Fn() -> AnonRpcWorker + Send + Sync>;

#[derive(Clone, Debug)]
pub enum Start {
    #[cfg(feature = "tor")]
    Tor(anon_rpc::TorConfig),
    #[cfg(feature = "nym")]
    Nym(anon_rpc::NymConfig),
    #[cfg(feature = "nox")]
    Nox(anon_rpc::NoxConfig),
    Direct,
}

impl Start {
    pub fn worker(&self) -> AnonRpcWorker {
        match self {
            #[cfg(feature = "tor")]
            Start::Tor(config) => AnonRpcWorker::tor(config.clone()),
            #[cfg(feature = "nym")]
            Start::Nym(config) => AnonRpcWorker::nym(config.clone()),
            #[cfg(feature = "nox")]
            Start::Nox(config) => AnonRpcWorker::nox(config.clone()),
            Start::Direct => AnonRpcWorker::direct_for_tests(),
        }
    }

    pub fn worker_on(&self, net: &Arc<dyn anon_rpc::Net>) -> AnonRpcWorker {
        match self {
            #[cfg(feature = "tor")]
            Start::Tor(config) => AnonRpcWorker::tor_on(config.clone(), net),
            #[cfg(feature = "nym")]
            Start::Nym(config) => AnonRpcWorker::nym_on(config.clone(), net),
            #[cfg(feature = "nox")]
            Start::Nox(config) => AnonRpcWorker::nox_on(config.clone(), net),
            Start::Direct => AnonRpcWorker::direct_on(net),
        }
    }
}

impl WorkerStart {
    pub fn data_dirs(&self) -> Vec<PathBuf> {
        let tor = self.tor.iter().map(TorInit::state_dir);
        let nym = self.nym.iter().map(NymInit::state_dir);
        let nox = self.nox.iter().map(NoxInit::state_dir);
        tor.chain(nym).chain(nox).collect()
    }

    fn named(&self) -> usize {
        [
            self.tor.is_some(),
            self.nym.is_some(),
            self.nox.is_some(),
            self.specifier.is_some(),
            self.bundle.is_some(),
            self.direct == Some(true),
        ]
        .into_iter()
        .filter(|named| *named)
        .count()
    }

    pub fn start(self) -> Result<Start, WireError> {
        if self.named() != 1 {
            return Err(WireError::unsupported(
                "start names exactly one of tor, nym, nox, specifier, bundle and direct",
            ));
        }
        #[cfg(feature = "tor")]
        if let Some(tor) = &self.tor {
            return Ok(Start::Tor(tor.config()));
        }
        #[cfg(not(feature = "tor"))]
        if self.tor.is_some() {
            return Err(WireError::unsupported(NO_TOR_CLIENT));
        }
        #[cfg(feature = "nym")]
        if let Some(nym) = &self.nym {
            return nym.config().map(Start::Nym);
        }
        #[cfg(not(feature = "nym"))]
        if self.nym.is_some() {
            return Err(WireError::unsupported(NO_NYM_CLIENT));
        }
        #[cfg(feature = "nox")]
        if let Some(nox) = &self.nox {
            return nox.config().map(Start::Nox);
        }
        #[cfg(not(feature = "nox"))]
        if self.nox.is_some() {
            return Err(WireError::unsupported(NO_NOX_CLIENT));
        }
        if self.direct == Some(true) {
            return Ok(Start::Direct);
        }
        Err(WireError::unsupported(NO_BUNDLE_HOST))
    }

    pub fn starter(self) -> Result<Starter, WireError> {
        let start = self.start()?;
        Ok(Arc::new(move || start.worker()))
    }
}

pub const NO_TOR_CLIENT: &str =
    "this build has no Tor client: build anon-rpc-wire with its tor feature";

pub const NO_NYM_CLIENT: &str =
    "this build has no Nym client: build anon-rpc-wire with its nym feature";

pub const NO_NOX_CLIENT: &str =
    "this build has no Nox demo network client: build anon-rpc-wire with its nox feature";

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

#[derive(Clone, Debug, PartialEq)]
pub struct ReplacingInit {
    pub start: WorkerStart,
    pub call_timeout_ms: Option<f64>,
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

#[derive(Clone, Debug, PartialEq)]
pub struct PoolInit {
    pub start: WorkerStart,
    pub max_workers: f64,
    pub spare: Option<f64>,
    pub idle_close_ms: Option<f64>,
    pub call_timeout_ms: Option<f64>,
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

#[derive(Clone, Debug, PartialEq)]
pub struct PoolGroup {
    pub key: String,
    pub idle_close_ms: Option<f64>,
    pub call_timeout_ms: Option<f64>,
}

impl PoolGroup {
    pub fn options(&self) -> Result<GroupOptions, WireError> {
        let mut options = GroupOptions::default();
        options.idle_close = deadline("idle_close_ms", self.idle_close_ms)?;
        options.call_timeout = deadline("call_timeout_ms", self.call_timeout_ms)?;
        Ok(options)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct RequestHead {
    pub method: Option<String>,
    pub url: String,
    pub headers: Option<Vec<(String, String)>>,
    pub redirect: Option<Redirect>,
    pub fields: Option<Value>,
}

const FORBIDDEN_METHODS: [&str; 3] = ["CONNECT", "TRACE", "TRACK"];

const NORMALIZED_METHODS: [(&str, Method); 6] = [
    ("DELETE", Method::DELETE),
    ("GET", Method::GET),
    ("HEAD", Method::HEAD),
    ("OPTIONS", Method::OPTIONS),
    ("POST", Method::POST),
    ("PUT", Method::PUT),
];

fn normalize_method(method: &str) -> Result<Method, WireError> {
    if FORBIDDEN_METHODS
        .iter()
        .any(|forbidden| method.eq_ignore_ascii_case(forbidden))
    {
        return Err(WireError::unsupported(format!(
            "{method} is a forbidden method"
        )));
    }
    if let Some((_, normalized)) = NORMALIZED_METHODS
        .iter()
        .find(|(name, _)| method.eq_ignore_ascii_case(name))
    {
        return Ok(normalized.clone());
    }
    Method::new(method).map_err(|_| WireError::unsupported("invalid request method"))
}

impl RequestHead {
    pub fn request(self, body: Body) -> Result<Request, WireError> {
        let method = match &self.method {
            Some(method) => normalize_method(method)?,
            None => Method::GET,
        };
        let fields = match self.fields.as_ref().map(value).transpose()? {
            None => None,
            Some(anon_rpc::Value::Map(entries)) => Some(RequestFields(entries)),
            Some(_) => return Err(WireError::unsupported("request fields are a map")),
        };
        let mut request = Request::new(method, self.url)
            .with_body(body)
            .with_redirect(anon_rpc::Redirect::from(self.redirect.unwrap_or_default()));
        for (name, value) in self.headers.unwrap_or_default() {
            request
                .headers
                .append(&name, value)
                .map_err(|_| WireError::unsupported("invalid request header"))?;
        }
        request.fields = fields;
        Ok(request)
    }
}

pub fn header_pairs(headers: &Headers) -> Vec<(String, String)> {
    headers
        .iter()
        .map(|(name, value)| (name.to_owned(), String::from_utf8_lossy(value).into_owned()))
        .collect()
}

#[derive(Clone, Debug, PartialEq)]
pub struct ResponseHead {
    pub status: u16,
    pub headers: Vec<(String, String)>,
    pub url: String,
    pub body: u64,
}

impl ResponseHead {
    pub fn new(parts: &Parts, body: u64) -> Self {
        Self {
            status: parts.status,
            headers: header_pairs(&parts.headers),
            url: parts.url.clone(),
            body,
        }
    }
}

pub struct HeaderList<'a>(&'a Headers);

pub struct HeadView<'a> {
    status: u16,
    headers: HeaderList<'a>,
    url: &'a str,
    body: u64,
}

impl<'a> HeadView<'a> {
    pub fn new(parts: &'a Parts, body: u64) -> Self {
        Self {
            status: parts.status,
            headers: HeaderList(&parts.headers),
            url: &parts.url,
            body,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodyForm {
    Base64,
    Text,
}

#[derive(Clone, Debug, PartialEq)]
pub struct BufferedRequest {
    pub head: RequestHead,
    pub body: Option<String>,
    pub text: Option<String>,
    pub text_response: Option<bool>,
}

impl BufferedRequest {
    pub fn response_form(&self) -> BodyForm {
        if self.text_response == Some(true) {
            BodyForm::Text
        } else {
            BodyForm::Base64
        }
    }

    pub fn request(self) -> Result<Request, WireError> {
        let body = match (self.body, self.text) {
            (None, None) => Body::empty(),
            (Some(encoded), None) => Body::from(
                ct_base64::vartime_decode_in_place(encoded.into_bytes(), Alphabet::Standard)
                    .map_err(|_| WireError::unsupported("the request body is not base64"))?,
            ),
            (None, Some(text)) => Body::from(text.into_bytes()),
            (Some(_), Some(_)) => {
                return Err(WireError::unsupported(
                    "the request has both a base64 body and a text body",
                ));
            }
        };
        self.head.request(body)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct BufferedResponse {
    pub status: u16,
    pub headers: Vec<(String, String)>,
    pub url: String,
    pub body: String,
    pub text: Option<String>,
}

impl BufferedResponse {
    pub fn new(parts: &Parts, body: &[u8]) -> Self {
        Self {
            status: parts.status,
            headers: header_pairs(&parts.headers),
            url: parts.url.clone(),
            body: ct_base64::encode(body, Alphabet::Standard),
            text: None,
        }
    }

    pub fn in_form(parts: &Parts, body: Vec<u8>, form: BodyForm) -> Self {
        match form {
            BodyForm::Base64 => Self::new(parts, &body),
            BodyForm::Text => match String::from_utf8(body) {
                Ok(text) => Self {
                    status: parts.status,
                    headers: header_pairs(&parts.headers),
                    url: parts.url.clone(),
                    body: String::new(),
                    text: Some(text),
                },
                Err(binary) => Self::new(parts, binary.as_bytes()),
            },
        }
    }
}

pub struct BufferedView<'a> {
    status: u16,
    headers: HeaderList<'a>,
    url: &'a str,
    body: String,
    text: Option<String>,
}

impl<'a> BufferedView<'a> {
    pub fn in_form(parts: &'a Parts, body: Vec<u8>, form: BodyForm) -> Self {
        let (body, text) = match form {
            BodyForm::Text => match String::from_utf8(body) {
                Ok(text) => (String::new(), Some(text)),
                Err(binary) => (
                    ct_base64::encode(binary.as_bytes(), Alphabet::Standard),
                    None,
                ),
            },
            BodyForm::Base64 => (ct_base64::encode(&body, Alphabet::Standard), None),
        };
        Self {
            status: parts.status,
            headers: HeaderList(&parts.headers),
            url: &parts.url,
            body,
            text,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct ProviderRequest {
    pub id: u64,
    pub method: String,
    pub params: Value,
}

#[derive(Clone, Debug, PartialEq)]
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

#[derive(Clone, Debug, PartialEq)]
pub struct HttpProviderInit {
    pub url: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct RpcCall {
    pub method: String,
    pub params: Value,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Failure {
    pub code: String,
    pub message: String,
    pub worker_code: Option<String>,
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
