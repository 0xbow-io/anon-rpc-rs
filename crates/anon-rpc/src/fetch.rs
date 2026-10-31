use std::{
    collections::HashMap,
    error::Error as _,
    sync::{Arc, LazyLock, Mutex},
};

use http::{
    HeaderMap, HeaderValue, Method, Request, Response, StatusCode, Uri,
    header::{
        AUTHORIZATION, CONTENT_ENCODING, CONTENT_LANGUAGE, CONTENT_LENGTH, CONTENT_LOCATION,
        CONTENT_TYPE, HOST, LOCATION,
    },
};
use hyper::{body::Incoming, client::conn::http1::SendRequest};
use hyper_util::rt::TokioIo;
use rustls::{ClientConfig, RootCertStore, client::Resumption, pki_types::ServerName};
use tokio_rustls::TlsConnector;
use url::{Position, Url};

use crate::{
    Body, Error, ErrorCode, LogEntry, Value,
    tor::{Io, Tor, install_crypto_provider},
    worker::{Route, Shared},
};

/// The redirect mode of a request, set as a request extension. Follows the
/// Fetch standard's `redirect` option.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Redirect {
    /// Follow up to 20 redirects.
    #[default]
    Follow,
    /// Return a redirect response as it is.
    Manual,
    /// Fail on a redirect with [`ErrorCode::NetworkError`].
    Error,
}

/// A request's forwarded entries (SPEC §9.1), set as a request extension:
/// the entries a host passes beside the request, such as `anonOptions`
/// (§9.3), delivered to a worker bundle as members of its `requestInit`.
///
/// A repeated name takes its last value. A name §9.1 models (`method`,
/// `headers`, `body`, `redirect` or `signal`) fails the request with
/// [`ErrorCode::Unsupported`]: the host sets that member from the request.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct RequestFields(pub Vec<(String, Value)>);

/// The fetch-init members §9.1 models, which are never forwarded entries.
/// `cargo xtask generate --check` holds this list to the JavaScript ones.
const MODELED_INIT_KEYS: &[&str] = &["method", "headers", "body", "redirect", "signal"];

impl RequestFields {
    /// The entries a worker receives, each name once, in first-seen order.
    pub(crate) fn delivered(&self) -> Result<Vec<(String, Value)>, Error> {
        let mut entries: Vec<(String, Value)> = Vec::new();
        for (name, value) in &self.0 {
            if MODELED_INIT_KEYS.contains(&name.as_str()) {
                return Err(Error::new(
                    ErrorCode::Unsupported,
                    format!("{name} is a request member, not a forwarded entry"),
                ));
            }
            match entries.iter_mut().find(|(seen, _)| seen == name) {
                Some((_, slot)) => *slot = value.clone(),
                None => entries.push((name.clone(), value.clone())),
            }
        }
        Ok(entries)
    }
}

/// The URL a response came from, after any followed redirects. Every
/// response carries it as an extension.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ResponseUrl(pub Uri);

/// The most redirects one fetch follows.
const MAX_REDIRECTS: usize = 20;

/// Idle HTTP connections of one worker, by origin.
#[derive(Default)]
pub(crate) struct Pool {
    idle: Arc<Mutex<HashMap<Origin, Vec<SendRequest<Body>>>>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Origin {
    https: bool,
    host: String,
    port: u16,
    /// The call's isolation key: a connection never carries another key's
    /// calls.
    isolation_key: Option<String>,
}

/// The longest isolation key, in bytes.
const MAX_ISOLATION_KEY: usize = 256;

/// The most isolation keys a worker remembers. Past it the worker forgets
/// them all and drops their idle connections, which bounds what it keeps; a
/// key used again is still kept apart from every other key.
const MAX_ISOLATION_KEYS: usize = 4096;

/// A Tor worker's isolation keys, each with an isolated client and a
/// separate TLS session cache, so a server cannot use a session ticket issued
/// to one key to recognize that key under another.
#[derive(Default)]
pub(crate) struct Isolation {
    keys: Mutex<HashMap<String, Keyed>>,
}

/// One isolation key's client and TLS configuration.
#[derive(Clone)]
struct Keyed {
    tor: Arc<dyn Tor>,
    tls: Arc<ClientConfig>,
}

impl Isolation {
    /// The route for calls with `key`, made from the worker's `route` on
    /// first use.
    fn route(&self, route: &Route, key: String, pool: &Pool) -> Route {
        let mut keys = self.keys.lock().expect("isolation lock");
        let Keyed { tor, tls } = match keys.get(&key) {
            Some(keyed) => keyed.clone(),
            None => {
                if keys.len() >= MAX_ISOLATION_KEYS {
                    keys.clear();
                    pool.idle
                        .lock()
                        .expect("pool lock")
                        .retain(|origin, _| origin.isolation_key.is_none());
                }
                let keyed = Keyed {
                    tor: route.tor.isolated(),
                    tls: worker_tls(&route.tls),
                };
                keys.insert(key.clone(), keyed.clone());
                keyed
            }
        };
        Route {
            tor,
            tls,
            client: route.client.clone(),
            isolation_key: Some(key),
        }
    }

    pub(crate) fn clear(&self) {
        self.keys.lock().expect("isolation lock").clear();
    }
}

/// `anonOptions.isolationKey` (§9.3) of a request to a Tor worker: a string
/// of 1 to 256 bytes. Calls with different keys, or with a key and without
/// one, never share a circuit. A top-level `isolationKey`, where
/// 0.4.0-alpha.6 read it, fails the call with [`ErrorCode::Unsupported`].
pub(crate) fn isolation_key(fields: Option<&RequestFields>) -> Result<Option<String>, Error> {
    let Some(fields) = fields else {
        return Ok(None);
    };
    let invalid = |message: &str| Err(Error::new(ErrorCode::Unsupported, message));
    let entries = fields.delivered()?;
    if entries.iter().any(|(name, _)| name == "isolationKey") {
        return invalid("isolationKey belongs in anonOptions");
    }
    let (options, key) = anon_options(&entries);
    if !matches!(options, None | Some(Value::Undefined | Value::Map(_))) {
        return invalid("anonOptions must be an object");
    }
    match key {
        None | Some(Value::Undefined) => Ok(None),
        Some(Value::String(key)) if (1..=MAX_ISOLATION_KEY).contains(&key.len()) => {
            Ok(Some(key.clone()))
        }
        Some(_) => invalid("anonOptions.isolationKey must be a string of 1 to 256 bytes"),
    }
}

/// The last `anonOptions` among a request's forwarded `entries` (§9.3), and
/// its last `isolationKey` when it is an object.
pub(crate) fn anon_options(entries: &[(String, Value)]) -> (Option<&Value>, Option<&Value>) {
    fn last<'a>(entries: &'a [(String, Value)], name: &str) -> Option<&'a Value> {
        entries
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .map(|(_, value)| value)
    }
    let options = last(entries, "anonOptions");
    let key = match options {
        Some(Value::Map(options)) => last(options, "isolationKey"),
        _ => None,
    };
    (options, key)
}

impl Pool {
    fn checkout(&self, origin: &Origin) -> Option<SendRequest<Body>> {
        let mut idle = self.idle.lock().expect("pool lock");
        let senders = idle.get_mut(origin)?;
        while let Some(sender) = senders.pop() {
            if sender.is_ready() {
                return Some(sender);
            }
        }
        None
    }

    pub(crate) fn clear(&self) {
        self.idle.lock().expect("pool lock").clear();
    }
}

pub(crate) async fn fetch(
    shared: &Arc<Shared>,
    request: Request<Body>,
) -> Result<Response<Body>, Error> {
    let (parts, mut body) = request.into_parts();
    let mode = parts
        .extensions
        .get::<Redirect>()
        .copied()
        .unwrap_or_default();
    let mut method = parts.method;
    let mut headers = parts.headers;
    let mut url = request_url(&parts.uri.to_string())?;
    let key = isolation_key(parts.extensions.get::<RequestFields>())?;
    let mut route = shared.route().await?;
    if let Some(key) = key {
        route = shared.isolation.route(&route, key, &shared.pool);
    }

    let mut redirects = 0;
    loop {
        let resend = body.try_clone();
        let response = send(shared, &route, &method, &url, &headers, body).await?;
        let status = response.status();
        if !is_redirect(status) || mode == Redirect::Manual {
            return finish(shared, response, &url);
        }
        if mode == Redirect::Error {
            return Err(Error::new(
                ErrorCode::NetworkError,
                "redirect refused: the request's redirect mode is error",
            ));
        }
        let Some(location) = response.headers().get(LOCATION) else {
            return finish(shared, response, &url);
        };
        let location = location
            .to_str()
            .ok()
            .and_then(|location| url.join(location).ok())
            .ok_or_else(|| Error::new(ErrorCode::NetworkError, "redirect to an invalid URL"))?;
        drop(response);
        if !matches!(location.scheme(), "http" | "https") {
            return Err(Error::new(
                ErrorCode::NetworkError,
                "redirect to a non-HTTP URL",
            ));
        }
        if redirects == MAX_REDIRECTS {
            return Err(Error::new(ErrorCode::NetworkError, "too many redirects"));
        }
        redirects += 1;
        if status != StatusCode::SEE_OTHER && resend.is_none() {
            return Err(Error::new(
                ErrorCode::Unsupported,
                "a redirect would resend a streamed request body, which cannot be replayed",
            ));
        }
        let to_get = match status {
            StatusCode::MOVED_PERMANENTLY | StatusCode::FOUND => method == Method::POST,
            StatusCode::SEE_OTHER => method != Method::GET && method != Method::HEAD,
            _ => false,
        };
        if to_get {
            method = Method::GET;
            body = Body::empty();
            for name in [
                CONTENT_ENCODING,
                CONTENT_LANGUAGE,
                CONTENT_LOCATION,
                CONTENT_TYPE,
                CONTENT_LENGTH,
            ] {
                headers.remove(name);
            }
        } else {
            body = resend.unwrap_or_default();
        }
        if location.origin() != url.origin() {
            headers.remove(AUTHORIZATION);
        }
        url = request_url(location.as_str())?;
    }
}

/// Parse a request URL, accepting only `http` and `https` without userinfo.
fn request_url(uri: &str) -> Result<Url, Error> {
    let url = Url::parse(uri)
        .map_err(|_| Error::new(ErrorCode::Unsupported, "request URL must be absolute"))?;
    if !matches!(url.scheme(), "http" | "https") {
        return Err(Error::new(
            ErrorCode::Unsupported,
            "unsupported URL scheme: only http and https are supported",
        ));
    }
    if !url.username().is_empty() || url.password().is_some() {
        return Err(Error::new(
            ErrorCode::Unsupported,
            "URLs with userinfo are not supported",
        ));
    }
    Ok(url)
}

fn is_redirect(status: StatusCode) -> bool {
    matches!(status.as_u16(), 301 | 302 | 303 | 307 | 308)
}

async fn send(
    shared: &Arc<Shared>,
    route: &Route,
    method: &Method,
    url: &Url,
    headers: &HeaderMap,
    body: Body,
) -> Result<Response<Incoming>, Error> {
    let origin = Origin {
        https: url.scheme() == "https",
        host: match url.host() {
            Some(url::Host::Ipv6(ip)) => ip.to_string(),
            Some(host) => host.to_string(),
            None => {
                return Err(Error::new(
                    ErrorCode::Unsupported,
                    "request URL has no host",
                ));
            }
        },
        port: url
            .port_or_known_default()
            .expect("http and https have default ports"),
        isolation_key: route.isolation_key.clone(),
    };
    let path: Uri = url[Position::BeforePath..Position::AfterQuery]
        .parse()
        .map_err(|_| Error::new(ErrorCode::Unsupported, "invalid request path"))?;
    let authority = &url[Position::BeforeHost..Position::AfterPort];
    let host = HeaderValue::from_str(authority)
        .map_err(|_| Error::new(ErrorCode::Unsupported, "invalid request host"))?;
    let request = |body| {
        let mut request = Request::new(body);
        *request.method_mut() = method.clone();
        *request.uri_mut() = path.clone();
        *request.headers_mut() = headers.clone();
        request.headers_mut().insert(HOST, host.clone());
        request
    };

    let (mut sender, response) = match shared.pool.checkout(&origin) {
        Some(mut sender) => {
            let resend = body.try_clone();
            match (sender.send_request(request(body)).await, resend) {
                // The server closed the idle connection as the request went
                // out. Like a browser, send it once more on a new connection.
                (Err(error), Some(body)) if closed_early(&error) => {
                    let mut sender = connect(shared, route, &origin).await?;
                    let response = sender.send_request(request(body)).await;
                    (sender, response)
                }
                (response, _) => (sender, response),
            }
        }
        None => {
            let mut sender = connect(shared, route, &origin).await?;
            let response = sender.send_request(request(body)).await;
            (sender, response)
        }
    };
    let response = response.map_err(http_error)?;

    // Return the connection to the pool once it can carry another request,
    // which for HTTP/1.1 is after this response's body is read.
    let idle = shared.pool.idle.clone();
    let terminated = shared.terminated().clone();
    tokio::spawn(async move {
        if sender.ready().await.is_ok() && !terminated.is_cancelled() {
            idle.lock()
                .expect("pool lock")
                .entry(origin)
                .or_default()
                .push(sender);
        }
    });
    Ok(response)
}

/// Open a connection to `origin`. A connection that fails on the network
/// before the request goes out is opened once more on a new circuit, as Tor
/// does when an exit fails a stream. The request was never sent, so the
/// retry is safe for every method.
async fn connect(
    shared: &Arc<Shared>,
    route: &Route,
    origin: &Origin,
) -> Result<SendRequest<Body>, Error> {
    match open(shared, route, &route.tor, origin).await {
        Err(error)
            if error.code() == ErrorCode::NetworkError && !shared.terminated().is_cancelled() =>
        {
            shared.logs.push(LogEntry::info(format!(
                "retrying on a new circuit after: {error}"
            )));
            open(shared, route, &route.tor.isolated(), origin).await
        }
        outcome => outcome,
    }
}

async fn open(
    shared: &Arc<Shared>,
    route: &Route,
    tor: &Arc<dyn Tor>,
    origin: &Origin,
) -> Result<SendRequest<Body>, Error> {
    let stream = tor
        .connect(origin.host.clone(), origin.port)
        .await
        .map_err(|e| route.client.error(e))?;
    let stream: Box<dyn Io> = if origin.https {
        let name = ServerName::try_from(origin.host.clone())
            .map_err(|_| Error::new(ErrorCode::Unsupported, "invalid TLS server name"))?;
        let tls = TlsConnector::from(route.tls.clone())
            .connect(name, stream)
            .await
            .map_err(tls_error)?;
        Box::new(tls)
    } else {
        stream
    };
    let (sender, connection) = hyper::client::conn::http1::handshake(TokioIo::new(stream))
        .await
        .map_err(http_error)?;
    let terminated = shared.terminated().clone();
    tokio::spawn(async move {
        tokio::select! {
            _ = connection => {}
            () = terminated.cancelled() => {}
        }
    });
    Ok(sender)
}

fn finish(
    shared: &Arc<Shared>,
    response: Response<Incoming>,
    url: &Url,
) -> Result<Response<Body>, Error> {
    let mut url = url.clone();
    url.set_fragment(None);
    let url: Uri = url
        .as_str()
        .parse()
        .map_err(|_| Error::new(ErrorCode::NetworkError, "response URL is not a valid URI"))?;
    let (mut parts, body) = response.into_parts();
    parts.extensions.insert(ResponseUrl(url));
    Ok(Response::from_parts(
        parts,
        Body::incoming(body, shared.termination()),
    ))
}

/// The base TLS configuration, which each worker copies.
pub(crate) static TLS: LazyLock<ClientConfig> = LazyLock::new(|| {
    install_crypto_provider();
    let roots = RootCertStore {
        roots: webpki_roots::TLS_SERVER_ROOTS.to_vec(),
    };
    let mut config = ClientConfig::builder()
        .with_root_certificates(roots)
        .with_no_client_auth();
    config.alpn_protocols = vec![b"http/1.1".to_vec()];
    config
});

/// A copy of `base` for one worker, with a fresh TLS session cache, so a
/// server cannot link two workers through a resumed TLS session.
pub(crate) fn worker_tls(base: &ClientConfig) -> Arc<ClientConfig> {
    let mut config = base.clone();
    config.resumption = Resumption::default();
    Arc::new(config)
}

fn tls_error(error: std::io::Error) -> Error {
    let violation = error
        .get_ref()
        .is_some_and(|inner| inner.is::<rustls::Error>());
    let code = if violation {
        ErrorCode::ProtocolError
    } else {
        ErrorCode::NetworkError
    };
    Error::new(code, format!("TLS: {error}"))
}

/// Whether `error` shows the connection closing before a response arrived.
fn closed_early(error: &hyper::Error) -> bool {
    error.is_incomplete_message()
        || error.is_canceled()
        || error
            .source()
            .is_some_and(|source| source.is::<std::io::Error>())
}

pub(crate) fn http_error(error: hyper::Error) -> Error {
    // A failure of the request's own body keeps its code.
    if let Some(error) = error.source().and_then(|s| s.downcast_ref::<Error>()) {
        return error.clone();
    }
    let code = if error.is_parse() {
        ErrorCode::ProtocolError
    } else {
        ErrorCode::NetworkError
    };
    Error::new(code, format!("HTTP: {error}"))
}
