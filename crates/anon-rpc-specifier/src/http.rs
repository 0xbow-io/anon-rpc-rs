use std::{
    sync::{Arc, LazyLock},
    time::Duration,
};

use bytes::Bytes;
use http::{Method, Request, header};
use http_body_util::{BodyExt as _, Full, Limited};
use hyper_util::rt::TokioIo;
use rustls::{ClientConfig, RootCertStore, pki_types::ServerName};
use tokio::net::TcpStream;
use tokio_rustls::TlsConnector;

const MAX_BODY: usize = 16 * 1024 * 1024;
const TIMEOUT: Duration = Duration::from_secs(60);

static TLS: LazyLock<Result<Arc<ClientConfig>, String>> = LazyLock::new(|| {
    let roots = RootCertStore {
        roots: webpki_roots::TLS_SERVER_ROOTS.to_vec(),
    };
    let config =
        ClientConfig::builder_with_provider(Arc::new(rustls::crypto::ring::default_provider()))
            .with_safe_default_protocol_versions()
            .map_err(|e| format!("TLS configuration: {e}"))?
            .with_root_certificates(roots)
            .with_no_client_auth();
    Ok(Arc::new(config))
});
const REDIRECTS_MAX: usize = 20;
type Answer = (u16, Option<String>, Vec<u8>);
pub async fn send(
    method: Method,
    url: &str,
    content_type: &str,
    body: Vec<u8>,
) -> Result<(u16, Vec<u8>), String> {
    let exchange = exchange(method, url, Some(content_type), body, MAX_BODY);
    let (status, _, body) = tokio::time::timeout(TIMEOUT, exchange)
        .await
        .map_err(|_| format!("no response within {}s", TIMEOUT.as_secs()))??;
    Ok((status, body))
}
pub async fn get(url: &str, cap: usize) -> Result<(u16, Vec<u8>), String> {
    let mut url = url::Url::parse(url).map_err(|e| format!("invalid URL: {e}"))?;
    for _ in 0..=REDIRECTS_MAX {
        let exchange = exchange(Method::GET, url.as_str(), None, Vec::new(), cap);
        let (status, location, body) = tokio::time::timeout(TIMEOUT, exchange)
            .await
            .map_err(|_| format!("no response within {}s", TIMEOUT.as_secs()))??;
        match location {
            Some(location) if matches!(status, 301 | 302 | 303 | 307 | 308) => {
                url = url
                    .join(&location)
                    .map_err(|e| format!("invalid redirect: {e}"))?;
            }
            _ => return Ok((status, body)),
        }
    }
    Err("too many redirects".to_owned())
}

async fn exchange(
    method: Method,
    url: &str,
    content_type: Option<&str>,
    body: Vec<u8>,
    cap: usize,
) -> Result<Answer, String> {
    let parsed = url::Url::parse(url).map_err(|e| format!("invalid URL: {e}"))?;
    let host = parsed.host_str().ok_or("URL has no host")?.to_owned();
    let port = parsed.port_or_known_default().ok_or("URL has no port")?;
    let target = &parsed[url::Position::BeforePath..url::Position::AfterQuery];
    let mut request = Request::builder().method(method).uri(target).header(
        header::HOST,
        parsed[url::Position::BeforeHost..url::Position::AfterPort].to_owned(),
    );
    if let Some(content_type) = content_type {
        request = request
            .header(header::CONTENT_TYPE, content_type)
            .header(header::ACCEPT, "application/json");
    }
    let request = request
        .body(Full::new(Bytes::from(body)))
        .map_err(|e| format!("invalid request: {e}"))?;
    let tcp = TcpStream::connect((host.trim_matches(['[', ']']), port))
        .await
        .map_err(|e| format!("connect to {host}: {e}"))?;
    let response = match parsed.scheme() {
        "https" => {
            let name = ServerName::try_from(host.trim_matches(['[', ']']).to_owned())
                .map_err(|e| format!("invalid host name: {e}"))?;
            let tls = TlsConnector::from(TLS.clone()?)
                .connect(name, tcp)
                .await
                .map_err(|e| format!("TLS with {host}: {e}"))?;
            round_trip(TokioIo::new(tls), request).await?
        }
        "http" => round_trip(TokioIo::new(tcp), request).await?,
        scheme => return Err(format!("unsupported URL scheme {scheme}")),
    };
    let status = response.status().as_u16();
    let location = response
        .headers()
        .get(header::LOCATION)
        .and_then(|value| value.to_str().ok())
        .map(str::to_owned);
    let body = Limited::new(response.into_body(), cap)
        .collect()
        .await
        .map_err(|e| format!("read the response: {e}"))?
        .to_bytes()
        .to_vec();
    Ok((status, location, body))
}

async fn round_trip<T>(
    io: TokioIo<T>,
    request: Request<Full<Bytes>>,
) -> Result<http::Response<hyper::body::Incoming>, String>
where
    T: tokio::io::AsyncRead + tokio::io::AsyncWrite + Send + Unpin + 'static,
{
    let (mut sender, connection) = hyper::client::conn::http1::handshake(io)
        .await
        .map_err(|e| format!("HTTP handshake: {e}"))?;
    tokio::spawn(connection);
    sender
        .send_request(request)
        .await
        .map_err(|e| format!("HTTP request: {e}"))
}
