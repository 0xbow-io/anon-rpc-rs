use std::sync::Arc;

use channel::{mpsc, oneshot};
use http_url::{Host, ParseError, Url};
use poll_loop::Net;
use tls_stream::{TlsConfig, TlsError};

use crate::{
    Body, Error, ErrorCode, Headers, LogEntry, Method, Redirect, Request, RequestFields, Response,
    Value,
    client::{self, Answer, Conn, Halt, Head, Pumped, guarded},
    message::Parts,
    tor::{SharedClient, Tor, offer},
};

pub(crate) const REDIRECTS_MAX: u32 = 20;
pub(crate) const ISOLATION_KEY_BYTES_MAX: usize = 256;

#[derive(Clone)]
pub(crate) struct Route {
    pub(crate) tor: Arc<dyn Tor>,
    pub(crate) client: SharedClient,
    pub(crate) key: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Origin {
    pub(crate) https: bool,
    pub(crate) host: String,
    pub(crate) port: u16,
    pub(crate) key: Option<String>,
}

pub(crate) enum Inner {
    Booted(Result<Route, Error>),
    Checkout(Origin, oneshot::Sender<Option<Conn>>),
    Checkin(Origin, Conn),
    Note(LogEntry),
}

#[derive(Clone)]
pub(crate) struct Context {
    pub(crate) net: Arc<dyn Net>,
    pub(crate) tls: Arc<TlsConfig>,
    pub(crate) inner: mpsc::Sender<Inner>,
}

impl Context {
    async fn checkout(&self, origin: &Origin) -> Option<Conn> {
        let (reply, answer) = oneshot::channel();
        self.inner
            .send(Inner::Checkout(origin.clone(), reply))
            .await
            .ok()?;
        answer.await.ok().flatten()
    }

    fn checkin(&self, origin: Origin, mut conn: Conn) {
        conn.since_ms = self.net.now_ms();
        offer(&self.inner, Inner::Checkin(origin, conn));
    }

    fn span(&self, component: &'static str, started_ms: u64) {
        let elapsed_ms = self.net.now_ms().saturating_sub(started_ms);
        offer(
            &self.inner,
            Inner::Note(LogEntry::span(component, elapsed_ms)),
        );
    }
}

pub(crate) struct Job {
    pub(crate) request: Request,
    pub(crate) reply: oneshot::Sender<Result<Response, Error>>,
    pub(crate) route: Route,
    pub(crate) context: Context,
    pub(crate) term: oneshot::Receiver<Error>,
}

struct Exchanged {
    parts: Parts,
    answer: Answer,
    conn: Conn,
    origin: Origin,
}

pub(crate) async fn run(job: Job) {
    let Job {
        request,
        mut reply,
        route,
        context,
        mut term,
    } = job;
    let exchanged = guarded(exchange(request, &route, &context), &mut term, |cx| {
        reply.poll_canceled(cx).is_ready()
    })
    .await;
    let exchanged = match exchanged {
        Ok(Ok(exchanged)) => exchanged,
        Ok(Err(error)) | Err(Halt::Terminated(error)) => {
            let _ = reply.send(Err(error));
            return;
        }
        Err(Halt::Dropped) => return,
    };
    let Exchanged {
        parts,
        answer,
        mut conn,
        origin,
    } = exchanged;
    if let Some(settled) = client::settled(&mut conn, &answer.body) {
        let reusable = settled.keep_alive && conn.inbox.is_empty();
        let spanned = settled.data.is_some();
        let body = settled.data.map_or_else(Body::empty, Body::from);
        let sent = reply.send(Ok(Response::from_parts(parts, body))).is_ok();
        if spanned {
            context.span("body", context.net.now_ms());
        }
        if sent && reusable {
            context.checkin(origin, conn);
        }
        return;
    }
    let (pump, body) = client::incoming();
    if reply.send(Ok(Response::from_parts(parts, body))).is_err() {
        return;
    }
    let started_ms = context.net.now_ms();
    let pumped = client::pump(conn, answer.body, pump, &mut term).await;
    context.span("body", started_ms);
    if let Pumped::Reusable(conn) = pumped {
        context.checkin(origin, conn);
    }
}

async fn exchange(request: Request, route: &Route, context: &Context) -> Result<Exchanged, Error> {
    let Request {
        mut method,
        url,
        mut headers,
        mut body,
        redirect,
        fields: _,
    } = request;
    let mut url = request_url(&url)?;
    let mut replayable = body.full().is_some();
    for redirects in 0..=REDIRECTS_MAX {
        let (answer, conn, origin) =
            send(context, route, &method, &url, &headers, &mut body).await?;
        let status = answer.status;
        let location = answer.headers.get("location").map(<[u8]>::to_vec);
        let finished = |answer: Answer, conn, origin| Exchanged {
            parts: client::parts(&answer, url.without_fragment().as_str().to_owned()),
            answer,
            conn,
            origin,
        };
        if !is_redirect(status) || redirect == Redirect::Manual {
            return Ok(finished(answer, conn, origin));
        }
        if redirect == Redirect::Error {
            return Err(network(
                "redirect refused: the request's redirect mode is error",
            ));
        }
        let Some(location) = location else {
            return Ok(finished(answer, conn, origin));
        };
        drop((answer, conn));
        let next = std::str::from_utf8(&location)
            .ok()
            .and_then(|location| url.join(location).ok())
            .ok_or_else(|| network("redirect to an invalid or non-HTTP URL"))?;
        if redirects == REDIRECTS_MAX {
            break;
        }
        method = redirected(status, method, &mut headers, &mut body, &mut replayable)?;
        if !next.same_origin(&url) {
            headers.remove("authorization");
        }
        url = next;
    }
    Err(network("too many redirects"))
}

fn redirected(
    status: u16,
    method: Method,
    headers: &mut Headers,
    body: &mut Body,
    replayable: &mut bool,
) -> Result<Method, Error> {
    if status != 303 && !*replayable {
        return Err(Error::new(
            ErrorCode::Unsupported,
            "a redirect would resend a streamed request body, which cannot be replayed",
        ));
    }
    let to_get = match status {
        301 | 302 => method == Method::POST,
        303 => method != Method::GET && method != Method::HEAD,
        _ => false,
    };
    if !to_get {
        return Ok(method);
    }
    *body = Body::empty();
    *replayable = true;
    for name in [
        "content-encoding",
        "content-language",
        "content-location",
        "content-type",
        "content-length",
    ] {
        headers.remove(name);
    }
    Ok(Method::GET)
}

fn network(message: &str) -> Error {
    Error::new(ErrorCode::NetworkError, message)
}

pub(crate) fn request_url(text: &str) -> Result<Url, Error> {
    let url = Url::parse(text).map_err(|error| match error {
        ParseError::Scheme => Error::new(
            ErrorCode::Unsupported,
            "unsupported URL scheme: only http and https are supported",
        ),
        _ => Error::new(ErrorCode::Unsupported, "request URL must be absolute"),
    })?;
    if url.has_userinfo() {
        return Err(Error::new(
            ErrorCode::Unsupported,
            "URLs with userinfo are not supported",
        ));
    }
    Ok(url)
}

fn is_redirect(status: u16) -> bool {
    matches!(status, 301 | 302 | 303 | 307 | 308)
}

async fn send(
    context: &Context,
    route: &Route,
    method: &Method,
    url: &Url,
    headers: &Headers,
    body: &mut Body,
) -> Result<(Answer, Conn, Origin), Error> {
    let origin = Origin {
        https: url.is_https(),
        host: match url.host() {
            Host::Ipv6(address) => address.to_string(),
            Host::Domain(_) | Host::Ipv4(_) => url.host_str().to_owned(),
        },
        port: url.port_or_default(),
        key: route.key.clone(),
    };
    let mut conn = match context.checkout(&origin).await {
        Some(conn) => conn,
        None => connect(context, route, &origin).await?,
    };
    let head = Head {
        method: method.as_str(),
        target: url.path_and_query(),
        authority: url.authority(),
        headers,
    };
    let started_ms = context.net.now_ms();
    client::send(&mut conn, &head, body).await?;
    let answer = client::receive(&mut conn, method.as_str()).await?;
    context.span("head", started_ms);
    Ok((answer, conn, origin))
}

async fn connect(context: &Context, route: &Route, origin: &Origin) -> Result<Conn, Error> {
    let started_ms = context.net.now_ms();
    let opened = route.tor.connect(origin.host.clone(), origin.port).await;
    let stream = match opened {
        Ok(stream) => stream,
        Err(error) => return Err(route.client.error(error).await),
    };
    context.span("stream", started_ms);
    if !origin.https {
        return Ok(Conn::new(stream, started_ms));
    }
    let started_ms = context.net.now_ms();
    let tls = tls_stream::connect(&context.tls, &origin.host, stream, &context.net)
        .await
        .map_err(|error| tls_error(&error))?;
    context.span("tls", started_ms);
    Ok(Conn::new(Box::new(tls), started_ms))
}

fn tls_error(error: &TlsError) -> Error {
    let code = match error {
        TlsError::ServerName => {
            return Error::new(ErrorCode::Unsupported, "invalid TLS server name");
        }
        TlsError::Net(_) => ErrorCode::NetworkError,
        TlsError::Roots | TlsError::Entropy => ErrorCode::InternalError,
        _ if error.is_protocol_violation() => ErrorCode::ProtocolError,
        _ => ErrorCode::NetworkError,
    };
    Error::new(code, format!("TLS: {error}"))
}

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
        Some(Value::String(key)) if (1..=ISOLATION_KEY_BYTES_MAX).contains(&key.len()) => {
            Ok(Some(key.clone()))
        }
        Some(_) => invalid("anonOptions.isolationKey must be a string of 1 to 256 bytes"),
    }
}

pub(crate) fn anon_options(entries: &[(String, Value)]) -> (Option<&Value>, Option<&Value>) {
    let options = last(entries, "anonOptions");
    let key = match options {
        Some(Value::Map(options)) => last(options, "isolationKey"),
        _ => None,
    };
    (options, key)
}

fn last<'e>(entries: &'e [(String, Value)], name: &str) -> Option<&'e Value> {
    entries
        .iter()
        .rev()
        .find(|(n, _)| n == name)
        .map(|(_, value)| value)
}
