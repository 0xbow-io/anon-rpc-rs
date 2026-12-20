use std::{
    sync::Arc,
    task::{self, Waker},
};

use channel::{mpsc, oneshot};
use http_url::{Host, ParseError, Url};
use poll_loop::Net;
use tls_stream::{TlsConfig, TlsError};

use crate::{
    Body, Error, ErrorCode, Headers, LogEntry, Method, Redirect, Request, RequestFields, Response,
    Value,
    client::{self, Answer, Conn, Halt, Head, Pump, Pumped, Transport, guarded},
    message::Parts,
    shelf::{Fit, Shelf},
    tor::{SharedClient, Tor, offer},
    worker::IDLE_AGE_MS,
};

pub(crate) const REDIRECTS_MAX: u32 = 20;
pub(crate) const ISOLATION_KEY_BYTES_MAX: usize = 256;
pub(crate) const SPANS_MAX: u32 = 64;

#[derive(Clone)]
pub(crate) struct Route {
    pub(crate) tor: Arc<dyn Tor>,
    pub(crate) client: SharedClient,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Origin {
    pub(crate) https: bool,
    pub(crate) host: String,
    pub(crate) port: u16,
    pub(crate) key: Option<String>,
}

impl Origin {
    fn of(url: &Url, key: Option<&str>) -> Origin {
        Origin {
            https: url.is_https(),
            host: url.host_str().to_owned(),
            port: url.port_or_default(),
            key: key.map(str::to_owned),
        }
    }

    pub(crate) fn serves(&self, url: &Url, key: Option<&str>) -> bool {
        self.https == url.is_https()
            && self.port == url.port_or_default()
            && self.host == url.host_str()
            && self.key.as_deref() == key
    }

    fn connect_host(&self, url: &Url) -> String {
        match url.host() {
            Host::Ipv6(address) => address.to_string(),
            Host::Domain(_) | Host::Ipv4(_) => self.host.clone(),
        }
    }
}

pub(crate) enum Inner {
    Booted(Result<Route, Error>),
    Watch(oneshot::Sender<Error>),
    Note(LogEntry),
    Span(&'static str, u64),
}

pub(crate) type Span = (&'static str, u64);

#[derive(Clone)]
pub(crate) struct Context {
    pub(crate) net: Arc<dyn Net>,
    pub(crate) tls: Arc<TlsConfig>,
    pub(crate) inner: mpsc::Sender<Inner>,
    pub(crate) spans: mpsc::Sender<Span>,
    pub(crate) shelf: Arc<Shelf>,
}

impl Context {
    pub(crate) fn checkout(&self, url: &Url, key: Option<&str>) -> Option<Box<Conn>> {
        let now_ms = self.net.now_ms();
        self.shelf.take(|conn| fit(conn, url, key, now_ms))
    }

    fn checkin(&self, mut conn: Box<Conn>) {
        if conn.term.is_none() {
            let (watch, term) = oneshot::channel();
            if !handed(&self.inner, Inner::Watch(watch)) {
                return;
            }
            conn.term = Some(term);
        }
        conn.since_ms = self.net.now_ms();
        self.shelf.put(conn);
    }

    fn span(&self, component: &'static str, started_ms: u64) {
        let elapsed_ms = self.net.now_ms().saturating_sub(started_ms);
        if !handed(&self.spans, (component, elapsed_ms)) {
            offer(&self.inner, Inner::Span(component, elapsed_ms));
        }
    }
}

fn handed<T>(sender: &mpsc::Sender<T>, value: T) -> bool {
    let mut cx = task::Context::from_waker(Waker::noop());
    let mut value = Some(value);
    let sent = sender.poll_send(&mut value, &mut cx);
    matches!(sent, task::Poll::Ready(Ok(()))) && value.is_none()
}

fn fit(conn: &mut Conn, url: &Url, key: Option<&str>, now_ms: u64) -> Fit {
    if now_ms.saturating_sub(conn.since_ms) >= IDLE_AGE_MS || !conn.is_watched() {
        return Fit::Drop;
    }
    if !conn.origin.serves(url, key) {
        return Fit::Keep;
    }
    if conn.is_open() { Fit::Take } else { Fit::Drop }
}

pub(crate) struct Trip {
    method: Method,
    headers: Headers,
    body: Body,
    redirect: Redirect,
    pub(crate) url: Url,
    pub(crate) key: Option<String>,
    hops: u32,
    replayable: bool,
}

impl Trip {
    pub(crate) fn new(request: Request, url: Url, key: Option<String>) -> Trip {
        let Request {
            method,
            url: _,
            headers,
            body,
            redirect,
            fields: _,
        } = request;
        let replayable = body.full().is_some();
        Trip {
            method,
            headers,
            body,
            redirect,
            url,
            key,
            hops: 0,
            replayable,
        }
    }
}

pub(crate) struct Job {
    pub(crate) trip: Trip,
    pub(crate) conn: Option<Box<Conn>>,
    pub(crate) reply: oneshot::Sender<Result<Response, Error>>,
    pub(crate) route: Route,
    pub(crate) context: Context,
    pub(crate) term: oneshot::Receiver<Error>,
}

struct Exchanged {
    parts: Parts,
    answer: Answer,
    conn: Box<Conn>,
}

pub(crate) async fn run(job: Job) {
    let Job {
        trip,
        conn,
        mut reply,
        route,
        context,
        mut term,
    } = job;
    let exchanged = guarded(exchange(trip, conn, &route, &context), &mut term, |cx| {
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
            context.checkin(conn);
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
        context.checkin(conn);
    }
}

pub(crate) enum Caller {
    Done(Result<Response, Error>),
    Loop(Request),
    Resume(Trip),
}

pub(crate) async fn on_caller(context: &Context, request: Request) -> Caller {
    let (Ok(key), Ok(url)) = (
        isolation_key(request.fields.as_ref()),
        request_url(&request.url),
    ) else {
        return Caller::Loop(request);
    };
    let Some(mut conn) = context.checkout(&url, key.as_deref()) else {
        return Caller::Loop(request);
    };
    let Some(mut term) = conn.term.take() else {
        return Caller::Loop(request);
    };
    let mut trip = Trip::new(request, url, key);
    let answer = guarded(hop(context, &mut conn, &mut trip), &mut term, |_| false).await;
    let answer = match answer {
        Ok(Ok(answer)) => answer,
        Ok(Err(error)) | Err(Halt::Terminated(error)) => return Caller::Done(Err(error)),
        Err(Halt::Dropped) => return Caller::Done(Err(Error::closed())),
    };
    match after(trip, answer, conn) {
        Ok(Hop::Done(exchanged)) => Caller::Done(deliver(context, exchanged, term)),
        Ok(Hop::Next(trip)) => Caller::Resume(trip),
        Err(error) => Caller::Done(Err(error)),
    }
}

fn deliver(
    context: &Context,
    exchanged: Exchanged,
    term: oneshot::Receiver<Error>,
) -> Result<Response, Error> {
    let Exchanged {
        parts,
        answer,
        mut conn,
    } = exchanged;
    if let Some(settled) = client::settled(&mut conn, &answer.body) {
        let reusable = settled.keep_alive && conn.inbox.is_empty();
        if settled.data.is_some() {
            context.span("body", context.net.now_ms());
        }
        let body = settled.data.map_or_else(Body::empty, Body::from);
        if reusable {
            conn.term = Some(term);
            context.checkin(conn);
        }
        return Ok(Response::from_parts(parts, body));
    }
    let (pump, body) = client::incoming();
    let pumping = pumped(context.clone(), conn, answer.body, pump, term);
    context
        .net
        .spawn(Box::pin(pumping))
        .map_err(|_| Error::closed())?;
    Ok(Response::from_parts(parts, body))
}

async fn pumped(
    context: Context,
    conn: Box<Conn>,
    body: http1::Body,
    pump: Pump,
    mut term: oneshot::Receiver<Error>,
) {
    let started_ms = context.net.now_ms();
    let pumped = client::pump(conn, body, pump, &mut term).await;
    context.span("body", started_ms);
    if let Pumped::Reusable(mut conn) = pumped {
        conn.term = Some(term);
        context.checkin(conn);
    }
}

fn finished(mut answer: Answer, conn: Box<Conn>, url: Url) -> Exchanged {
    let parts = Parts {
        status: answer.status,
        headers: std::mem::take(&mut answer.headers),
        url: url.into_string_without_fragment(),
    };
    Exchanged {
        parts,
        answer,
        conn,
    }
}

enum Hop {
    Done(Exchanged),
    Next(Trip),
}

async fn exchange(
    mut trip: Trip,
    mut conn: Option<Box<Conn>>,
    route: &Route,
    context: &Context,
) -> Result<Exchanged, Error> {
    // Bound: each turn follows one redirect, and `after` ends the trip past REDIRECTS_MAX hops.
    loop {
        let mut used = match conn.take() {
            Some(conn) => conn,
            None => open(context, route, &trip.url, trip.key.as_deref()).await?,
        };
        let answer = hop(context, &mut used, &mut trip).await?;
        match after(trip, answer, used)? {
            Hop::Done(exchanged) => return Ok(exchanged),
            Hop::Next(next) => trip = next,
        }
    }
}

fn after(mut trip: Trip, answer: Answer, conn: Box<Conn>) -> Result<Hop, Error> {
    let status = answer.status;
    if !is_redirect(status) || trip.redirect == Redirect::Manual {
        return Ok(Hop::Done(finished(answer, conn, trip.url)));
    }
    if trip.redirect == Redirect::Error {
        return Err(network(
            "redirect refused: the request's redirect mode is error",
        ));
    }
    let Some(location) = answer.headers.get("location").map(<[u8]>::to_vec) else {
        return Ok(Hop::Done(finished(answer, conn, trip.url)));
    };
    drop((answer, conn));
    let next = std::str::from_utf8(&location)
        .ok()
        .and_then(|location| trip.url.join(location).ok())
        .ok_or_else(|| network("redirect to an invalid or non-HTTP URL"))?;
    if trip.hops == REDIRECTS_MAX {
        return Err(network("too many redirects"));
    }
    let method = std::mem::replace(&mut trip.method, Method::GET);
    trip.method = redirected(
        status,
        method,
        &mut trip.headers,
        &mut trip.body,
        &mut trip.replayable,
    )?;
    if !next.same_origin(&trip.url) {
        trip.headers.remove("authorization");
    }
    trip.url = next;
    trip.hops += 1;
    Ok(Hop::Next(trip))
}

async fn hop(context: &Context, conn: &mut Conn, trip: &mut Trip) -> Result<Answer, Error> {
    let Trip {
        method,
        headers,
        body,
        url,
        ..
    } = trip;
    let head = Head {
        method: method.as_str(),
        target: url.path_and_query(),
        authority: url.authority(),
        headers,
    };
    let started_ms = context.net.now_ms();
    client::send(conn, &head, body).await?;
    let answer = client::receive(conn, method.as_str()).await?;
    context.span("head", started_ms);
    Ok(answer)
}

async fn open(
    context: &Context,
    route: &Route,
    url: &Url,
    key: Option<&str>,
) -> Result<Box<Conn>, Error> {
    if let Some(conn) = context.checkout(url, key) {
        return Ok(conn);
    }
    connect(context, route, Origin::of(url, key), url).await
}

async fn connect(
    context: &Context,
    route: &Route,
    origin: Origin,
    url: &Url,
) -> Result<Box<Conn>, Error> {
    let started_ms = context.net.now_ms();
    let host = origin.connect_host(url);
    let opened = route.tor.connect(host.clone(), origin.port).await;
    let stream = match opened {
        Ok(stream) => stream,
        Err(error) => return Err(route.client.error(error).await),
    };
    context.span("stream", started_ms);
    if !origin.https {
        return Ok(Conn::new(Transport::Plain(stream), started_ms, origin));
    }
    let started_ms = context.net.now_ms();
    let tls = tls_stream::connect(&context.tls, &host, stream, &context.net)
        .await
        .map_err(|error| tls_error(&error))?;
    context.span("tls", started_ms);
    Ok(Conn::new(Transport::Tls(Box::new(tls)), started_ms, origin))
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
