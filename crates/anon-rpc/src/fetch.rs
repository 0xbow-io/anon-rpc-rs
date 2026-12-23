use std::{
    sync::Arc,
    task::{self, Waker},
};

use channel::{mpsc, oneshot};
use http_url::{Host, ParseError, Url};
use poll_loop::{Net, NetError};
use tls_stream::{TlsConfig, TlsError};

use crate::{
    Body, Error, ErrorCode, Headers, LogEntry, Method, Redirect, Request, RequestFields, Response,
    Value,
    base::Base,
    client::{self, Answer, Conn, Halt, Head, Pump, Pumped, Transport, guarded},
    coding,
    log::Phase,
    message::Parts,
    shelf::{Fit, Shelf},
    stall,
    tor::{SharedClient, Tor, offer},
    worker::IDLE_AGE_MS,
};

pub(crate) const REDIRECTS_MAX: u32 = 20;
pub(crate) const ISOLATION_KEY_BYTES_MAX: usize = 256;
pub(crate) const SPANS_MAX: u32 = 256;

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
    Booted(Box<Result<Route, Error>>),
    Booting(Arc<dyn Tor>),
    Note(LogEntry),
    Span(Phase, u64),
}

pub(crate) type Span = (Phase, u64);
pub(crate) type Term = oneshot::Sender<Error>;

#[derive(Clone)]
pub(crate) struct Context {
    pub(crate) net: Arc<dyn Net>,
    pub(crate) tls: Arc<TlsConfig>,
    pub(crate) inner: mpsc::Sender<Inner>,
    pub(crate) spans: mpsc::Sender<Span>,
    pub(crate) shelf: Arc<Shelf>,
    pub(crate) base: Arc<Base>,
    pub(crate) terms: mpsc::Sender<Term>,
}

impl Context {
    fn checkout(&self, url: &Url, key: Option<&str>, now_ms: u64) -> Option<Box<Conn>> {
        self.shelf.take(|conn| fit(conn, url, key, now_ms))
    }

    fn checkin(&self, conn: Box<Conn>) {
        self.shelf.put(conn);
    }

    fn span(&self, phase: Phase, started_ms: u64) -> u64 {
        let now_ms = self.net.now_ms();
        self.span_of(phase, now_ms.saturating_sub(started_ms));
        now_ms
    }

    fn span_of(&self, phase: Phase, elapsed_ms: u64) {
        if !handed(&self.spans, (phase, elapsed_ms)) {
            offer(&self.inner, Inner::Span(phase, elapsed_ms));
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
    gzip: bool,
}

impl Trip {
    pub(crate) fn new(request: Request, url: Url, key: Option<String>) -> Trip {
        let Request {
            method,
            url: _,
            mut headers,
            body,
            redirect,
            fields: _,
        } = request;
        let replayable = body.full().is_some();
        let gzip = coding::ask(&mut headers);
        Trip {
            method,
            headers,
            body,
            redirect,
            url,
            key,
            hops: 0,
            replayable,
            gzip,
        }
    }
}

pub(crate) struct Ticket {
    pub(crate) trip: Trip,
    pub(crate) route: Route,
    pub(crate) term: oneshot::Receiver<Error>,
}

struct Exchanged {
    parts: Parts,
    answer: Answer,
    conn: Box<Conn>,
    gunzip: bool,
}

pub(crate) async fn ticketed(context: &Context, ticket: Ticket) -> Result<Response, Error> {
    let Ticket {
        trip,
        route,
        mut term,
    } = ticket;
    let exchanged = guarded(exchange(trip, &route, context), &mut term, |_| false).await;
    let mut exchanged = match exchanged {
        Ok(Ok(exchanged)) => exchanged,
        Ok(Err(error)) | Err(Halt::Terminated(error)) => return Err(error),
        Err(Halt::Dropped) => return Err(Error::closed()),
    };
    let term = exchanged.conn.term.take().unwrap_or(term);
    Ok(deliver(context, exchanged, term))
}

pub(crate) enum Caller {
    Done(Result<Response, Error>),
    Loop(Request),
    Miss(Trip),
    Resume(Trip),
}

pub(crate) fn direct(context: &Context, trip: &Trip) -> Option<(Route, oneshot::Receiver<Error>)> {
    if trip.key.is_some() || context.shelf.is_closed() {
        return None;
    }
    let route = context.base.get()?;
    let (term, stop) = oneshot::channel();
    if !handed(&context.terms, term) || context.shelf.is_closed() {
        return None;
    }
    Some((route.clone(), stop))
}

pub(crate) async fn on_caller(context: &Context, request: Request) -> Caller {
    let (Ok(key), Ok(url)) = (
        isolation_key(request.fields.as_ref()),
        request_url(&request.url),
    ) else {
        return Caller::Loop(request);
    };
    let started_ms = context.net.now_ms();
    let mut trip = Trip::new(request, url, key);
    let Some(mut conn) = context.checkout(&trip.url, trip.key.as_deref(), started_ms) else {
        return Caller::Miss(trip);
    };
    let Some(mut term) = conn.term.take() else {
        return Caller::Miss(trip);
    };
    let hopped = hop(context, &mut conn, &mut trip, started_ms);
    let answer = guarded(hopped, &mut term, |_| false).await;
    let answer = match answer {
        Ok(Ok(answer)) => answer,
        Ok(Err(error)) | Err(Halt::Terminated(error)) => return Caller::Done(Err(error)),
        Err(Halt::Dropped) => return Caller::Done(Err(Error::closed())),
    };
    match after(trip, answer, conn) {
        Ok(Hop::Done(exchanged)) => Caller::Done(Ok(deliver(context, exchanged, term))),
        Ok(Hop::Next(trip)) => Caller::Resume(trip),
        Err(error) => Caller::Done(Err(error)),
    }
}

fn deliver(context: &Context, exchanged: Exchanged, term: oneshot::Receiver<Error>) -> Response {
    let Exchanged {
        parts,
        answer,
        mut conn,
        gunzip,
    } = exchanged;
    let decoded = |body: Body| {
        if gunzip {
            coding::gunzipped(body)
        } else {
            body
        }
    };
    if let Some(settled) = client::settled(&mut conn, &answer.body) {
        let reusable = settled.keep_alive && conn.reusable && conn.inbox.is_empty();
        if settled.data.is_some() {
            context.span_of(Phase::Body, 0);
        }
        let body = settled.data.map_or_else(Body::empty, Body::from);
        if reusable {
            conn.term = Some(term);
            context.checkin(conn);
        }
        return Response::from_parts(parts, decoded(body));
    }
    let (pump, incoming) = client::incoming(Arc::clone(&context.shelf));
    let pumping = pumped(context.clone(), conn, answer.body, pump, term);
    let body = incoming.pumped_by(Box::pin(pumping));
    Response::from_parts(parts, decoded(body))
}

async fn pumped(
    context: Context,
    conn: Box<Conn>,
    body: http1::Body,
    pump: Pump,
    mut term: oneshot::Receiver<Error>,
) {
    let started_ms = context.net.now_ms();
    let mut pump = pump;
    let pumped = client::pump(conn, body, &mut pump, &mut term).await;
    let ended_ms = context.span(Phase::Body, started_ms);
    if let Pumped::Reusable(mut conn) = pumped {
        conn.since_ms = ended_ms;
        conn.term = Some(term);
        if let Some(back) = pump.back.take() {
            drop(back.send(conn));
        }
    }
    drop(pump);
}

fn finished(mut answer: Answer, conn: Box<Conn>, url: Url, gzip: bool) -> Exchanged {
    let gunzip = coding::decodes(gzip, &mut answer.headers, &answer.body);
    let parts = Parts {
        status: answer.status,
        headers: std::mem::take(&mut answer.headers),
        url: url.into_string_without_fragment(),
    };
    Exchanged {
        parts,
        answer,
        conn,
        gunzip,
    }
}

enum Hop {
    Done(Exchanged),
    Next(Trip),
}

async fn exchange(mut trip: Trip, route: &Route, context: &Context) -> Result<Exchanged, Error> {
    // Bound: each turn follows one redirect, and `after` ends the trip past REDIRECTS_MAX hops.
    loop {
        let started_ms = context.net.now_ms();
        let key = trip.key.as_deref();
        let mut used = match context.checkout(&trip.url, key, started_ms) {
            Some(conn) => conn,
            None => connect(context, route, Origin::of(&trip.url, key), &trip.url).await?,
        };
        let answer = hop(context, &mut used, &mut trip, started_ms).await?;
        match after(trip, answer, used)? {
            Hop::Done(exchanged) => return Ok(exchanged),
            Hop::Next(next) => trip = next,
        }
    }
}

fn after(mut trip: Trip, answer: Answer, conn: Box<Conn>) -> Result<Hop, Error> {
    let status = answer.status;
    if !is_redirect(status) || trip.redirect == Redirect::Manual {
        return Ok(Hop::Done(finished(answer, conn, trip.url, trip.gzip)));
    }
    if trip.redirect == Redirect::Error {
        return Err(network(
            "redirect refused: the request's redirect mode is error",
        ));
    }
    let Some(location) = answer.headers.get("location").map(<[u8]>::to_vec) else {
        return Ok(Hop::Done(finished(answer, conn, trip.url, trip.gzip)));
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

async fn hop(
    context: &Context,
    conn: &mut Conn,
    trip: &mut Trip,
    started_ms: u64,
) -> Result<Answer, Error> {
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
    client::send(conn, &head, body).await?;
    let answer = client::receive(conn, method.as_str()).await?;
    conn.since_ms = context.span(Phase::Head, started_ms);
    Ok(answer)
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
    let started_ms = context.span(Phase::Stream, started_ms);
    if !origin.https {
        return Ok(Conn::new(Transport::Plain(stream), started_ms, origin));
    }
    let known = context.shelf.known(&origin);
    let (stream, answered) = stall::watched(stream);
    let handshake = tls_stream::connect_known(&context.tls, &host, stream, &context.net, known);
    let handshaken = stall::unless_stalled(handshake, answered, &context.net).await;
    let mut tls = handshaken
        .ok_or_else(stall::stalled)?
        .map_err(|error| tls_error(&error))?;
    if let Some(learned) = tls.take_learned() {
        context.shelf.learn(&origin, learned);
    }
    context.span(Phase::Tls, started_ms);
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
    let failure = Error::new(code, format!("TLS: {error}"));
    match error {
        TlsError::Net(NetError::Failed(kind)) => client::tor_kind(failure, kind),
        _ => failure,
    }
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
