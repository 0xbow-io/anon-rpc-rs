use std::{sync::Arc, task};

use channel::{mpsc, oneshot};
use http_url::{Host, ParseError, Url};
use poll_loop::Net;
use tls_stream::{Negotiated, TlsConfig, TlsError};

use crate::{
    Body, Error, ErrorCode, Headers, LogEntry, Method, Redirect, Request, RequestFields, Response,
    Value,
    base::Base,
    client::{self, Answer, Conn, Halt, Head, Pump, Pumped, Transport, guarded},
    coding,
    late::first_free,
    log::Phase,
    message::Parts,
    multiplex::{self, Drive, Mux, Reply, Started},
    network::{Name, Network, SharedClient, offer},
    shelf::{Fit, Joined, Leading, Link, Offer, Shelf},
    stall,
    worker::IDLE_AGE_MS,
};

pub(crate) const REDIRECTS_MAX: u32 = 20;
pub(crate) const ISOLATION_KEY_BYTES_MAX: usize = 256;
pub(crate) const SPANS_MAX: u32 = 256;
pub(crate) const RESENDS_MAX: u32 = 1;
pub(crate) const JOINS_MAX: u32 = 2;
pub(crate) const HANDSHAKES_MAX: u32 = 2;

#[derive(Clone)]
pub(crate) struct Route {
    pub(crate) network: Arc<dyn Network>,
    pub(crate) client: SharedClient,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Origin {
    pub(crate) https: bool,
    pub(crate) host: Arc<str>,
    pub(crate) port: u16,
    pub(crate) key: Option<Arc<str>>,
}

impl Origin {
    fn of(url: &Url, key: Option<&str>) -> Origin {
        Origin {
            https: url.is_https(),
            host: Arc::from(url.host_str()),
            port: url.port_or_default(),
            key: key.map(Arc::from),
        }
    }

    pub(crate) fn serves(&self, url: &Url, key: Option<&str>) -> bool {
        self.https == url.is_https()
            && self.port == url.port_or_default()
            && &*self.host == url.host_str()
            && self.key.as_deref() == key
    }

    fn connect_host(&self, url: &Url) -> String {
        match url.host() {
            Host::Ipv6(address) => address.to_string(),
            Host::Domain(_) | Host::Ipv4(_) => self.host.to_string(),
        }
    }
}

pub(crate) enum Inner {
    Booted(Box<Result<Route, Error>>),
    Booting(Arc<dyn Network>),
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

pub(crate) fn handed<T>(sender: &mpsc::Sender<T>, value: T) -> bool {
    let mut value = Some(value);
    let sent = sender.try_send(&mut value);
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
    pub(crate) method: Method,
    pub(crate) headers: Headers,
    pub(crate) body: Body,
    redirect: Redirect,
    pub(crate) url: Url,
    pub(crate) key: Option<String>,
    hops: u32,
    resends: u32,
    replayable: bool,
    released: bool,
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
            resends: 0,
            replayable,
            released: false,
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
        Ok(Ok(Exchange::H1(exchanged))) => exchanged,
        Ok(Ok(Exchange::H2(response))) => return Ok(response),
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
    if trip.url.is_https()
        && let Some(drive) = context.shelf.mux(&trip.url, trip.key.as_deref())
    {
        return over_mux(context, drive, trip, started_ms).await;
    }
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
        Ok(Err(error)) => {
            return released(trip, error)
                .map_or_else(|error| Caller::Done(Err(error)), Caller::Miss);
        }
        Err(Halt::Terminated(error)) => return Caller::Done(Err(error)),
        Err(Halt::Dropped) => return Caller::Done(Err(Error::closed())),
    };
    match after(trip, answer, conn) {
        Ok(Hop::Done(exchanged)) => Caller::Done(Ok(deliver(context, exchanged, term))),
        Ok(Hop::Next(trip)) => Caller::Resume(trip),
        Err(error) => Caller::Done(Err(error)),
    }
}

async fn over_mux(context: &Context, drive: Drive, trip: Trip, started_ms: u64) -> Caller {
    match drive.send(trip).await {
        Reply::Answer {
            trip,
            status,
            headers,
            body,
        } => {
            context.span(Phase::Head, started_ms);
            match follow(trip, status, &headers) {
                Ok(Next::Done(trip)) => Caller::Done(Ok(answered(trip, status, headers, body))),
                Ok(Next::Follow(next)) => Caller::Resume(next),
                Err(error) => Caller::Done(Err(error)),
            }
        }
        Reply::Unsent(trip, error) => match resent(trip, error) {
            Ok(trip) => Caller::Miss(trip),
            Err(error) => Caller::Done(Err(error)),
        },
        Reply::Failed(error) => Caller::Done(Err(error)),
    }
}

fn released(mut trip: Trip, error: Error) -> Result<Trip, Error> {
    let resends = error.is_unsent() && !sim_canary!("released-connection-fails-the-call");
    if resends && trip.replayable && !trip.released {
        trip.released = true;
        Ok(trip)
    } else {
        Err(error)
    }
}

fn resent(mut trip: Trip, error: Error) -> Result<Trip, Error> {
    if trip.resends >= RESENDS_MAX && !sim_canary!("mux-sends-three-times") {
        return Err(error);
    }
    trip.resends += 1;
    Ok(trip)
}

fn answered(trip: Trip, status: u16, mut headers: Headers, body: Body) -> Response {
    let has_body = trip.method != Method::HEAD && !matches!(status, 204 | 304);
    let body = if coding::decodes(trip.gzip, &mut headers, has_body) {
        coding::gunzipped(body)
    } else {
        body
    };
    let parts = Parts {
        status,
        headers,
        url: trip.url.into_string_without_fragment(),
    };
    Response::from_parts(parts, body)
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
    let has_body = matches!(answer.body, http1::Body::More(_));
    let gunzip = coding::decodes(gzip, &mut answer.headers, has_body);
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

enum Next {
    Done(Trip),
    Follow(Trip),
}

enum Exchange {
    H1(Exchanged),
    H2(Response),
}

enum Way {
    H1(Box<Conn>),
    H2(Drive),
}

async fn exchange(mut trip: Trip, route: &Route, context: &Context) -> Result<Exchange, Error> {
    // Bound: each turn follows one redirect or resends once; `follow` ends the trip past
    // REDIRECTS_MAX hops, `resent` past RESENDS_MAX resends, and `released` past one release.
    loop {
        let started_ms = context.net.now_ms();
        let found = match warm(context, &trip) {
            Some(found) => found,
            None if trip.released => {
                let origin = Origin::of(&trip.url, trip.key.as_deref());
                Way::H1(Box::pin(connect(context, route, origin, &trip.url)).await?)
            }
            None => Box::pin(cold(context, route, &trip.url, trip.key.as_deref())).await?,
        };
        let mut used = match found {
            Way::H1(conn) => conn,
            Way::H2(drive) => match drive.send(trip).await {
                Reply::Answer {
                    trip: back,
                    status,
                    headers,
                    body,
                } => {
                    context.span(Phase::Head, started_ms);
                    match follow(back, status, &headers)? {
                        Next::Done(back) => {
                            return Ok(Exchange::H2(answered(back, status, headers, body)));
                        }
                        Next::Follow(next) => {
                            trip = next;
                            continue;
                        }
                    }
                }
                Reply::Unsent(back, error) => {
                    trip = resent(back, error)?;
                    continue;
                }
                Reply::Failed(error) => return Err(error),
            },
        };
        let answer = match hop(context, &mut used, &mut trip, started_ms).await {
            Ok(answer) => answer,
            Err(error) => {
                trip = released(trip, error)?;
                continue;
            }
        };
        match after(trip, answer, used)? {
            Hop::Done(exchanged) => return Ok(Exchange::H1(exchanged)),
            Hop::Next(next) => trip = next,
        }
    }
}

fn warm(context: &Context, trip: &Trip) -> Option<Way> {
    if trip.released && !sim_canary!("resent-call-takes-a-kept-connection") {
        return None;
    }
    let (url, key) = (&trip.url, trip.key.as_deref());
    if url.is_https()
        && let Some(mux) = context.shelf.mux(url, key)
    {
        return Some(Way::H2(mux));
    }
    context
        .checkout(url, key, context.net.now_ms())
        .map(Way::H1)
}

async fn cold(
    context: &Context,
    route: &Route,
    url: &Url,
    key: Option<&str>,
) -> Result<Way, Error> {
    let origin = Origin::of(url, key);
    let offers = route.network.name().offers_http2() || sim_canary!("nox-offers-http2");
    if !origin.https || !offers {
        return first_free(context, route, origin, url).await.map(Way::H1);
    }
    // Bound: at most JOINS_MAX turns, each joining one handshake or leading one.
    for turn in 1..=JOINS_MAX {
        match context.shelf.link(&origin) {
            Some(Link::Lead(leading)) => {
                return lead(context, route, origin, url, leading).await;
            }
            Some(Link::Join(joined)) => match joined.await {
                Ok(Joined::Http2(mux)) => {
                    let drive = context.shelf.mux(url, key).unwrap_or(Drive::Shared(mux));
                    return Ok(Way::H2(drive));
                }
                Ok(Joined::Failed(error))
                    if turn == JOINS_MAX || sim_canary!("mux-waiters-share-a-failure") =>
                {
                    return Err(error);
                }
                Ok(Joined::Http1) => break,
                Ok(Joined::Failed(_)) | Err(_) => {}
            },
            Some(Link::Http1) | None => break,
        }
        if let Some(mux) = context.shelf.mux(url, key) {
            return Ok(Way::H2(mux));
        }
    }
    first_free(context, route, origin, url).await.map(Way::H1)
}

async fn lead(
    context: &Context,
    route: &Route,
    origin: Origin,
    url: &Url,
    leading: Leading,
) -> Result<Way, Error> {
    let opened = match open_stream(context, route, &origin, url).await {
        Ok(opened) => opened,
        Err(error) => {
            context
                .shelf
                .settle(&origin, &Joined::Failed(error.clone()));
            leading.answer(&Joined::Failed(error.clone()));
            return Err(error);
        }
    };
    let leading = match leading.offer(&context.shelf, &origin) {
        Offer::Both(leading) => leading,
        Offer::Alone(lone) => {
            let mut conn = secure(context, route, origin, url, opened).await?;
            conn.lone = Some(lone);
            return Ok(Way::H1(conn));
        }
    };
    let (joined, way) = match negotiate(context, route, origin.clone(), url, opened).await {
        Ok(Chosen::Http2(tls)) => {
            let (mux, task) = start_mux(context, route.network.name(), &origin, tls);
            (Joined::Http2(mux), Ok(Way::H2(Drive::Own(task))))
        }
        Ok(Chosen::Http1(conn)) => (Joined::Http1, Ok(Way::H1(conn))),
        Err(error) => (Joined::Failed(error.clone()), Err(error)),
    };
    context.shelf.settle(&origin, &joined);
    leading.answer(&joined);
    way
}

fn start_mux(
    context: &Context,
    network: Name,
    origin: &Origin,
    tls: Box<Tls>,
) -> (Mux, Box<multiplex::Task>) {
    let started = Started {
        network,
        origin: origin.clone(),
        tls,
        terms: context.terms.clone(),
        shelf: Arc::clone(&context.shelf),
        keyed_epoch: context.shelf.epoch_of(origin),
    };
    multiplex::start(&context.net, started)
}

fn after(trip: Trip, answer: Answer, conn: Box<Conn>) -> Result<Hop, Error> {
    if !is_redirect(answer.status) || trip.redirect == Redirect::Manual {
        return Ok(Hop::Done(finished(answer, conn, trip.url, trip.gzip)));
    }
    match follow(trip, answer.status, &answer.headers)? {
        Next::Done(trip) => Ok(Hop::Done(finished(answer, conn, trip.url, trip.gzip))),
        Next::Follow(next) => Ok(Hop::Next(next)),
    }
}

fn follow(mut trip: Trip, status: u16, headers: &Headers) -> Result<Next, Error> {
    if !is_redirect(status) || trip.redirect == Redirect::Manual {
        return Ok(Next::Done(trip));
    }
    if trip.redirect == Redirect::Error {
        return Err(network_error(
            "redirect refused: the request's redirect mode is error",
        ));
    }
    let Some(location) = headers.get("location") else {
        return Ok(Next::Done(trip));
    };
    let next = std::str::from_utf8(location)
        .ok()
        .and_then(|location| trip.url.join(location).ok())
        .ok_or_else(|| network_error("redirect to an invalid or non-HTTP URL"))?;
    if trip.hops == REDIRECTS_MAX {
        return Err(network_error("too many redirects"));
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
    trip.released = false;
    Ok(Next::Follow(trip))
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

pub(crate) struct Opened {
    network: Name,
    stream: Box<dyn poll_loop::ByteStream>,
    host: String,
    started_ms: u64,
}

pub(crate) async fn open_stream(
    context: &Context,
    route: &Route,
    origin: &Origin,
    url: &Url,
) -> Result<Opened, Error> {
    let started_ms = context.net.now_ms();
    let host = origin.connect_host(url);
    let opened = route.network.connect(host.clone(), origin.port).await;
    let stream = match opened {
        Ok(stream) => stream,
        Err(error) => return Err(route.client.error(error).await),
    };
    let started_ms = context.span(Phase::Stream, started_ms);
    Ok(Opened {
        network: route.network.name(),
        stream,
        host,
        started_ms,
    })
}

pub(crate) async fn connect(
    context: &Context,
    route: &Route,
    origin: Origin,
    url: &Url,
) -> Result<Box<Conn>, Error> {
    let opened = open_stream(context, route, &origin, url).await?;
    if !origin.https {
        return Ok(Conn::new(
            Transport::Plain(opened.stream),
            opened.started_ms,
            origin,
            context.shelf.live(),
        ));
    }
    secure(context, route, origin, url, opened).await
}

pub(crate) async fn secure(
    context: &Context,
    route: &Route,
    origin: Origin,
    url: &Url,
    opened: Opened,
) -> Result<Box<Conn>, Error> {
    let (negotiated, started_ms) =
        handshake(context, route, &origin, url, opened, Hello::Http1).await?;
    let (Negotiated::Http1(tls) | Negotiated::Http2(tls)) = negotiated;
    let live = context.shelf.live();
    Ok(Conn::new(
        Transport::Tls(Box::new(tls)),
        started_ms,
        origin,
        live,
    ))
}

type Tls = tls_stream::TlsStream<Box<dyn poll_loop::ByteStream>>;

enum Chosen {
    Http2(Box<Tls>),
    Http1(Box<Conn>),
}

async fn negotiate(
    context: &Context,
    route: &Route,
    origin: Origin,
    url: &Url,
    opened: Opened,
) -> Result<Chosen, Error> {
    let (negotiated, started_ms) =
        handshake(context, route, &origin, url, opened, Hello::Http1AndH2).await?;
    Ok(match negotiated {
        Negotiated::Http2(tls) => Chosen::Http2(Box::new(tls)),
        Negotiated::Http1(tls) => {
            let live = context.shelf.live();
            Chosen::Http1(Conn::new(
                Transport::Tls(Box::new(tls)),
                started_ms,
                origin,
                live,
            ))
        }
    })
}

#[derive(Clone, Copy)]
enum Hello {
    Http1,
    Http1AndH2,
}

async fn handshake(
    context: &Context,
    route: &Route,
    origin: &Origin,
    url: &Url,
    mut opened: Opened,
    hello: Hello,
) -> Result<(Negotiated<Box<dyn poll_loop::ByteStream>>, u64), Error> {
    let mut handshakes = 1;
    // Bound: each turn makes one handshake, and at most HANDSHAKES_MAX run.
    loop {
        let (network, started_ms) = (opened.network, opened.started_ms);
        let error = match shake(context, origin, opened, hello).await? {
            Ok(negotiated) => {
                context.span(Phase::Tls, started_ms);
                return Ok((negotiated, started_ms));
            }
            Err(error) => error,
        };
        let redial = matches!(&error, TlsError::Net(lost) if network.redials(lost))
            && !sim_canary!("nym-handshake-lost-once-fails-the-call");
        if !redial || handshakes == HANDSHAKES_MAX {
            return Err(tls_error(network, &error));
        }
        handshakes += 1;
        opened = open_stream(context, route, origin, url).await?;
    }
}

async fn shake(
    context: &Context,
    origin: &Origin,
    opened: Opened,
    hello: Hello,
) -> Result<Result<Negotiated<Box<dyn poll_loop::ByteStream>>, TlsError>, Error> {
    let (tls, net, host) = (&context.tls, &context.net, &opened.host);
    let memo = Box::new(context.shelf.memo(origin.clone()));
    let (stream, answered) = stall::watched(opened.stream);
    let handshake = async {
        match hello {
            Hello::Http1 => tls_stream::connect_known(tls, host, stream, net, memo)
                .await
                .map(Negotiated::Http1),
            Hello::Http1AndH2 => tls_stream::connect_negotiated(tls, host, stream, net, memo).await,
        }
    };
    stall::unless_stalled(stall::heavy(handshake, net), answered, net)
        .await
        .ok_or_else(|| stall::stalled(opened.network))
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

fn network_error(message: &str) -> Error {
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

fn tls_error(network: Name, error: &TlsError) -> Error {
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
        TlsError::Net(error) => stall::lost(network, failure, error),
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
