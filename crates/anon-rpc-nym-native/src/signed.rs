use std::future::poll_fn;
use std::path::PathBuf;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};

use anon_rpc_nym::dir::cache;
use anon_rpc_nym::dir::config::{MAINNET, Network};
use anon_rpc_nym::dir::directory::Directory as Nodes;
use anon_rpc_nym::dir::error::{DirError, DirKind};
use anon_rpc_nym::dir::records::PAGE_BODY_BYTES_MAX;
use anon_rpc_nym::dir::refresh::{Fetch, Next, Quorum, Request, Response};
use anon_rpc_nym::kind::Kind;
use http_url::Url;
use poll_loop::{BoxFuture, ByteStream, Net, NetError};
use tls_stream::TlsConfig;

use crate::bounds::{
    AGED_S_MAX, DIRECTORY_AGAIN_MAX, DIRECTORY_AGAIN_MS, DIRECTORY_CONNECTIONS_KEPT_MAX,
    DIRECTORY_FETCH_MS_MAX, DIRECTORY_REQUEST_MS_MAX, DIRECTORY_REQUESTS_MAX,
    GATEWAY_ADDRESSES_MAX, REFRESH_MS,
};
use crate::failure::Failure;
use crate::handle::{Directory, Fetched};
use crate::http::{self, Answered};
use crate::nodes;

const CACHE_KEY: &str = "nym-directory";

pub(crate) struct Connection {
    pub(crate) host: String,
    pub(crate) stream: Box<dyn ByteStream>,
}

pub(crate) struct Answer {
    pub(crate) id: u32,
    pub(crate) status: u16,
    pub(crate) body: Vec<u8>,
    kept: Option<Connection>,
}

pub(crate) struct Signed {
    network: &'static Network,
    net: Arc<dyn Net>,
    tls: Arc<TlsConfig>,
    cache_dir: PathBuf,
    held: Option<Nodes>,
    loaded: bool,
}

type Ask = Box<dyn FnMut(String, Option<Connection>) -> BoxFuture<Option<Got>> + Send>;

struct Running {
    request: Request,
    since_ms: u64,
    answer: BoxFuture<Answer>,
}

pub(crate) struct Requests {
    net: Arc<dyn Net>,
    ask: Ask,
    queued: Vec<Request>,
    running: Vec<Running>,
    kept: Vec<Connection>,
    again: u32,
    timer: Option<(u64, BoxFuture<Result<(), NetError>>)>,
}

impl From<DirError> for Failure {
    fn from(error: DirError) -> Failure {
        let kind = match error.kind() {
            DirKind::DirectoryUnavailable => Kind::DirectoryUnavailable,
            DirKind::DirectoryUntrusted => Kind::DirectoryUntrusted,
            DirKind::DirectoryStale => Kind::DirectoryStale,
            DirKind::ClockSkew => Kind::ClockSkew,
        };
        Failure::nym(kind, error.to_string())
    }
}

impl Signed {
    pub(crate) fn new(net: Arc<dyn Net>, tls: Arc<TlsConfig>, cache_dir: PathBuf) -> Signed {
        Signed {
            network: &MAINNET,
            net,
            tls,
            cache_dir,
            held: None,
            loaded: false,
        }
    }

    async fn load(&mut self) -> bool {
        self.loaded = true;
        let Ok(Some(bytes)) = self.net.load(&self.cache_dir, CACHE_KEY).await else {
            return false;
        };
        let Ok(held) = cache::decode(&bytes) else {
            return false;
        };
        let valid = held.clock.check_clock(self.net.unix_time_s()).is_ok();
        self.held = Some(held);
        valid
    }

    fn serve(&self, again_ms: u64) -> Result<Fetched, Failure> {
        let held = self.held.as_ref().ok_or(DirError::Expired)?;
        let now_s = self.net.unix_time_s();
        held.clock.check_clock(now_s)?;
        let topology = nodes::topology(held, now_s);
        topology.check().map_err(|_| {
            let detail = "the signed directory leaves a layer without a usable node";
            Failure::nym(Kind::DirectoryUnavailable, detail)
        })?;
        Ok(Fetched {
            topology: Arc::new(topology),
            again_ms,
            aged: false,
        })
    }

    fn aged(&self) -> Option<Fetched> {
        let clock = &self.held.as_ref()?.clock;
        let expired = clock.check_clock(self.net.unix_time_s()) == Err(DirError::Expired);
        let age_s = self.net.unix_time_s().saturating_sub(clock.epoch_end_s());
        let topology = nodes::topology(self.held.as_ref()?, clock.epoch_start_s);
        (expired && age_s <= AGED_S_MAX).then(|| Fetched {
            topology: Arc::new(topology),
            again_ms: 0,
            aged: true,
        })
    }

    async fn next(&mut self) -> Result<Fetched, Failure> {
        let loads = !self.loaded;
        let valid = loads && self.load().await;
        if loads
            && !valid
            && let Some(aged) = self.aged()
        {
            return Ok(aged);
        }
        if valid {
            let held = self.held.as_ref();
            let now_s = self.net.unix_time_s();
            let due = held.is_none_or(|held| held.clock.refresh_due_s() <= now_s);
            return self.serve(if due { 0 } else { self.until_check() });
        }
        let due = self.held.as_ref().is_none_or(|held| {
            let now_s = self.net.unix_time_s();
            held.clock.refresh_due_s() <= now_s
        });
        if !due {
            return self.serve(self.until_check());
        }
        match self.refresh_in_time().await {
            Ok(()) => self.serve(self.until_check()),
            Err(failure) => self.serve(REFRESH_MS).map_err(|_| failure),
        }
    }

    fn until_check(&self) -> u64 {
        let now_s = self.net.unix_time_s();
        let next = self.held.as_ref().map(|held| {
            let clock = &held.clock;
            let turn = clock.epoch_end_s();
            let next = clock.next_check_s(now_s);
            if turn > now_s { next.min(turn) } else { next }
        });
        let wait_s = next.map_or(0, |at| at.saturating_sub(now_s));
        wait_s.saturating_mul(1_000).clamp(1_000, 12 * REFRESH_MS)
    }

    async fn refresh_in_time(&mut self) -> Result<(), Failure> {
        let net = Arc::clone(&self.net);
        let until = net.now_ms().saturating_add(DIRECTORY_FETCH_MS_MAX);
        let mut deadline = net.sleep_until_ms(until);
        let mut refresh = Box::pin(self.refresh());
        poll_fn(|cx| {
            if let Poll::Ready(done) = refresh.as_mut().poll(cx) {
                return Poll::Ready(done);
            }
            deadline.as_mut().poll(cx).map(|_| {
                let detail = "the signed directory did not arrive in time";
                Err(Failure::nym(Kind::DirectoryUnavailable, detail))
            })
        })
        .await
    }

    async fn refresh(&mut self) -> Result<(), Failure> {
        let held_height = self.held.as_ref().map(|held| held.height);
        let (mut quorum, first) = Quorum::start(self.network, held_height);
        let mut requests = Requests::new(&self.net, asks_over(&self.net, &self.tls));
        requests.ask(first);
        // Bound: the core asks for at most two rounds of six snapshots.
        while !quorum.is_settled() {
            let answer = requests.next().await?;
            requests.ask(quorum.feed(answer.response())?);
        }
        let (next, more) = quorum.finish()?;
        let Next::Fetch(mut fetch) = next else {
            return Ok(());
        };
        requests.ask(more);
        // Bound: the core caps its pages, and tries each proof three times.
        while !fetch.is_complete() {
            let answer = requests.next().await?;
            requests.ask(fetch.feed(answer.response())?);
        }
        self.keep(*fetch).await
    }

    async fn keep(&mut self, fetch: Fetch) -> Result<(), Failure> {
        let nodes = fetch.finish(self.net.unix_time_s())?;
        let _ = self
            .net
            .store(&self.cache_dir, CACHE_KEY, cache::encode(&nodes))
            .await;
        self.held = Some(nodes);
        Ok(())
    }
}

impl Directory for Signed {
    fn fetch(mut self: Box<Self>) -> BoxFuture<(Box<dyn Directory>, Result<Fetched, Failure>)> {
        Box::pin(async move {
            let fetched = self.next().await;
            (self as Box<dyn Directory>, fetched)
        })
    }
}

impl Answer {
    fn response(&self) -> Response<'_> {
        Response {
            id: self.id,
            status: self.status,
            body: &self.body,
        }
    }
}

impl Requests {
    pub(crate) fn new(net: &Arc<dyn Net>, ask: Ask) -> Requests {
        Requests {
            net: Arc::clone(net),
            ask,
            queued: Vec::new(),
            running: Vec::new(),
            kept: Vec::new(),
            again: 0,
            timer: None,
        }
    }

    pub(crate) fn ask(&mut self, requests: Vec<Request>) {
        self.queued.extend(requests);
        while self.running.len() < DIRECTORY_REQUESTS_MAX && !self.queued.is_empty() {
            let request = self.queued.remove(0);
            let kept = Url::parse(&request.url).ok().and_then(|url| {
                let host = url.host_str();
                let at = self.kept.iter().position(|held| held.host == host)?;
                Some(self.kept.swap_remove(at))
            });
            self.run(request, kept);
        }
    }

    fn run(&mut self, request: Request, kept: Option<Connection>) {
        let asking = (self.ask)(request.url.clone(), kept);
        self.running.push(Running {
            since_ms: self.net.now_ms(),
            answer: Box::pin(answer(Arc::clone(&self.net), request.id, asking)),
            request,
        });
    }

    pub(crate) async fn next(&mut self) -> Result<Answer, Failure> {
        let mut answer = poll_fn(|cx| self.poll_next(cx)).await?;
        if let Some(kept) = answer.kept.take()
            && self.kept.len() < DIRECTORY_CONNECTIONS_KEPT_MAX
        {
            self.kept.push(kept);
        }
        self.ask(Vec::new());
        Ok(answer)
    }

    fn poll_next(&mut self, cx: &mut Context<'_>) -> Poll<Result<Answer, Failure>> {
        // Bound: each pass ends a running request or asks one again, at most DIRECTORY_AGAIN_MAX times.
        loop {
            if self.running.is_empty() {
                return Poll::Ready(Err(DirError::UnknownResponse.into()));
            }
            if let Some(answer) = self.poll_running(cx) {
                let other = self.running.iter().any(|held| held.request.id == answer.id);
                if answer.status == 0 && other {
                    continue;
                }
                self.running.retain(|held| held.request.id != answer.id);
                return Poll::Ready(Ok(answer));
            }
            if !self.poll_again(cx) {
                return Poll::Pending;
            }
        }
    }

    fn poll_running(&mut self, cx: &mut Context<'_>) -> Option<Answer> {
        for index in 0..self.running.len() {
            let running = self.running.get_mut(index)?;
            if let Poll::Ready(answer) = Pin::new(&mut running.answer).poll(cx) {
                drop(self.running.swap_remove(index));
                return Some(answer);
            }
        }
        None
    }

    fn poll_again(&mut self, cx: &mut Context<'_>) -> bool {
        if self.again >= DIRECTORY_AGAIN_MAX || sim_canary!("slow-page-asked-once") {
            return false;
        }
        let single = self.running.iter().filter(|held| {
            let same = self
                .running
                .iter()
                .filter(|other| other.request.id == held.request.id);
            same.count() == 1
        });
        let Some(oldest) = single.min_by_key(|held| held.since_ms) else {
            return false;
        };
        let due = oldest.since_ms.saturating_add(DIRECTORY_AGAIN_MS);
        let timer = match &mut self.timer {
            Some((at, timer)) if *at == due => timer,
            slot => &mut slot.insert((due, self.net.sleep_until_ms(due))).1,
        };
        if timer.as_mut().poll(cx).is_pending() {
            return false;
        }
        let request = oldest.request.clone();
        self.timer = None;
        self.again += 1;
        self.run(request, None);
        true
    }
}

fn asks_over(net: &Arc<dyn Net>, tls: &Arc<TlsConfig>) -> Ask {
    let (net, tls) = (Arc::clone(net), Arc::clone(tls));
    Box::new(move |url, kept| {
        let (net, tls) = (Arc::clone(&net), Arc::clone(&tls));
        Box::pin(async move { ask(&net, &tls, &url, kept).await })
    })
}

async fn answer(net: Arc<dyn Net>, id: u32, mut asking: BoxFuture<Option<Got>>) -> Answer {
    let until = net.now_ms().saturating_add(DIRECTORY_REQUEST_MS_MAX);
    let mut deadline = net.sleep_until_ms(until);
    let answered = poll_fn(|cx| {
        if let Poll::Ready(answered) = asking.as_mut().poll(cx) {
            return Poll::Ready(answered);
        }
        deadline.as_mut().poll(cx).map(|_| None)
    });
    let (status, body, kept) = answered.await.unwrap_or((0, Vec::new(), None));
    Answer {
        id,
        status,
        body,
        kept,
    }
}

pub(crate) type Got = (u16, Vec<u8>, Option<Connection>);

async fn ask(
    net: &Arc<dyn Net>,
    tls: &Arc<TlsConfig>,
    url: &str,
    kept: Option<Connection>,
) -> Option<Got> {
    let url = Url::parse(url).ok()?;
    if let Some(connection) = kept
        && let Some(got) = exchange(connection, &url).await
    {
        return Some(got);
    }
    exchange(open(net, tls, &url).await?, &url).await
}

pub(crate) async fn exchange(mut connection: Connection, url: &Url) -> Option<Got> {
    let request = http::Request {
        method: "GET",
        path: url.path_and_query(),
        headers: &[
            ("host", url.authority().as_bytes()),
            ("accept", b"application/json"),
            ("accept-encoding", http1::GZIP),
        ],
        body: &[],
    };
    let answered = http::exchange(&mut *connection.stream, &request, PAGE_BODY_BYTES_MAX).await;
    let Answered {
        status,
        body,
        keep_alive,
    } = answered.ok()?;
    Some((status, body, keep_alive.then_some(connection)))
}

async fn open(net: &Arc<dyn Net>, tls: &Arc<TlsConfig>, url: &Url) -> Option<Connection> {
    let host = url.host_str().to_owned();
    let addresses = net.resolve(&host, url.port_or_default()).await.ok()?;
    for address in addresses.into_iter().take(GATEWAY_ADDRESSES_MAX) {
        let Ok(stream) = net.connect(address).await else {
            continue;
        };
        if let Ok(stream) = tls_stream::connect(tls, &host, stream, net).await {
            let stream = Box::new(stream);
            return Some(Connection { host, stream });
        }
    }
    None
}
