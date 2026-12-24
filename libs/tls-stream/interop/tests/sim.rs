mod support;

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::future::poll_fn;
use std::io::{ErrorKind, Read, Write};
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::sync::Arc;
use std::task::{Context, Poll, Waker};

use channel::mpsc;
use poll_loop::sim::{Faults, Injected, SimListener, World};
use poll_loop::{ByteStream, Net, NetError};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use rustls::sign::{CertifiedKey, SingleCertAndKey};
use rustls::{ServerConfig, ServerConnection};
use support::{Chain, ed25519_chain, exchange_for, server_config, write_all};
use tls_stream::sim::{CANARIES, arm};
use tls_stream::{
    ChainDigest, ChainMemo, KnownChain, Negotiated, Protocol, TlsConfig, TlsError, TlsStream,
    connect, connect_known, connect_negotiated,
};

const SEEDS: &[u64] = &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
const ECHO_CLIENTS: u32 = 3;
const CUT_CLIENTS: u32 = 2;
const NAME_CLIENTS: u32 = 1;
const ATTEMPTS: u32 = 3;
const PAYLOAD_BYTES_MAX: u64 = 120_000;
const CHUNK_BYTES_MAX: u64 = 70_000;
const HELD_BYTES_MAX: u64 = 64;
const ABANDONED: usize = usize::MAX;
const LENT_IDLE_BYTES: usize = 32 * 1024;
const HELD_MARK: u8 = 0xa5;
const HEADER_BYTES: usize = 5;
const CUTS_PER_FLUSH_MAX: u64 = 1;
const COALESCED_READS_MAX: u64 = 4;
const SETTLE_MS: u64 = 1_000;
const HOST: &str = "rpc.sim";
const WRONG_HOST: &str = "other.sim";
const UNIX_S_YEAR_5000: u64 = 95_617_584_000;
const PARTITIONS: [&[u8]; 2] = [b"", b"isolation key"];
const MEMO_CHAINS_MAX: usize = 8;
const ED25519_PKCS8_PREFIX: [u8; 16] = [
    0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20,
];
const IMPOSTOR_SEED: [u8; 32] = [7; 32];
const SERVER_ALPN: [&[&[u8]]; 3] = [&[b"h2", b"http/1.1"], &[b"http/1.1"], &[]];

#[derive(Clone, Debug, PartialEq, Eq)]
enum Report {
    Echoed {
        equal: bool,
        partition: usize,
        chose: Chose,
        kept: bool,
    },
    Cut {
        equal: bool,
        eof: Result<usize, NetError>,
        partition: usize,
        chose: Chose,
    },
    Refused(TlsError),
    Failed(TlsError),
    Served {
        mode: u8,
        complete: bool,
        close_notify: bool,
    },
    ServerFailed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Chose {
    offered_h2: bool,
    protocol: Protocol,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Verdict {
    Pass,
    Fail(String),
    Inconclusive(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Outcome {
    verdict: Verdict,
    digest: u64,
    injected: Injected,
    reports: Vec<Report>,
    checks: [u32; 2],
}

struct Kept {
    chains: Vec<KnownChain>,
    checks: [u32; 2],
}

thread_local! {
    static KEPT: RefCell<Kept> = const {
        RefCell::new(Kept {
            chains: Vec::new(),
            checks: [0; 2],
        })
    };
}

#[expect(
    clippy::disallowed_methods,
    reason = "a simulated world runs on one thread, so each test thread keeps its own memo store"
)]
fn with_kept<R>(body: impl FnOnce(&mut Kept) -> R) -> R {
    KEPT.with_borrow_mut(body)
}

fn fresh_store() {
    with_kept(|kept| {
        kept.chains.clear();
        kept.checks = [0; 2];
    });
}

fn checks() -> [u32; 2] {
    with_kept(|kept| kept.checks)
}

fn memo(partition: usize) -> Box<dyn ChainMemo + Send> {
    assert!(partition < PARTITIONS.len(), "a partition the seeds name");
    Box::new(Memo { partition })
}

struct Memo {
    partition: usize,
}

impl ChainMemo for Memo {
    fn partition(&self) -> &[u8] {
        PARTITIONS[self.partition]
    }

    fn recall(&self, digest: &ChainDigest) -> Option<KnownChain> {
        with_kept(|kept| {
            kept.chains
                .iter()
                .find(|known| known.digest() == digest)
                .cloned()
        })
    }

    fn record(&self, chain: KnownChain) {
        with_kept(|kept| {
            if kept.chains.len() == MEMO_CHAINS_MAX {
                kept.chains.remove(0);
            }
            kept.chains.push(chain);
            kept.checks[self.partition] += 1;
        });
    }
}

fn faults(seed: u64) -> Faults {
    match seed % 3 {
        0 => Faults::default(),
        1 => Faults {
            connect_refused_per_mille: 250,
            reset_per_mille: 30,
            delay_ms_max: 0,
        },
        _ => Faults {
            delay_ms_max: 40,
            ..Faults::default()
        },
    }
}

fn draw(net: &dyn Net, bound: u64) -> u64 {
    let mut bytes = [0_u8; 8];
    net.fill_entropy(&mut bytes).expect("the world's entropy");
    u64::from_le_bytes(bytes) % bound
}

async fn read_some(stream: &mut dyn ByteStream, buffer: &mut [u8]) -> Result<usize, NetError> {
    poll_fn(|context| stream.poll_read(context, buffer)).await
}

fn read_one(
    tls: &mut TlsStream<Box<dyn ByteStream>>,
    net: &dyn Net,
    context: &mut Context<'_>,
    lending: &mut Option<(Vec<u8>, usize)>,
    wanted: usize,
) -> Poll<Result<Vec<u8>, NetError>> {
    let lent_at_offset = lending
        .as_ref()
        .is_some_and(|(chunk, at)| chunk.is_empty() && *at > 0 && *at != ABANDONED);
    if lent_at_offset && draw(net, 2) == 0 {
        *lending = Some((Vec::new(), ABANDONED));
    }
    if lending.as_ref().is_some_and(|(_, at)| *at == ABANDONED) {
        let mut buffer = vec![0_u8; wanted.min(4096)];
        return tls
            .poll_read(context, &mut buffer)
            .map_ok(|count| buffer[..count].to_vec());
    }
    if lending.is_none() && draw(net, 2) == 0 {
        let mut buffer = vec![0_u8; wanted.min(4096)];
        return tls
            .poll_read(context, &mut buffer)
            .map_ok(|count| buffer[..count].to_vec());
    }
    let (chunk, at) = lending.get_or_insert_with(|| {
        let room = usize::try_from(1 + draw(net, CHUNK_BYTES_MAX)).expect("small");
        let at = usize::try_from(draw(net, HELD_BYTES_MAX)).expect("small");
        let mut chunk = vec![HELD_MARK; at];
        chunk.resize(at + room.min(wanted), 0);
        (chunk, at)
    });
    let read = std::task::ready!(tls.poll_read_into_at(context, chunk, *at));
    let (chunk, at) = lending.take().unwrap_or_default();
    Poll::Ready(read.and_then(|count| {
        if chunk
            .get(..at)
            .is_none_or(|held| held.iter().any(|byte| *byte != HELD_MARK))
        {
            return Err(NetError::Reset);
        }
        Ok(chunk.get(at..at + count).unwrap_or_default().to_vec())
    }))
}

async fn exchange_mixed(
    tls: &mut TlsStream<Box<dyn ByteStream>>,
    net: &dyn Net,
    sent: &[u8],
    expected: usize,
) -> Result<Vec<u8>, NetError> {
    let mut received = Vec::new();
    let mut written = 0;
    let mut lending = None;
    poll_fn(|context| {
        while written < sent.len() {
            match tls.poll_write(context, &sent[written..]) {
                Poll::Ready(Ok(count)) => written += count,
                Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                Poll::Pending => break,
            }
        }
        while received.len() < expected {
            let wanted = expected - received.len();
            match read_one(tls, net, context, &mut lending, wanted) {
                Poll::Ready(Ok(bytes)) if bytes.is_empty() => {
                    return Poll::Ready(Err(NetError::Reset));
                }
                Poll::Ready(Ok(bytes)) => received.extend_from_slice(&bytes),
                Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                Poll::Pending => break,
            }
        }
        if written == sent.len() && received.len() == expected {
            Poll::Ready(Ok(()))
        } else {
            Poll::Pending
        }
    })
    .await?;
    Ok(received)
}

async fn write_pieces(net: &dyn Net, stream: &mut dyn ByteStream, out: &[u8]) -> bool {
    let mut rest = out;
    let cuts = draw(net, CUTS_PER_FLUSH_MAX + 1);
    for _ in 0..cuts {
        let length = u64::try_from(rest.len()).expect("small");
        if length < 2 {
            break;
        }
        let at = usize::try_from(1 + draw(net, length - 1)).expect("small");
        let (now, later) = rest.split_at(at);
        if write_all(stream, now).await.is_err() {
            return false;
        }
        rest = later;
    }
    rest.is_empty() || write_all(stream, rest).await.is_ok()
}

async fn flush(
    net: &dyn Net,
    connection: &mut ServerConnection,
    stream: &mut dyn ByteStream,
) -> bool {
    let mut out = Vec::new();
    while connection.wants_write() {
        out.clear();
        if connection.write_tls(&mut out).is_err() || !write_pieces(net, stream, &out).await {
            return false;
        }
    }
    true
}

struct Echo {
    header: Vec<u8>,
    expected: Option<usize>,
    echoed: usize,
}

impl Echo {
    fn take(&mut self, connection: &mut ServerConnection, plain: &[u8]) -> bool {
        let mut rest = plain;
        if self.header.len() < HEADER_BYTES {
            let wanted = (HEADER_BYTES - self.header.len()).min(rest.len());
            self.header.extend_from_slice(&rest[..wanted]);
            rest = &rest[wanted..];
            if self.header.len() == HEADER_BYTES {
                let length = u32::from_le_bytes(self.header[1..].try_into().expect("four"));
                self.expected = Some(length as usize);
            }
        }
        self.echoed += rest.len();
        connection.writer().write_all(rest).is_ok()
    }

    fn complete(&self) -> bool {
        self.expected == Some(self.echoed)
    }

    fn mode(&self) -> u8 {
        self.header.first().copied().unwrap_or(0)
    }
}

fn feed(connection: &mut ServerConnection, mut fed: &[u8]) -> bool {
    if fed.is_empty() {
        return connection.read_tls(&mut fed).is_ok() && connection.process_new_packets().is_ok();
    }
    while !fed.is_empty() {
        if connection.read_tls(&mut fed).is_err() || connection.process_new_packets().is_err() {
            return false;
        }
    }
    true
}

async fn serve_one(
    net: Arc<dyn Net>,
    config: Arc<ServerConfig>,
    mut stream: Box<dyn ByteStream>,
) -> Report {
    let mut connection = ServerConnection::new(config).expect("a server connection");
    let mut echo = Echo {
        header: Vec::new(),
        expected: None,
        echoed: 0,
    };
    let mut incoming = vec![0_u8; 32 * 1024];
    let mut plain = vec![0_u8; 32 * 1024];
    loop {
        if !flush(&*net, &mut connection, &mut *stream).await {
            return Report::ServerFailed;
        }
        if echo.complete() && echo.mode() == b'T' {
            poll_fn(|context| stream.poll_close(context)).await.ok();
            return Report::Served {
                mode: b'T',
                complete: true,
                close_notify: false,
            };
        }
        let Ok(read) = read_some(&mut *stream, &mut incoming).await else {
            return Report::ServerFailed;
        };
        if !feed(&mut connection, &incoming[..read]) {
            flush(&*net, &mut connection, &mut *stream).await;
            return Report::ServerFailed;
        }
        loop {
            match connection.reader().read(&mut plain) {
                Ok(0) => {
                    connection.send_close_notify();
                    flush(&*net, &mut connection, &mut *stream).await;
                    poll_fn(|context| stream.poll_close(context)).await.ok();
                    return Report::Served {
                        mode: echo.mode(),
                        complete: echo.complete(),
                        close_notify: true,
                    };
                }
                Ok(count) => {
                    if !echo.take(&mut connection, &plain[..count]) {
                        return Report::ServerFailed;
                    }
                }
                Err(error) if error.kind() == ErrorKind::WouldBlock => break,
                Err(_) => {
                    return Report::Served {
                        mode: echo.mode(),
                        complete: echo.complete(),
                        close_notify: false,
                    };
                }
            }
        }
    }
}

async fn serve(
    net: Arc<dyn Net>,
    listener: SimListener,
    configs: Vec<Arc<ServerConfig>>,
    reports: mpsc::Sender<Report>,
) {
    let last = configs.len().checked_sub(1).expect("a server config");
    for accepted in 0..(ECHO_CLIENTS + CUT_CLIENTS + NAME_CLIENTS) * ATTEMPTS {
        let Ok(stream) = listener.accept().await else {
            return;
        };
        let turn = usize::try_from(accepted).expect("small").min(last);
        let (config, task_net) = (Arc::clone(&configs[turn]), Arc::clone(&net));
        let mut reports = reports.clone();
        net.spawn(Box::pin(async move {
            let report = serve_one(task_net, config, stream).await;
            reports.send(report).await.ok();
        }))
        .expect("a server task");
    }
}

struct Coalescing {
    inner: Box<dyn ByteStream>,
    net: Arc<dyn Net>,
}

impl ByteStream for Coalescing {
    fn poll_read(
        &mut self,
        context: &mut Context<'_>,
        buf: &mut [u8],
    ) -> Poll<Result<usize, NetError>> {
        let mut filled = match self.inner.poll_read(context, buf) {
            Poll::Ready(Ok(read @ 1..)) => read,
            other => return other,
        };
        for _ in 0..draw(&*self.net, COALESCED_READS_MAX) {
            match self.inner.poll_read(context, &mut buf[filled..]) {
                Poll::Ready(Ok(read @ 1..)) => filled += read,
                Poll::Ready(_) | Poll::Pending => break,
            }
        }
        Poll::Ready(Ok(filled))
    }

    fn poll_write(
        &mut self,
        context: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<Result<usize, NetError>> {
        self.inner.poll_write(context, buf)
    }

    fn poll_close(&mut self, context: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        self.inner.poll_close(context)
    }
}

async fn dial(net: &Arc<dyn Net>) -> Result<Box<dyn ByteStream>, TlsError> {
    let addresses = net.resolve(HOST, 443).await.map_err(TlsError::Net)?;
    let address = *addresses.first().ok_or(TlsError::Net(NetError::Resolve))?;
    let mut last = NetError::Refused;
    for _ in 0..ATTEMPTS {
        match net.connect(address).await {
            Ok(inner) => {
                return Ok(Box::new(Coalescing {
                    inner,
                    net: Arc::clone(net),
                }));
            }
            Err(error) => last = error,
        }
    }
    Err(TlsError::Net(last))
}

async fn negotiate(
    net: &Arc<dyn Net>,
    config: &Arc<TlsConfig>,
    memo: Box<dyn ChainMemo + Send>,
    offered_h2: bool,
) -> Result<(TlsStream<Box<dyn ByteStream>>, Chose), TlsError> {
    let stream = dial(net).await?;
    let tls = if offered_h2 {
        match connect_negotiated(config, HOST, stream, net, memo).await? {
            Negotiated::Http1(tls) if tls.protocol() == Protocol::Http1 => tls,
            Negotiated::Http2(tls) if tls.protocol() == Protocol::Http2 => tls,
            Negotiated::Http1(_) | Negotiated::Http2(_) => {
                panic!("the type and the stream name different protocols")
            }
        }
    } else {
        connect_known(config, HOST, stream, net, memo).await?
    };
    let chose = Chose {
        offered_h2,
        protocol: tls.protocol(),
    };
    Ok((tls, chose))
}

async fn rests_with_buffers_after_release(
    tls: &mut TlsStream<Box<dyn ByteStream>>,
    lends: bool,
) -> bool {
    let mut spare = [0_u8; 16];
    let mut lent = vec![0_u8; LENT_IDLE_BYTES];
    tls.keep_buffers(true);
    let waiting = poll_fn(|context| {
        Poll::Ready(if lends {
            tls.poll_read_into(context, &mut lent).map_ok(drop)
        } else {
            tls.poll_read(context, &mut spare).map_ok(drop)
        })
    })
    .await;
    if waiting.is_ready() {
        return false;
    }
    tls.keep_buffers(false);
    let _ = poll_fn(|context| {
        Poll::Ready(if lends {
            tls.poll_read_into(context, &mut lent).map_ok(drop)
        } else {
            tls.poll_read(context, &mut spare).map_ok(drop)
        })
    })
    .await;
    tls.rests_with_buffers()
}

async fn client(
    net: Arc<dyn Net>,
    config: Arc<TlsConfig>,
    mode: u8,
    memo: (usize, Box<dyn ChainMemo + Send>),
) -> Result<Report, TlsError> {
    let (partition, memo) = memo;
    let offered_h2 = draw(&*net, 2) == 0;
    let length = 1 + draw(&*net, PAYLOAD_BYTES_MAX);
    let mut payload = vec![0_u8; usize::try_from(length).expect("small")];
    net.fill_entropy(&mut payload).map_err(TlsError::Net)?;
    let (mut tls, chose) = negotiate(&net, &config, memo, offered_h2).await?;
    let mut header = vec![mode];
    header.extend_from_slice(&u32::try_from(length).expect("small").to_le_bytes());
    header.extend_from_slice(&payload);
    let echoed = if draw(&*net, 2) == 0 {
        exchange_for(&mut tls, &header, payload.len()).await
    } else {
        exchange_mixed(&mut tls, &*net, &header, payload.len()).await
    }
    .map_err(TlsError::Net)?;
    let equal = echoed == payload;
    if mode == b'T' {
        let mut after = [0_u8; 16];
        let _ = poll_fn(|context| tls.poll_write(context, b"after the cut")).await;
        let eof = read_some(&mut tls, &mut after).await;
        return Ok(Report::Cut {
            equal,
            eof,
            partition,
            chose,
        });
    }
    let lends = draw(&*net, 2) == 0;
    let kept = rests_with_buffers_after_release(&mut tls, lends).await;
    poll_fn(|context| tls.poll_close(context))
        .await
        .map_err(TlsError::Net)?;
    Ok(Report::Echoed {
        equal,
        partition,
        chose,
        kept,
    })
}

async fn wrong_name(net: Arc<dyn Net>, config: Arc<TlsConfig>) -> Report {
    let refused = async {
        let stream = dial(&net).await?;
        connect(&config, WRONG_HOST, stream, &net).await.map(drop)
    };
    match refused.await {
        Ok(()) => Report::Failed(TlsError::ServerName),
        Err(error) => Report::Refused(error),
    }
}

fn spawn_clients(net: &Arc<dyn Net>, config: &Arc<TlsConfig>, reports: &mpsc::Sender<Report>) {
    let roles = [(ECHO_CLIENTS, b'E'), (CUT_CLIENTS, b'T')];
    let mut spawned = 0_usize;
    for (count, mode) in roles {
        for _ in 0..count {
            let (net_task, config, mut reports) =
                (Arc::clone(net), Arc::clone(config), reports.clone());
            let partition = spawned % PARTITIONS.len();
            let memo = (partition, memo(partition));
            spawned += 1;
            net.spawn(Box::pin(async move {
                let report = client(net_task, config, mode, memo)
                    .await
                    .unwrap_or_else(Report::Failed);
                reports.send(report).await.ok();
            }))
            .expect("a client");
        }
    }
    for _ in 0..NAME_CLIENTS {
        let (net_task, config, mut reports) =
            (Arc::clone(net), Arc::clone(config), reports.clone());
        net.spawn(Box::pin(async move {
            let report = wrong_name(net_task, config).await;
            reports.send(report).await.ok();
        }))
        .expect("a name client");
    }
}

fn run(seed: u64, canary: Option<&str>, chain: &Chain) -> Outcome {
    let world = World::new(seed);
    world.set_faults(faults(seed));
    let server = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)), 443);
    world.name(HOST, &[server.ip()]).expect("a name");
    let listener = world.listen(server).expect("a listener");
    let net = world.net();
    let trusted = TlsConfig::from_der_roots(&chain.root).expect("the test root");
    let config = arm(&trusted, canary).expect("a known canary");
    let alpn = server_alpn(seed);
    let mut server_config = ServerConfig::clone(&server_config(chain, &[&rustls::version::TLS13]));
    server_config.alpn_protocols = alpn.iter().map(|protocol| protocol.to_vec()).collect();
    let server_config = Arc::new(server_config);
    let (server_reports, mut from_server) = mpsc::channel(64);
    net.spawn(Box::pin(serve(
        Arc::clone(&net),
        listener,
        vec![server_config],
        server_reports,
    )))
    .expect("the server");
    let (sender, mut receiver) = mpsc::channel(64);
    fresh_store();
    spawn_clients(&net, &config, &sender);
    drop(sender);
    let settle = Arc::clone(&net);
    let finished = world.block_on(async move {
        let mut reports = Vec::new();
        while let Some(report) = receiver.recv().await {
            reports.push(report);
        }
        settle
            .sleep_until_ms(settle.now_ms() + SETTLE_MS)
            .await
            .expect("a settling sleep");
        let mut context = Context::from_waker(Waker::noop());
        while let Poll::Ready(Some(report)) = from_server.poll_recv(&mut context) {
            reports.push(report);
        }
        reports
    });
    let injected = world.injected();
    let checks = checks();
    let (verdict, reports) = match finished {
        Ok(reports) => (judge(seed, &reports, injected, checks), reports),
        Err(error) => (Verdict::Fail(error.to_string()), Vec::new()),
    };
    Outcome {
        verdict,
        digest: world.digest(),
        injected,
        reports,
        checks,
    }
}

fn server_alpn(seed: u64) -> &'static [&'static [u8]] {
    SERVER_ALPN[usize::try_from(seed % 3).expect("small")]
}

fn judge_protocol(report: &Report, server_h2: bool) -> Result<(), String> {
    let (Report::Echoed { chose, .. } | Report::Cut { chose, .. }) = report else {
        return Ok(());
    };
    let expected = if chose.offered_h2 && server_h2 {
        Protocol::Http2
    } else {
        Protocol::Http1
    };
    if chose.protocol == expected {
        return Ok(());
    }
    Err(format!(
        "a client read {chose:?} from a server that offers h2: {server_h2}"
    ))
}

fn judge_report(report: &Report, faulty: bool) -> Result<bool, String> {
    if matches!(report, Report::Echoed { kept: true, .. }) {
        return Err("a stream told to release its buffers kept them while a read waited".into());
    }
    let succeeded = matches!(
        report,
        Report::Echoed { equal: true, .. }
            | Report::Cut {
                equal: true,
                eof: Err(NetError::Io(ErrorKind::UnexpectedEof)),
                ..
            }
    );
    let expected = matches!(
        report,
        Report::Refused(TlsError::Certificate(x509_verify::Error::HostnameMismatch))
            | Report::ServerFailed
    ) || matches!(report, Report::Served { mode, complete, close_notify }
        if *close_notify || !complete || *mode != b'E');
    let faulted = faulty
        && matches!(
            report,
            Report::Refused(TlsError::Net(NetError::Refused | NetError::Reset))
                | Report::Failed(TlsError::Net(NetError::Refused | NetError::Reset))
        );
    if succeeded {
        return Ok(true);
    }
    if expected || faulted {
        return Ok(false);
    }
    Err(format!("an unexpected report: {report:?}"))
}

fn judge_checks(reports: &[Report], checks: [u32; 2]) -> Result<(), String> {
    for (partition, &count) in checks.iter().enumerate() {
        let connected = reports.iter().any(|report| {
            matches!(report, Report::Echoed { partition: at, .. } | Report::Cut { partition: at, .. }
                if *at == partition)
        });
        if count > 1 || (connected && count == 0) {
            return Err(format!(
                "partition {partition} checked the chain {count} times in a burst"
            ));
        }
    }
    Ok(())
}

fn judge(seed: u64, reports: &[Report], injected: Injected, checks: [u32; 2]) -> Verdict {
    if let Err(reason) = judge_checks(reports, checks) {
        return Verdict::Fail(reason);
    }
    let faulty = faults(seed) != Faults::default();
    let server_h2 = server_alpn(seed).contains(&&b"h2"[..]);
    let mut succeeded = 0;
    for report in reports {
        if let Err(reason) = judge_protocol(report, server_h2) {
            return Verdict::Fail(reason);
        }
        match judge_report(report, faulty) {
            Ok(true) => succeeded += 1,
            Ok(false) => {}
            Err(reason) => return Verdict::Fail(reason),
        }
    }
    let clients = ECHO_CLIENTS + CUT_CLIENTS + NAME_CLIENTS;
    let client_reports = reports
        .iter()
        .filter(|report| !matches!(report, Report::Served { .. } | Report::ServerFailed))
        .count();
    if client_reports != clients as usize {
        return Verdict::Fail("a client never reported".to_owned());
    }
    if !faulty && injected != Injected::default() {
        return Verdict::Fail("a fault came up that nobody asked for".to_owned());
    }
    if !faulty && succeeded != ECHO_CLIENTS + CUT_CLIENTS {
        return Verdict::Fail("a client failed without a fault".to_owned());
    }
    if succeeded == 0 {
        return Verdict::Inconclusive("faults refused or reset every client".to_owned());
    }
    Verdict::Pass
}

fn run_set(canary: Option<&str>, chain: &Chain) -> Vec<(u64, Outcome)> {
    SEEDS
        .iter()
        .map(|&seed| (seed, run(seed, canary, chain)))
        .collect()
}

fn judge_set(outcomes: &[(u64, Outcome)]) -> Result<(), String> {
    let mut total = Injected::default();
    for (seed, outcome) in outcomes {
        if let Verdict::Fail(reason) = &outcome.verdict {
            return Err(format!("seed {seed}: {reason}"));
        }
        total.refused += outcome.injected.refused;
        total.resets += outcome.injected.resets;
        total.delayed += outcome.injected.delayed;
    }
    if total.refused == 0 || total.resets == 0 || total.delayed == 0 {
        return Err(format!(
            "the seeds asked for faults that never came up: {total:?}"
        ));
    }
    Ok(())
}

fn sim_chain() -> Chain {
    ed25519_chain()
}

#[test]
fn committed_seeds_pass_and_replay() {
    let chain = sim_chain();
    let first = run_set(None, &chain);
    let again = run_set(None, &chain);
    assert_eq!(first, again, "a seed replayed differently");
    judge_set(&first).unwrap_or_else(|reason| panic!("{reason}"));
    let digests: BTreeSet<u64> = first.iter().map(|(_, outcome)| outcome.digest).collect();
    assert_eq!(
        digests.len(),
        SEEDS.len(),
        "the digest tells every seed apart"
    );
    let passed = first
        .iter()
        .filter(|(_, outcome)| outcome.verdict == Verdict::Pass)
        .count();
    let resets: u32 = first
        .iter()
        .map(|(_, outcome)| outcome.injected.resets)
        .sum();
    let refused: u32 = first
        .iter()
        .map(|(_, outcome)| outcome.injected.refused)
        .sum();
    let delayed: u32 = first
        .iter()
        .map(|(_, outcome)| outcome.injected.delayed)
        .sum();
    let checks: u32 = first
        .iter()
        .map(|(_, outcome)| outcome.checks.iter().sum::<u32>())
        .sum();
    println!(
        "{} seeds: {passed} passed; faults: {refused} refused, {resets} resets, {delayed} delayed; \
         {checks} chain checks for {} memo connections",
        SEEDS.len(),
        SEEDS.len() * (ECHO_CLIENTS + CUT_CLIENTS) as usize
    );
}

#[test]
fn committed_seeds_catch_every_canary() {
    let chain = sim_chain();
    let mut uncaught = Vec::new();
    for canary in CANARIES {
        match judge_set(&run_set(Some(canary.name), &chain)) {
            Err(reason) => println!("canary {}: caught, {reason}", canary.name),
            Ok(()) => uncaught.push(canary.name),
        }
    }
    assert!(
        uncaught.is_empty(),
        "no committed seed catches {uncaught:?}"
    );
    assert!(
        arm(
            &TlsConfig::mozilla().expect("roots"),
            Some("no-such-canary")
        )
        .is_none()
    );
}

async fn known_connect(
    net: &Arc<dyn Net>,
    config: &Arc<TlsConfig>,
    name: &str,
) -> Result<u32, TlsError> {
    let stream = dial(net).await?;
    let mut tls = connect_known(config, name, stream, net, memo(0)).await?;
    poll_fn(|context| tls.poll_close(context))
        .await
        .map_err(TlsError::Net)?;
    Ok(checks()[0])
}

fn presenting(certs: &[&[u8]], key: Vec<u8>) -> Arc<ServerConfig> {
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(key));
    let signing = provider
        .key_provider
        .load_private_key(key)
        .expect("a signing key");
    let certs = certs
        .iter()
        .map(|cert| CertificateDer::from(cert.to_vec()))
        .collect();
    let resolver = SingleCertAndKey::from(CertifiedKey::new(certs, signing));
    let mut config = ServerConfig::builder_with_provider(provider)
        .with_protocol_versions(&[&rustls::version::TLS13])
        .expect("the versions")
        .with_no_client_auth()
        .with_cert_resolver(Arc::new(resolver));
    config.alpn_protocols = vec![b"http/1.1".to_vec()];
    config.send_tls13_tickets = 0;
    Arc::new(config)
}

fn impostor_key() -> Vec<u8> {
    let mut key = ED25519_PKCS8_PREFIX.to_vec();
    key.extend_from_slice(&IMPOSTOR_SEED);
    key
}

#[test]
fn a_memo_skips_the_check_for_the_same_bytes_name_roots_and_time_alone() {
    let chain = sim_chain();
    let world = World::new(0);
    let server = SocketAddr::new(IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)), 443);
    world.name(HOST, &[server.ip()]).expect("a name");
    let listener = world.listen(server).expect("a listener");
    let net = world.net();
    let config = TlsConfig::from_der_roots(&chain.root).expect("the test root");
    let same_root = TlsConfig::from_der_roots(&chain.root).expect("the test root again");
    let (server_reports, _from_server) = mpsc::channel(64);
    let tls13 = server_config(&chain, &[&rustls::version::TLS13]);
    let changed = presenting(&[&chain.leaf, &chain.root], chain.key.clone());
    let impostor = presenting(&[&chain.leaf], impostor_key());
    let turns = vec![
        Arc::clone(&tls13),
        Arc::clone(&tls13),
        Arc::clone(&tls13),
        Arc::clone(&tls13),
        changed,
        impostor,
        tls13,
    ];
    net.spawn(Box::pin(serve(
        Arc::clone(&net),
        listener,
        turns,
        server_reports,
    )))
    .expect("the server");
    fresh_store();
    let outcomes = world
        .block_on(async {
            let first = known_connect(&net, &config, HOST).await;
            let again = known_connect(&net, &config, HOST).await;
            let renamed = known_connect(&net, &config, WRONG_HOST).await;
            let other_roots = known_connect(&net, &same_root, HOST).await;
            let changed = known_connect(&net, &config, HOST).await;
            let impostor = known_connect(&net, &config, HOST).await;
            world.set_unix_time_s(UNIX_S_YEAR_5000);
            let late = known_connect(&net, &config, HOST).await;
            [first, again, renamed, other_roots, changed, impostor, late]
        })
        .expect("the run ends");
    assert_eq!(
        outcomes,
        [
            Ok(1),
            Ok(1),
            Err(TlsError::Certificate(x509_verify::Error::HostnameMismatch)),
            Ok(2),
            Ok(3),
            Err(TlsError::Protocol(tls_client::Error::Local(
                tls_client::AlertDescription::DecryptError,
                tls_client::Reason::Signature,
            ))),
            Err(TlsError::Certificate(x509_verify::Error::Expired)),
        ],
        "a memo skips the path check for the same octets, name, roots and validity, and \
         the server's signature is checked every time"
    );
    assert_eq!(
        checks(),
        [3, 0],
        "the impostor reused the chain check and failed its signature, and a failed check records nothing"
    );
}

#[test]
fn the_comparator_sees_a_changed_run() {
    let chain = sim_chain();
    let first = run(1, None, &chain);
    let mut changed = first.clone();
    changed.digest ^= 1;
    assert_ne!(first, changed);
    assert_ne!(run(1, None, &chain).digest, run(2, None, &chain).digest);
}

#[test]
#[ignore = "a hunt: SIM_FROM and SIM_COUNT pick the seeds, SIM_TRACE prints each event"]
fn hunt() {
    let chain = sim_chain();
    let from: u64 = std::env::var("SIM_FROM").map_or(0, |value| value.parse().expect("SIM_FROM"));
    let count: u64 =
        std::env::var("SIM_COUNT").map_or(256, |value| value.parse().expect("SIM_COUNT"));
    let (mut passed, mut inconclusive, mut failed) = (0, 0, Vec::new());
    for seed in from..from + count {
        match run(seed, None, &chain).verdict {
            Verdict::Pass => passed += 1,
            Verdict::Inconclusive(_) => inconclusive += 1,
            Verdict::Fail(reason) => failed.push(format!("seed {seed}: {reason}")),
        }
    }
    println!(
        "{count} seeds: {passed} passed, {} failed, {inconclusive} inconclusive",
        failed.len()
    );
    assert!(failed.is_empty(), "{failed:#?}");
}
