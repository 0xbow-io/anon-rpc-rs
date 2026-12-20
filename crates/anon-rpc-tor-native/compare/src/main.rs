#[cfg(feature = "heap-count")]
mod heap;

use std::future::{Future, poll_fn};
use std::path::PathBuf;
use std::pin::pin;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};
use std::time::Instant;

use anon_rpc_tor_native::{Config, Dirs, Tor};
use arti_client::config::TorClientConfigBuilder;
use arti_client::{TorClient, TorClientConfig};
use poll_loop::{ByteStream, Net, NetError, Runtime, RuntimeConfig};
use tls_stream::TlsConfig;
use tokio::io::{AsyncReadExt as _, AsyncWriteExt as _};

const RPC_HOSTS: &[&str] = &[
    "ethereum-rpc.publicnode.com",
    "eth.drpc.org",
    "eth.llamarpc.com",
];
const RPC_PORT: u16 = 443;
const CHAIN_ID_BODY: &str = r#"{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}"#;
const MAINNET: &str = r#""result":"0x1""#;
const REPEATS: usize = 10;
const REPEATS_MAX: usize = 1_000;
const THREADS_MAX: usize = 256;

struct Sample {
    ready_ms: u128,
    first_ms: u128,
    repeat_ms: Vec<u128>,
    keyed_ms: u128,
}

fn request(host: &str) -> String {
    format!(
        "POST / HTTP/1.1\r\nHost: {host}\r\nContent-Type: application/json\r\n\
         Content-Length: {}\r\nConnection: close\r\n\r\n{CHAIN_ID_BODY}",
        CHAIN_ID_BODY.len()
    )
}

fn check(answer: &[u8]) -> Result<(), String> {
    let text = String::from_utf8_lossy(answer);
    if text.contains(MAINNET) {
        return Ok(());
    }
    Err(text.lines().next().unwrap_or_default().to_owned())
}

fn temp_root(engine: &str) -> PathBuf {
    if let Some(root) = std::env::var_os("COMPARE_ROOT") {
        return PathBuf::from(root).join(engine);
    }
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |since| since.as_nanos());
    std::env::temp_dir().join(format!(
        "anon-rpc-tor-compare-{engine}-{}-{nanos}",
        std::process::id()
    ))
}

fn repeats() -> usize {
    std::env::var("COMPARE_REPEATS")
        .ok()
        .and_then(|text| text.parse().ok())
        .map_or(REPEATS, |count: usize| count.clamp(1, REPEATS_MAX))
}

fn thread_line(task: &std::path::Path) -> Option<String> {
    let comm = std::fs::read_to_string(task.join("comm")).ok()?;
    let schedstat = std::fs::read_to_string(task.join("schedstat")).ok()?;
    let status = std::fs::read_to_string(task.join("status")).ok()?;
    let field = |name: &str| {
        status
            .lines()
            .find_map(|line| line.strip_prefix(name))
            .map_or("0", str::trim)
            .to_owned()
    };
    let cpu_ns = schedstat.split_whitespace().next().unwrap_or("0");
    Some(format!(
        "{} cpu_ns={cpu_ns} voluntary={} involuntary={}",
        comm.trim(),
        field("voluntary_ctxt_switches:"),
        field("nonvoluntary_ctxt_switches:")
    ))
}

fn mark(phase: &str) {
    let micros = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |since| since.as_micros());
    eprintln!("mark {phase} unix_us={micros}");
    #[cfg(feature = "heap-count")]
    heap::report(phase);
    let Ok(tasks) = std::fs::read_dir("/proc/self/task") else {
        return;
    };
    for task in tasks.flatten().take(THREADS_MAX) {
        if let Some(line) = thread_line(&task.path()) {
            eprintln!("thread {phase} tid={} {line}", task.file_name().display());
        }
    }
    if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
        for line in status
            .lines()
            .filter(|line| line.starts_with("VmHWM") || line.starts_with("VmRSS"))
        {
            eprintln!("memory {phase} {line}");
        }
    }
}

fn timed<T>(run: impl FnOnce() -> T) -> (T, u128) {
    let started = Instant::now();
    let value = run();
    (value, started.elapsed().as_millis())
}

struct Parker(Thread);

impl Wake for Parker {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }
}

fn block_on<F: Future>(future: F) -> F::Output {
    let mut future = pin!(future);
    let waker = Waker::from(Arc::new(Parker(thread::current())));
    let mut cx = Context::from_waker(&waker);
    // Bound: the harness waits on the live network, and its caller's timeout ends it.
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut cx) {
            return output;
        }
        thread::park();
    }
}

fn on_loop(net: &Arc<dyn Net>, tls: &Arc<TlsConfig>, tor: &Tor) -> Result<(), String> {
    let (answer, answered) = std::sync::mpsc::channel();
    let (net_task, tls, tor) = (Arc::clone(net), Arc::clone(tls), tor.clone());
    net.spawn(Box::pin(async move {
        let _ = answer.send(ours_request(&net_task, &tls, &tor).await);
    }))
    .map_err(|error| error.to_string())?;
    answered.recv().map_err(|error| error.to_string())?
}

fn repeats_on_loop(
    net: &Arc<dyn Net>,
    tls: &Arc<TlsConfig>,
    tor: &Tor,
) -> Result<Vec<u128>, String> {
    let (answer, answered) = std::sync::mpsc::channel();
    let (net_task, tls, tor) = (Arc::clone(net), Arc::clone(tls), tor.clone());
    net.spawn(Box::pin(async move {
        let mut repeat_ms = Vec::new();
        for _ in 0..repeats() {
            let started = Instant::now();
            if let Err(error) = ours_request(&net_task, &tls, &tor).await {
                let _ = answer.send(Err(error));
                return;
            }
            repeat_ms.push(started.elapsed().as_millis());
        }
        let _ = answer.send(Ok(repeat_ms));
    }))
    .map_err(|error| error.to_string())?;
    answered.recv().map_err(|error| error.to_string())?
}

async fn ours_request(net: &Arc<dyn Net>, tls: &Arc<TlsConfig>, tor: &Tor) -> Result<(), String> {
    let mut errors = Vec::new();
    for host in RPC_HOSTS {
        match ours_host(net, tls, tor, host).await {
            Ok(()) => {
                if !errors.is_empty() {
                    eprintln!("fallback {}", errors.join("; "));
                }
                return Ok(());
            }
            Err(error) => errors.push(format!("{host}: {error}")),
        }
    }
    Err(errors.join("; "))
}

async fn ours_host(
    net: &Arc<dyn Net>,
    tls: &Arc<TlsConfig>,
    tor: &Tor,
    host: &str,
) -> Result<(), String> {
    let stream = tor
        .connect(host, RPC_PORT)
        .await
        .map_err(|failure| failure.to_string())?;
    let mut stream = tls_stream::connect(tls, host, stream, net)
        .await
        .map_err(|error| format!("{error:?}"))?;
    let mut bytes = request(host).into_bytes();
    let mut at = 0;
    // Bound: each turn writes at least one byte or returns the error.
    while at < bytes.len() {
        at += poll_fn(|cx| stream.poll_write(cx, &bytes[at..]))
            .await
            .map_err(|error: NetError| format!("{error:?}"))?;
    }
    bytes.clear();
    let mut buf = vec![0_u8; 16 * 1024];
    // Bound: the server closes the connection after one answer.
    loop {
        let read = poll_fn(|cx| stream.poll_read(cx, &mut buf))
            .await
            .map_err(|error| format!("{error:?}"))?;
        if read == 0 {
            return check(&bytes);
        }
        bytes.extend_from_slice(&buf[..read]);
    }
}

fn ours() -> Result<Sample, String> {
    let runtime = Runtime::start(RuntimeConfig {
        name: "compare".to_owned(),
        storage_dir: None,
    })
    .map_err(|error| error.to_string())?;
    let net: Arc<dyn Net> = Arc::new(runtime.clone());
    let root = temp_root("ours");
    let dirs = Dirs::under(&root.join("data"), &root.join("cache"));
    let tls = TlsConfig::mozilla().map_err(|error| format!("{error:?}"))?;
    mark("start");
    let tor =
        Tor::start(Arc::clone(&net), Config::tor_network(), dirs).map_err(|f| f.to_string())?;
    if std::env::var_os("COMPARE_TRACE").is_some() {
        let mut events = tor.events();
        let _ = net.spawn(Box::pin(async move {
            // Bound: the stream ends when the client closes.
            while let Some(event) = events.next().await {
                if let anon_rpc_tor_native::Event::Span(span) = event {
                    eprintln!(
                        "span {} {}.{} {}ms {}",
                        span.at_ms, span.component, span.event, span.elapsed_ms, span.detail
                    );
                }
            }
        }));
    }
    let (booted, ready_ms) = timed(|| block_on(tor.bootstrap()));
    booted.map_err(|failure| failure.to_string())?;
    mark("ready");
    let (first, first_ms) = timed(|| on_loop(&net, &tls, &tor));
    first?;
    mark("first");
    let repeat_ms = repeats_on_loop(&net, &tls, &tor)?;
    mark("repeats");
    let keyed = tor.isolated();
    let (answer, keyed_ms) = timed(|| on_loop(&net, &tls, &keyed));
    answer?;
    block_on(tor.close());
    runtime.shutdown();
    if std::env::var_os("COMPARE_ROOT").is_none() {
        let _ = std::fs::remove_dir_all(root);
    }
    Ok(Sample {
        ready_ms,
        first_ms,
        repeat_ms,
        keyed_ms,
    })
}

async fn arti_request(
    tor: &TorClient<tor_rtcompat::PreferredRuntime>,
    tls: &tokio_rustls::TlsConnector,
) -> Result<(), String> {
    let mut errors = Vec::new();
    for host in RPC_HOSTS {
        match arti_host(tor, tls, host).await {
            Ok(()) => {
                if !errors.is_empty() {
                    eprintln!("fallback {}", errors.join("; "));
                }
                return Ok(());
            }
            Err(error) => errors.push(format!("{host}: {error}")),
        }
    }
    Err(errors.join("; "))
}

async fn arti_host(
    tor: &TorClient<tor_rtcompat::PreferredRuntime>,
    tls: &tokio_rustls::TlsConnector,
    host: &'static str,
) -> Result<(), String> {
    let stream = tor
        .connect((host, RPC_PORT))
        .await
        .map_err(|error| error.to_string())?;
    let name = rustls::pki_types::ServerName::try_from(host).map_err(|error| error.to_string())?;
    let mut stream = tls
        .connect(name, stream)
        .await
        .map_err(|error| error.to_string())?;
    stream
        .write_all(request(host).as_bytes())
        .await
        .map_err(|error| error.to_string())?;
    stream.flush().await.map_err(|error| error.to_string())?;
    let mut answer = Vec::new();
    stream
        .read_to_end(&mut answer)
        .await
        .map_err(|error| error.to_string())?;
    check(&answer)
}

fn arti() -> Result<Sample, String> {
    let _ = rustls::crypto::ring::default_provider().install_default();
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .map_err(|error| error.to_string())?;
    let root = temp_root("arti");
    let mut roots = rustls::RootCertStore::empty();
    roots.extend(webpki_roots::TLS_SERVER_ROOTS.iter().cloned());
    let mut config = rustls::ClientConfig::builder()
        .with_root_certificates(roots)
        .with_no_client_auth();
    config.resumption = rustls::client::Resumption::disabled();
    let tls = tokio_rustls::TlsConnector::from(Arc::new(config));
    let sample = runtime.block_on(async {
        let config: TorClientConfig =
            TorClientConfigBuilder::from_directories(root.join("state"), root.join("cache"))
                .build()
                .map_err(|error| error.to_string())?;
        let tor = TorClient::builder()
            .config(config)
            .create_unbootstrapped()
            .map_err(|error| error.to_string())?;
        mark("start");
        let started = Instant::now();
        tor.bootstrap().await.map_err(|error| error.to_string())?;
        let ready_ms = started.elapsed().as_millis();
        mark("ready");
        let started = Instant::now();
        arti_request(&tor, &tls).await?;
        let first_ms = started.elapsed().as_millis();
        mark("first");
        let mut repeat_ms = Vec::new();
        for _ in 0..repeats() {
            let started = Instant::now();
            arti_request(&tor, &tls).await?;
            repeat_ms.push(started.elapsed().as_millis());
        }
        mark("repeats");
        let keyed = tor.isolated_client();
        let started = Instant::now();
        arti_request(&keyed, &tls).await?;
        let keyed_ms = started.elapsed().as_millis();
        Ok::<_, String>(Sample {
            ready_ms,
            first_ms,
            repeat_ms,
            keyed_ms,
        })
    });
    if std::env::var_os("COMPARE_ROOT").is_none() {
        let _ = std::fs::remove_dir_all(root);
    }
    sample
}

fn median(values: &[u128]) -> u128 {
    let mut sorted = values.to_vec();
    sorted.sort_unstable();
    sorted.get(sorted.len() / 2).copied().unwrap_or_default()
}

fn main() {
    let engine = std::env::args().nth(1).unwrap_or_default();
    let sample = match engine.as_str() {
        "ours" => ours(),
        "arti" => arti(),
        _ => Err(String::from("usage: compare ours|arti")),
    };
    match sample {
        Ok(sample) => println!(
            "{{\"engine\":\"{engine}\",\"ready_ms\":{},\"first_ms\":{},\"repeat_median_ms\":{},\"repeat_ms\":{:?},\"keyed_ms\":{}}}",
            sample.ready_ms,
            sample.first_ms,
            median(&sample.repeat_ms),
            sample.repeat_ms,
            sample.keyed_ms
        ),
        Err(error) => {
            println!("{{\"engine\":\"{engine}\",\"error\":{error:?}}}");
            std::process::exit(1);
        }
    }
}
