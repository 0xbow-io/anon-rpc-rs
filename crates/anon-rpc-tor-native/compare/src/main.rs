#[cfg(feature = "heap-count")]
mod heap;

mod flow;
mod http;

use std::future::Future;
use std::path::PathBuf;
use std::pin::{Pin, pin};
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};
use std::time::Instant;

use anon_rpc_tor_native::{Config, Dirs, Tor};
use arti_client::config::TorClientConfigBuilder;
use arti_client::{TorClient, TorClientConfig};
use flow::{Engine, Flow, Opened, Opener, RPC_PORT, Wire};
use poll_loop::{ByteStream as _, Net, NetError, Runtime, RuntimeConfig};
use tls_stream::TlsConfig;
use tokio::io::{AsyncRead as _, AsyncWrite as _};

const THREADS_MAX: usize = 256;

struct Sample {
    ready_ms: u128,
    flow: Flow,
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

pub(crate) fn mark(phase: &str) {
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

struct OursWire(tls_stream::TlsStream<anon_rpc_tor_native::TorStream>);

impl Wire for OursWire {
    fn poll_read(&mut self, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<Result<usize, String>> {
        self.0
            .poll_read(cx, buf)
            .map_err(|error| format!("{error:?}"))
    }

    fn poll_write(&mut self, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize, String>> {
        self.0
            .poll_write(cx, buf)
            .map_err(|error: NetError| format!("{error:?}"))
    }

    fn poll_flush(&mut self, _cx: &mut Context<'_>) -> Poll<Result<(), String>> {
        Poll::Ready(Ok(()))
    }
}

fn ours_opener(net: &Arc<dyn Net>, tls: &Arc<TlsConfig>, tor: Tor) -> Opener {
    let (net, tls) = (Arc::clone(net), Arc::clone(tls));
    Arc::new(move |host: &'static str| {
        let (net, tls, tor) = (Arc::clone(&net), Arc::clone(&tls), tor.clone());
        Box::pin(async move {
            let started = Instant::now();
            let stream = tor
                .connect(host, RPC_PORT)
                .await
                .map_err(|failure| failure.to_string())?;
            let connect_ms = started.elapsed().as_millis();
            let stream = tls_stream::connect(&tls, host, stream, &net)
                .await
                .map_err(|error| format!("{error:?}"))?;
            Ok(Opened {
                wire: Box::new(OursWire(stream)),
                connect_ms,
                tls_ms: started.elapsed().as_millis(),
            })
        })
    })
}

fn trace_spans(net: &Arc<dyn Net>, tor: &Tor) {
    if std::env::var_os("COMPARE_TRACE").is_none() {
        return;
    }
    let mut events = tor.events();
    let _ = net.spawn(Box::pin(async move {
        // Bound: the stream ends when the client closes.
        while let Some(event) = events.next().await {
            if let anon_rpc_tor_native::Event::Span(span) = event {
                eprintln!(
                    "span unix_ms={} at_ms={} {}.{} {}ms {}",
                    flow::unix_ms(),
                    span.at_ms,
                    span.component,
                    span.event,
                    span.elapsed_ms,
                    span.detail
                );
            }
        }
    }));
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
    trace_spans(&net, &tor);
    let (booted, ready_ms) = timed(|| block_on(tor.bootstrap()));
    booted.map_err(|failure| failure.to_string())?;
    mark("ready");
    let spawn_net = Arc::clone(&net);
    let engine = Arc::new(Engine {
        name: "ours",
        session: ours_opener(&net, &tls, tor.clone()),
        keyed: ours_opener(&net, &tls, tor.isolated()),
        spawn: Arc::new(move |task| {
            let _ = spawn_net.spawn(task);
        }),
    });
    let (answer, answered) = std::sync::mpsc::channel();
    net.spawn(Box::pin(async move {
        let _ = answer.send(flow::session(engine).await);
    }))
    .map_err(|error| error.to_string())?;
    let flow = answered.recv().map_err(|error| error.to_string())??;
    block_on(tor.close());
    runtime.shutdown();
    if std::env::var_os("COMPARE_ROOT").is_none() {
        let _ = std::fs::remove_dir_all(root);
    }
    Ok(Sample { ready_ms, flow })
}

type ArtiTls = tokio_rustls::client::TlsStream<arti_client::DataStream>;

struct ArtiWire(ArtiTls);

impl Wire for ArtiWire {
    fn poll_read(&mut self, cx: &mut Context<'_>, buf: &mut [u8]) -> Poll<Result<usize, String>> {
        let mut read = tokio::io::ReadBuf::new(buf);
        match Pin::new(&mut self.0).poll_read(cx, &mut read) {
            Poll::Ready(Ok(())) => Poll::Ready(Ok(read.filled().len())),
            Poll::Ready(Err(error)) => Poll::Ready(Err(error.to_string())),
            Poll::Pending => Poll::Pending,
        }
    }

    fn poll_write(&mut self, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize, String>> {
        Pin::new(&mut self.0)
            .poll_write(cx, buf)
            .map_err(|error| error.to_string())
    }

    fn poll_flush(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), String>> {
        Pin::new(&mut self.0)
            .poll_flush(cx)
            .map_err(|error| error.to_string())
    }
}

type ArtiClient = Arc<TorClient<tor_rtcompat::PreferredRuntime>>;

fn arti_opener(tor: ArtiClient, tls: tokio_rustls::TlsConnector) -> Opener {
    Arc::new(move |host: &'static str| {
        let (tor, tls) = (Arc::clone(&tor), tls.clone());
        Box::pin(async move {
            let started = Instant::now();
            let stream = tor
                .connect((host, RPC_PORT))
                .await
                .map_err(|error| error.to_string())?;
            let connect_ms = started.elapsed().as_millis();
            let name =
                rustls::pki_types::ServerName::try_from(host).map_err(|error| error.to_string())?;
            let stream = tls
                .connect(name, stream)
                .await
                .map_err(|error| error.to_string())?;
            Ok(Opened {
                wire: Box::new(ArtiWire(stream)),
                connect_ms,
                tls_ms: started.elapsed().as_millis(),
            })
        })
    })
}

fn arti_tls() -> tokio_rustls::TlsConnector {
    let mut roots = rustls::RootCertStore::empty();
    roots.extend(webpki_roots::TLS_SERVER_ROOTS.iter().cloned());
    let mut config = rustls::ClientConfig::builder()
        .with_root_certificates(roots)
        .with_no_client_auth();
    config.resumption = rustls::client::Resumption::disabled();
    tokio_rustls::TlsConnector::from(Arc::new(config))
}

fn arti() -> Result<Sample, String> {
    let _ = rustls::crypto::ring::default_provider().install_default();
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .map_err(|error| error.to_string())?;
    let root = temp_root("arti");
    let tls = arti_tls();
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
        let engine = Arc::new(Engine {
            name: "arti",
            session: arti_opener(Arc::clone(&tor), tls.clone()),
            keyed: arti_opener(tor.isolated_client(), tls.clone()),
            spawn: Arc::new(|task| {
                tokio::spawn(task);
            }),
        });
        let flow = flow::session(engine).await?;
        Ok::<_, String>(Sample { ready_ms, flow })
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
    for line in flow::phases() {
        println!("{line}");
    }
    match sample {
        Ok(Sample { ready_ms, flow }) => println!(
            "{{\"engine\":\"{engine}\",\"ready_ms\":{ready_ms},\"first_ms\":{},\"repeat_median_ms\":{},\"repeat_ms\":{:?},\"keyed_ms\":{},\"burst\":{},\"burst_ms\":{},\"burst_ok\":{},\"burst_failed\":{},\"burst_429\":{}}}",
            flow.first_ms,
            median(&flow.later_ms),
            flow.later_ms,
            flow.keyed_ms,
            flow::burst_calls(),
            flow.burst_ms,
            flow.burst_ok,
            flow.burst_failed,
            flow.burst_429
        ),
        Err(error) => {
            println!("{{\"engine\":\"{engine}\",\"error\":{error:?}}}");
            std::process::exit(1);
        }
    }
}
