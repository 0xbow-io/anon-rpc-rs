use std::future::{Future, poll_fn};
use std::path::PathBuf;
use std::pin::pin;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};

use anon_rpc_tor_native::{Config, Dirs, Event, Tor};
use poll_loop::{ByteStream, Net, NetError, Runtime, RuntimeConfig};
use tls_stream::TlsConfig;

const RPC_HOSTS: &[&str] = &[
    "ethereum-rpc.publicnode.com",
    "eth.drpc.org",
    "eth.llamarpc.com",
    "cloudflare-eth.com",
];
const RPC_PORT: u16 = 443;
const ONION_HOST: &str = "2gzyxa5ihm7nsggfxnu52rck2vv4rvmdlkiu3zzui5du4xyclen53wid.onion";
const ONION_PORT: u16 = 80;
const CHAIN_ID_BODY: &str = r#"{"jsonrpc":"2.0","id":1,"method":"eth_chainId","params":[]}"#;
const MAINNET: &str = r#""result":"0x1""#;
const RESPONSE_BYTES_MAX: usize = 1 << 20;
const REPEATS: u32 = 5;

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
    // Bound: the live gate waits on the network, and the job's own timeout ends it.
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut cx) {
            return output;
        }
        thread::park();
    }
}

async fn write_all(stream: &mut dyn ByteStream, mut bytes: &[u8]) -> Result<(), NetError> {
    // Bound: each turn writes at least one byte or returns the error.
    while !bytes.is_empty() {
        let written = poll_fn(|cx| stream.poll_write(cx, bytes)).await?;
        assert!(written > 0);
        bytes = &bytes[written..];
    }
    Ok(())
}

async fn read_to_end(stream: &mut dyn ByteStream) -> Result<Vec<u8>, NetError> {
    let mut received = Vec::new();
    let mut buf = vec![0_u8; 16 * 1024];
    // Bound: the response is at most RESPONSE_BYTES_MAX.
    loop {
        let read = poll_fn(|cx| stream.poll_read(cx, &mut buf)).await?;
        if read == 0 {
            return Ok(received);
        }
        received.extend_from_slice(&buf[..read]);
        assert!(
            received.len() <= RESPONSE_BYTES_MAX,
            "the response is too long"
        );
    }
}

fn chain_id_request(host: &str) -> String {
    format!(
        "POST / HTTP/1.1\r\nHost: {host}\r\nContent-Type: application/json\r\n\
         Content-Length: {}\r\nConnection: close\r\n\r\n{CHAIN_ID_BODY}",
        CHAIN_ID_BODY.len()
    )
}

async fn chain_id(
    net: &Arc<dyn Net>,
    tls: &Arc<TlsConfig>,
    tor: &Tor,
    host: &str,
) -> Result<String, String> {
    let stream = tor
        .connect(host, RPC_PORT)
        .await
        .map_err(|failure| format!("connect: {failure}"))?;
    let mut tls_stream = tls_stream::connect(tls, host, stream, net)
        .await
        .map_err(|error| format!("TLS: {error:?}"))?;
    write_all(&mut tls_stream, chain_id_request(host).as_bytes())
        .await
        .map_err(|error| format!("write: {error:?}"))?;
    let response = read_to_end(&mut tls_stream)
        .await
        .map_err(|error| format!("read: {error:?}"))?;
    Ok(String::from_utf8_lossy(&response).into_owned())
}

async fn onion(tor: &Tor) -> Result<String, String> {
    let mut stream = tor
        .connect(ONION_HOST, ONION_PORT)
        .await
        .map_err(|failure| format!("connect: {failure}"))?;
    let request = format!("GET / HTTP/1.1\r\nHost: {ONION_HOST}\r\nConnection: close\r\n\r\n");
    write_all(&mut stream, request.as_bytes())
        .await
        .map_err(|error| format!("write: {error:?}"))?;
    let response = read_to_end(&mut stream)
        .await
        .map_err(|error| format!("read: {error:?}"))?;
    Ok(String::from_utf8_lossy(&response).into_owned())
}

fn temp_dirs(net: &dyn Net) -> (PathBuf, Dirs) {
    let mut nonce = [0_u8; 8];
    net.fill_entropy(&mut nonce).expect("entropy");
    let root = std::env::temp_dir().join(format!(
        "anon-rpc-tor-native-live-{:016x}",
        u64::from_le_bytes(nonce)
    ));
    let dirs = Dirs::under(&root.join("data"), &root.join("cache"));
    (root, dirs)
}

fn timed<T>(net: &Arc<dyn Net>, future: impl Future<Output = T>) -> (T, u64) {
    let started_ms = net.now_ms();
    let value = block_on(future);
    (value, net.now_ms() - started_ms)
}

async fn mainnet(
    net: &Arc<dyn Net>,
    tls: &Arc<TlsConfig>,
    tor: &Tor,
) -> Result<&'static str, String> {
    let mut answers = Vec::new();
    for host in RPC_HOSTS {
        match chain_id(net, tls, tor, host).await {
            Ok(answer) if answer.contains(MAINNET) => return Ok(host),
            Ok(answer) => answers.push(format!(
                "{host}: {}",
                answer.lines().next().unwrap_or_default()
            )),
            Err(error) => answers.push(format!("{host}: {error}")),
        }
    }
    Err(answers.join("; "))
}

fn answered(label: &str, answer: Result<&'static str, String>) -> &'static str {
    answer.unwrap_or_else(|error| panic!("{label}: {error}"))
}

#[test]
#[ignore = "the live gate: it reaches the real Tor network"]
fn live_gate() {
    let runtime = Runtime::start(RuntimeConfig {
        name: "anon-rpc-tor-native-live".to_owned(),
        storage_dir: None,
    })
    .expect("the loop starts");
    let net: Arc<dyn Net> = Arc::new(runtime.clone());
    let (root, dirs) = temp_dirs(&*net);
    let tls = TlsConfig::mozilla().expect("the Mozilla roots");
    let tor = Tor::start(Arc::clone(&net), Config::tor_network(), dirs).expect("the driver starts");
    let mut events = tor.events();
    let mut spans = 0_u32;
    let trace = std::env::var_os("LIVE_TRACE").is_some();
    let mut boot = tor.bootstrap();
    let (booted, ready_ms) = timed(
        &net,
        poll_fn(|cx| {
            // Bound: the event queue holds at most EVENTS_QUEUE_MAX events.
            while let Poll::Ready(Some(event)) = events.poll_next(cx) {
                if trace {
                    println!("live event: {event:?}");
                }
                if let Event::Span(_) = event {
                    spans += 1;
                }
            }
            boot.as_mut().poll(cx)
        }),
    );
    booted.expect("the bootstrap");
    println!("live: ready_ms={ready_ms} spans={spans}");
    let (answer, first_ms) = timed(&net, mainnet(&net, &tls, &tor));
    let host = answered("the unkeyed request", answer);
    println!("live: first_request_ms={first_ms} host={host}");
    let mut repeats_ms = Vec::new();
    for _ in 0..REPEATS {
        let (answer, took_ms) = timed(&net, mainnet(&net, &tls, &tor));
        answered("a repeated request", answer);
        repeats_ms.push(took_ms);
    }
    println!("live: repeat_request_ms={repeats_ms:?}");
    let keyed = tor.isolated();
    let (answer, keyed_ms) = timed(&net, mainnet(&net, &tls, &keyed));
    let host = answered("the keyed request", answer);
    println!("live: keyed_request_ms={keyed_ms} host={host}");
    let (answer, onion_ms) = timed(&net, onion(&tor));
    let answer = answer.unwrap_or_else(|error| panic!("the onion request: {error}"));
    assert!(answer.starts_with("HTTP/1."), "the onion answered {answer}");
    println!("live: onion={ONION_HOST} onion_ms={onion_ms}");
    block_on(tor.close());
    runtime.shutdown();
    std::fs::remove_dir_all(root).expect("the live gate removes its directories");
}
