use std::future::{Future, poll_fn};
use std::path::PathBuf;
use std::pin::pin;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};

use anon_rpc_nox::pinned::PINNED;
use anon_rpc_nox::topology::ROLE_EXIT;
use anon_rpc_nox_native::{Config, Dirs, Event, Nox};
use poll_loop::{ByteStream, Net, NetError, Runtime, RuntimeConfig};
use tls_stream::TlsConfig;

const RPC_HOSTS: &[&str] = &["ethereum-rpc.publicnode.com", "eth.drpc.org"];
const RPC_PORT: u16 = 443;
const METHODS: [&str; 3] = ["eth_chainId", "eth_blockNumber", "eth_gasPrice"];
const RESPONSE_BYTES_MAX: usize = 64 * 1024;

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

fn complete(received: &[u8]) -> Option<usize> {
    let text = std::str::from_utf8(received).ok()?;
    let head_end = text.find("\r\n\r\n")? + 4;
    let length = text[..head_end].lines().find_map(|line| {
        let (name, value) = line.split_once(':')?;
        if name.eq_ignore_ascii_case("content-length") {
            value.trim().parse::<usize>().ok()
        } else {
            None
        }
    })?;
    (received.len() >= head_end + length).then_some(head_end + length)
}

async fn read_response(stream: &mut dyn ByteStream) -> Result<String, NetError> {
    let mut received = Vec::new();
    let mut buf = vec![0_u8; 16 * 1024];
    // Bound: the response is at most RESPONSE_BYTES_MAX.
    loop {
        if let Some(end) = complete(&received) {
            return Ok(String::from_utf8_lossy(&received[..end]).into_owned());
        }
        let read = poll_fn(|cx| stream.poll_read(cx, &mut buf)).await?;
        if read == 0 {
            return Err(NetError::Reset);
        }
        received.extend_from_slice(&buf[..read]);
        assert!(
            received.len() <= RESPONSE_BYTES_MAX,
            "the response is too long"
        );
    }
}

fn rpc_request(host: &str, method: &str) -> String {
    let body = format!(r#"{{"jsonrpc":"2.0","id":1,"method":"{method}","params":[]}}"#);
    format!(
        "POST / HTTP/1.1\r\nHost: {host}\r\nContent-Type: application/json\r\n\
         Content-Length: {}\r\n\r\n{body}",
        body.len()
    )
}

async fn calls(
    net: &Arc<dyn Net>,
    tls: &Arc<TlsConfig>,
    nox: &Nox,
    host: &str,
) -> Result<Vec<String>, String> {
    let stream = nox
        .connect(host, RPC_PORT)
        .await
        .map_err(|failure| format!("connect: {failure}"))?;
    let mut tls_stream = tls_stream::connect(tls, host, stream, net)
        .await
        .map_err(|error| format!("TLS: {error:?}"))?;
    let mut answers = Vec::new();
    for method in METHODS {
        let started = net.now_ms();
        write_all(&mut tls_stream, rpc_request(host, method).as_bytes())
            .await
            .map_err(|error| format!("{method} write: {error:?}"))?;
        let response = read_response(&mut tls_stream)
            .await
            .map_err(|error| format!("{method} read: {error:?}"))?;
        let body = response
            .split("\r\n\r\n")
            .nth(1)
            .unwrap_or_default()
            .trim()
            .to_owned();
        if !response.starts_with("HTTP/1.1 200") || !body.contains("\"result\":\"0x") {
            let status = response.lines().next().unwrap_or_default();
            return Err(format!("{method}: {status}"));
        }
        answers.push(format!("{method} {}ms {body}", net.now_ms() - started));
    }
    Ok(answers)
}

fn temp_dirs(net: &dyn Net) -> (PathBuf, Dirs) {
    let mut nonce = [0_u8; 8];
    net.fill_entropy(&mut nonce).expect("entropy");
    let root = std::env::temp_dir().join(format!(
        "anon-rpc-nox-native-live-{:016x}",
        u64::from_le_bytes(nonce)
    ));
    let dirs = Dirs::under(&root.join("data"), &root.join("cache"));
    (root, dirs)
}

fn boot(net: &Arc<dyn Net>, nox: &Nox) {
    let mut events = nox.events();
    let mut boot = nox.bootstrap();
    let started = net.now_ms();
    let booted = block_on(poll_fn(|cx| {
        // Bound: the event queue holds at most EVENTS_QUEUE_MAX events.
        while let Poll::Ready(Some(event)) = events.poll_next(cx) {
            if let Event::Directory { .. } = event {
                println!("live event: {event:?}");
            }
        }
        boot.as_mut().poll(cx)
    }));
    booted.expect("the bootstrap");
    println!("live: ready_ms={}", net.now_ms() - started);
}

#[test]
#[ignore = "the live gate: it reaches the Nox demo network"]
fn live_gate() {
    let runtime = Runtime::start(RuntimeConfig {
        name: "anon-rpc-nox-native-live".to_owned(),
    })
    .expect("the loop starts");
    let net: Arc<dyn Net> = Arc::new(runtime.clone());
    let tls = TlsConfig::mozilla().expect("the Mozilla roots");
    let mut failures = Vec::new();
    for exit in PINNED
        .members
        .iter()
        .filter(|member| member.role == ROLE_EXIT)
    {
        let (root, dirs) = temp_dirs(&*net);
        let config = Config {
            only_exit: Some(exit.address),
            ..Config::default()
        };
        let nox = Nox::start(Arc::clone(&net), Arc::clone(&tls), config, dirs)
            .expect("the driver starts");
        boot(&net, &nox);
        let started = net.now_ms();
        let mut answer = Err(String::new());
        for host in RPC_HOSTS {
            answer = block_on(calls(&net, &tls, &nox, host));
            if answer.is_ok() {
                break;
            }
        }
        let total_ms = net.now_ms() - started;
        match answer {
            Ok(lines) => println!(
                "live: exit={} total_ms={total_ms} {lines:?}",
                exit.ingress_url
            ),
            Err(error) => failures.push(format!("{}: {error}", exit.ingress_url)),
        }
        block_on(nox.close());
        let _ = std::fs::remove_dir_all(root);
    }
    assert!(failures.is_empty(), "live: {failures:?}");
}
