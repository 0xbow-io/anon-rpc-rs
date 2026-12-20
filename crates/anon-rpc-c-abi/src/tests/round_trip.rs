use std::{
    io::{BufRead as _, BufReader, Read as _, Write as _},
    net::{TcpListener, TcpStream},
    time::Instant,
};

use super::{
    ANON_RPC_BODY_NONE, ANON_RPC_BODY_STREAM, ANON_RPC_STATUS_OK, anon_rpc_body_free,
    anon_rpc_operation_free, anon_rpc_request_body_finish, anon_rpc_request_body_free,
    anon_rpc_request_body_write, anon_rpc_worker_free, direct_worker, empty, heap, read,
    start_fetch, thread, wait,
};

const ROUND_TRIPS: &str = "ANON_RPC_BENCH_ROUND_TRIPS";
const LANE: &str = "ANON_RPC_BENCH_LANE";
const WARM_UP: u32 = 50;
const RESPONSE: &[u8] = b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok";

fn keep_alive() -> u16 {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    thread::spawn(move || {
        for stream in listener.incoming() {
            let stream = stream.unwrap();
            thread::spawn(move || serve(stream));
        }
    });
    port
}

fn serve(stream: TcpStream) {
    let mut writer = stream.try_clone().unwrap();
    let mut reader = BufReader::new(stream);
    loop {
        let (mut chunked, mut length) = (false, 0);
        let mut line = String::new();
        loop {
            line.clear();
            if reader.read_line(&mut line).unwrap() == 0 {
                return;
            }
            let lower = line.to_ascii_lowercase();
            chunked |= lower.starts_with("transfer-encoding: chunked");
            if let Some(value) = lower.strip_prefix("content-length: ") {
                length = value.trim().parse().unwrap();
            }
            if line == "\r\n" {
                break;
            }
        }
        if chunked {
            let mut seen = Vec::new();
            while !seen.ends_with(b"0\r\n\r\n") {
                let mut byte = [0];
                reader.read_exact(&mut byte).unwrap();
                seen.push(byte[0]);
            }
        } else {
            reader.read_exact(&mut vec![0; length]).unwrap();
        }
        writer.write_all(RESPONSE).unwrap();
    }
}

fn plain(worker: u64, head: &str) {
    let (status, operation, _, error) = start_fetch(worker, head, ANON_RPC_BODY_NONE, &[]);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    let (status, response) = wait(operation);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{response}");
    drain(response["body"].as_u64().unwrap());
    anon_rpc_operation_free(operation);
}

fn streamed(worker: u64, head: &str) {
    let (status, operation, writer, error) = start_fetch(worker, head, ANON_RPC_BODY_STREAM, &[]);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
    let data = b"{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"eth_blockNumber\"}";
    let mut error = empty();
    let status =
        unsafe { anon_rpc_request_body_write(writer, data.as_ptr(), data.len(), &raw mut error) };
    assert_eq!(status, ANON_RPC_STATUS_OK);
    assert_eq!(anon_rpc_request_body_finish(writer), ANON_RPC_STATUS_OK);
    let (status, response) = wait(operation);
    assert_eq!(status, ANON_RPC_STATUS_OK, "{response}");
    drain(response["body"].as_u64().unwrap());
    anon_rpc_request_body_free(writer);
    anon_rpc_operation_free(operation);
}

fn drain(body: u64) {
    loop {
        let (status, bytes, error) = read(body);
        assert_eq!(status, ANON_RPC_STATUS_OK, "{error}");
        if bytes.is_empty() {
            break;
        }
    }
    anon_rpc_body_free(body);
}

#[test]
#[ignore = "a benchmark lane: run it alone with ANON_RPC_BENCH_ROUND_TRIPS and ANON_RPC_BENCH_LANE"]
fn round_trips() {
    let count: u32 = std::env::var(ROUND_TRIPS).map_or(1, |n| n.parse().unwrap());
    let lane = std::env::var(LANE).unwrap_or_else(|_| "plain".to_owned());
    let worker = direct_worker();
    let port = keep_alive();
    let get = format!(r#"{{"url":"http://127.0.0.1:{port}/"}}"#);
    let streamed_head = format!(r#"{{"method":"POST","url":"http://127.0.0.1:{port}/"}}"#);
    let trip = |worker| match lane.as_str() {
        "plain" => plain(worker, &get),
        "streamed" => streamed(worker, &streamed_head),
        other => panic!("unknown lane {other}"),
    };
    for _ in 0..WARM_UP {
        trip(worker);
    }
    let allocations = heap::allocations();
    let started = Instant::now();
    for _ in 0..count {
        trip(worker);
    }
    let elapsed = started.elapsed();
    let allocations = heap::allocations() - allocations;
    println!(
        "lane {lane} round_trips {count} allocations {allocations} nanos {}",
        elapsed.as_nanos()
    );
    anon_rpc_worker_free(worker);
}
