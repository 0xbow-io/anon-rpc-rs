use std::net::SocketAddr;
use std::time::{Duration, Instant};

use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::TcpStream;
use tokio::runtime::{Builder, Runtime};

use crate::{
    CHUNK_BYTES, IDLE, MESSAGE_BYTES, SPAWN_ROUNDS, SPAWN_TASKS, Scenario, TIMER_ROUNDS,
    TIMER_TASKS,
};

async fn connect(connections: u32, address: SocketAddr) -> Vec<TcpStream> {
    let mut streams = Vec::new();
    for _ in 0..connections {
        let stream = TcpStream::connect(address).await.expect("connects");
        stream.set_nodelay(true).expect("no delay");
        streams.push(stream);
    }
    streams
}

async fn round_trips(mut stream: TcpStream, count: u32) {
    let message = vec![7_u8; MESSAGE_BYTES];
    let mut buffer = vec![0_u8; MESSAGE_BYTES];
    for _ in 0..count {
        stream.write_all(&message).await.expect("writes");
        stream.read_exact(&mut buffer).await.expect("reads");
    }
}

async fn bulk(stream: TcpStream, bytes: u64) {
    let (mut reader, mut writer) = stream.into_split();
    let message = vec![9_u8; CHUNK_BYTES];
    let write = async move {
        let mut sent = 0;
        while sent < bytes {
            let size = usize::try_from((bytes - sent).min(CHUNK_BYTES as u64)).expect("a chunk");
            sent += writer.write(&message[..size]).await.expect("writes") as u64;
        }
    };
    let read = async move {
        let mut buffer = vec![0_u8; CHUNK_BYTES];
        let mut received = 0;
        while received < bytes {
            let read = reader.read(&mut buffer).await.expect("reads");
            assert!(read > 0, "the echo closed");
            received += read as u64;
        }
    };
    tokio::join!(write, read);
}

fn runtime() -> Runtime {
    Builder::new_current_thread()
        .enable_all()
        .build()
        .expect("a current-thread runtime")
}

pub(crate) fn run(scenario: Scenario, address: SocketAddr) -> String {
    if let Scenario::Hop { round_trips } = scenario {
        return hop(round_trips);
    }
    let runtime = runtime();
    runtime.block_on(async {
        match scenario {
            Scenario::Latency {
                connections,
                round_trips: count,
            } => {
                let streams = connect(connections, address).await;
                let start = Instant::now();
                let tasks: Vec<_> = streams
                    .into_iter()
                    .map(|stream| tokio::spawn(round_trips(stream, count)))
                    .collect();
                for task in tasks {
                    task.await.expect("a task");
                }
                let elapsed = start.elapsed().as_secs_f64();
                let each_us = elapsed * 1e6 / f64::from(connections * count);
                format!("{elapsed:.6} wall s, {each_us:.2} us per round trip")
            }
            Scenario::Throughput { connections, bytes } => {
                let streams = connect(connections, address).await;
                let start = Instant::now();
                let tasks: Vec<_> = streams
                    .into_iter()
                    .map(|stream| tokio::spawn(bulk(stream, bytes)))
                    .collect();
                for task in tasks {
                    task.await.expect("a task");
                }
                let elapsed = start.elapsed().as_secs_f64();
                let mib =
                    f64::from(u32::try_from(bytes >> 20).expect("small")) * f64::from(connections);
                format!("{elapsed:.6} wall s, {:.0} MiB/s each way", mib / elapsed)
            }
            Scenario::Hop { .. } => unreachable!("runs on its own thread"),
            Scenario::Spawn => spawn().await,
            Scenario::Connect { count } => connects(count, address).await,
            Scenario::Timers => timers().await,
            Scenario::Idle => idle(address).await,
        }
    })
}

async fn timers() -> String {
    let start = Instant::now();
    for _ in 0..TIMER_ROUNDS {
        let base = tokio::time::Instant::now();
        let (done, mut finished) = channel::mpsc::channel(TIMER_TASKS);
        for index in 0..TIMER_TASKS {
            let deadline = base + Duration::from_millis(1 + u64::from(index % 8));
            let mut done = done.clone();
            tokio::spawn(async move {
                tokio::time::sleep_until(deadline).await;
                done.send(()).await.expect("the round waits");
            });
        }
        for _ in 0..TIMER_TASKS {
            finished.recv().await.expect("a timer reports");
        }
    }
    let elapsed = start.elapsed().as_secs_f64();
    format!("{elapsed:.6} wall s for {TIMER_ROUNDS} rounds of {TIMER_TASKS} timers")
}

async fn idle(address: SocketAddr) -> String {
    let mut streams = connect(1, address).await;
    let mut stream = streams.pop().expect("a stream");
    tokio::spawn(async move {
        let mut buffer = [0_u8; 1];
        let _read = stream.read(&mut buffer).await;
    });
    tokio::spawn(tokio::time::sleep(Duration::from_secs(3600)));
    tokio::time::sleep(IDLE).await;
    format!(
        "{:.6} wall s idle, {} threads",
        IDLE.as_secs_f64(),
        crate::thread_count()
    )
}

fn hop(round_trips: u32) -> String {
    let (mut ask, mut asked) = channel::mpsc::channel::<u32>(1);
    let (mut answer, mut answered) = channel::mpsc::channel::<u32>(1);
    let server = std::thread::spawn(move || {
        runtime().block_on(async move {
            let task = tokio::spawn(async move {
                while let Some(value) = asked.recv().await {
                    if answer.send(value + 1).await.is_err() {
                        return;
                    }
                }
            });
            task.await.expect("the task ends");
        });
    });
    let start = Instant::now();
    crate::ours::block_on(async {
        for value in 0..round_trips {
            ask.send(value).await.expect("the loop task lives");
            assert_eq!(answered.recv().await, Some(value + 1));
        }
    });
    let elapsed = start.elapsed().as_secs_f64();
    drop(ask);
    server.join().expect("the server ends");
    let each_us = elapsed * 1e6 / f64::from(round_trips);
    format!("{elapsed:.6} wall s, {each_us:.2} us per hop")
}

async fn spawn() -> String {
    let start = Instant::now();
    for _ in 0..SPAWN_ROUNDS {
        let (done, mut finished) = channel::mpsc::channel(SPAWN_TASKS);
        for _ in 0..SPAWN_TASKS {
            let mut done = done.clone();
            tokio::spawn(async move {
                crate::ours::YieldOnce(false).await;
                done.send(()).await.expect("the round waits");
            });
        }
        for _ in 0..SPAWN_TASKS {
            finished.recv().await.expect("a task reports");
        }
    }
    let elapsed = start.elapsed().as_secs_f64();
    format!("{elapsed:.6} wall s for {SPAWN_ROUNDS} rounds of {SPAWN_TASKS} tasks")
}

async fn connects(count: u32, address: SocketAddr) -> String {
    let start = Instant::now();
    for _ in 0..count {
        let stream = TcpStream::connect(address).await.expect("connects");
        stream.set_nodelay(true).expect("no delay");
        drop(stream);
    }
    let elapsed = start.elapsed().as_secs_f64();
    let each_us = elapsed * 1e6 / f64::from(count);
    format!("{elapsed:.6} wall s, {each_us:.2} us per connect")
}
