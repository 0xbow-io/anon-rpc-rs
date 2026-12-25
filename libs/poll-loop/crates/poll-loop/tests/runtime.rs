#![expect(
    clippy::disallowed_methods,
    reason = "the checks drive the real loop from threads of their own and run loopback peers on threads"
)]

mod support;

use std::future::{Future, poll_fn};
use std::io::{Read, Write};
use std::net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream};
use std::path::PathBuf;
use std::pin::pin;
use std::sync::Arc;
use std::sync::mpsc::{Receiver, channel as std_channel};
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};
use std::time::Duration;

use poll_loop::{
    Bound, ByteStream, HELPERS_MAX, Net, NetError, Runtime, RuntimeConfig, SOCKETS_MAX,
    STORED_BYTES_MAX, TASKS_MAX, TIMERS_MAX,
};
use support::{exchange, write_all};

struct Parker(Thread);

impl Wake for Parker {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.0.unpark();
    }
}

const ROUNDS: u8 = 8;
const WATCHDOG_S: u64 = 30;

fn block_on<F: Future>(future: F) -> F::Output {
    let mut future = pin!(future);
    let waker = Waker::from(Arc::new(Parker(thread::current())));
    let mut context = Context::from_waker(&waker);
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut context) {
            return output;
        }
        thread::park();
    }
}

fn noop_context() -> Context<'static> {
    Context::from_waker(Waker::noop())
}

async fn read_exact(stream: &mut dyn ByteStream, length: usize) -> Result<Vec<u8>, NetError> {
    let mut out = vec![0_u8; length];
    let mut filled = 0;
    while filled < length {
        let read = poll_fn(|context| stream.poll_read(context, &mut out[filled..])).await?;
        if read == 0 {
            return Err(NetError::Reset);
        }
        filled += read;
    }
    Ok(out)
}

fn pattern(length: usize, seed: u64) -> Vec<u8> {
    let mut state = seed;
    (0..length)
        .map(|_| {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            state.to_be_bytes()[0]
        })
        .collect()
}

fn runtime(name: &str) -> Runtime {
    runtime_in(name, None)
}

fn runtime_in(name: &str, storage_dir: Option<PathBuf>) -> Runtime {
    Runtime::start(RuntimeConfig {
        name: name.to_owned(),
        storage_dir,
    })
    .expect("the loop starts")
}

fn echo_server() -> SocketAddr {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).expect("a loopback listener");
    let address = listener.local_addr().expect("its address");
    thread::spawn(move || {
        for accepted in listener.incoming() {
            let Ok(mut peer) = accepted else {
                return;
            };
            thread::spawn(move || {
                let mut buffer = [0_u8; 16 * 1024];
                while let Ok(read @ 1..) = peer.read(&mut buffer) {
                    if peer.write_all(&buffer[..read]).is_err() {
                        return;
                    }
                }
            });
        }
    });
    address
}

fn holding_server() -> (SocketAddr, Receiver<TcpStream>) {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).expect("a loopback listener");
    let address = listener.local_addr().expect("its address");
    let (accepted, peers) = std_channel();
    thread::spawn(move || {
        for peer in listener.incoming().flatten() {
            if accepted.send(peer).is_err() {
                return;
            }
        }
    });
    (address, peers)
}

#[test]
fn a_caller_thread_writes_and_reads_both_ways() {
    let net = runtime("both-ways");
    let address = echo_server();
    let mut stream = block_on(net.connect(address)).expect("connects");
    block_on(write_all(&mut *stream, b"hello")).expect("writes");
    assert_eq!(
        block_on(read_exact(&mut *stream, 5)).expect("reads"),
        b"hello"
    );
    let sent = pattern(4 << 20, 7);
    let received = block_on(exchange(&mut *stream, &sent)).expect("exchanges");
    assert_eq!(received, sent, "the echo returns every byte in order");
    block_on(poll_fn(|context| stream.poll_close(context))).expect("closes");
    let mut rest = [0_u8; 1];
    let read = block_on(poll_fn(|context| stream.poll_read(context, &mut rest)));
    assert_eq!(read, Ok(0), "the peer closes after our close");
}

#[test]
fn a_peer_writes_first_and_closes() {
    let net = runtime("peer-first");
    let (address, peers) = holding_server();
    let mut stream = block_on(net.connect(address)).expect("connects");
    let mut peer = peers.recv().expect("the peer accepts");
    let reader =
        thread::spawn(move || block_on(read_exact(&mut *stream, 3)).map(|bytes| (bytes, stream)));
    peer.write_all(b"abc").expect("the peer writes");
    let (bytes, mut stream) = reader.join().expect("the reader").expect("reads");
    assert_eq!(bytes, b"abc");
    drop(peer);
    let mut rest = [0_u8; 4];
    let read = block_on(poll_fn(|context| stream.poll_read(context, &mut rest)));
    assert_eq!(read, Ok(0));
}

#[test]
fn a_short_read_before_a_queued_close_still_reads_the_close() {
    let net = runtime("short-then-close");
    let (address, peers) = holding_server();
    let mut stream = block_on(net.connect(address)).expect("connects");
    let mut peer = peers.recv().expect("the peer accepts");
    peer.write_all(b"abc").expect("the peer writes");
    drop(peer);
    thread::sleep(Duration::from_millis(50));
    let (done, finished) = std_channel();
    thread::spawn(move || {
        let mut room = [0_u8; 64];
        let first = block_on(poll_fn(|context| stream.poll_read(context, &mut room)));
        let second = block_on(poll_fn(|context| stream.poll_read(context, &mut room)));
        done.send((first, second)).ok();
    });
    let reads = finished
        .recv_timeout(Duration::from_secs(WATCHDOG_S))
        .expect("the close arrives after the short read");
    assert_eq!(reads, (Ok(3), Ok(0)));
}

#[test]
fn tasks_on_the_loop_echo_and_report_back() {
    let net = runtime("loop-tasks");
    let address = echo_server();
    let (answer, answered) = channel::oneshot::channel();
    let task_net = net.clone();
    net.spawn(Box::pin(async move {
        let result = async {
            let mut stream = task_net.connect(address).await?;
            exchange(&mut *stream, &pattern(1 << 20, 3)).await
        }
        .await;
        drop(answer.send(result));
    }))
    .expect("spawns");
    let received = block_on(answered)
        .expect("the task answers")
        .expect("echoes");
    assert_eq!(received, pattern(1 << 20, 3));
}

#[test]
fn sockets_stop_at_their_bound_and_come_back() {
    let net = runtime("sockets");
    let (address, peers) = holding_server();
    let mut streams = Vec::new();
    for _ in 0..SOCKETS_MAX {
        streams.push(block_on(net.connect(address)).expect("connects under the bound"));
    }
    let held: Vec<TcpStream> = (0..SOCKETS_MAX)
        .map(|_| peers.recv().expect("accepted"))
        .collect();
    let refused = block_on(net.connect(address));
    assert_eq!(refused.err(), Some(NetError::Full(Bound::Sockets)));
    let mut handles = Vec::new();
    for (index, mut stream) in streams.into_iter().enumerate().take(64) {
        handles.push(thread::spawn(move || {
            let mut out = [0_u8; 1];
            block_on(poll_fn(|context| stream.poll_read(context, &mut out)))
                .map(|read| (index, read, out[0]))
        }));
    }
    for (index, mut peer) in held.iter().enumerate().take(64) {
        peer.write_all(&[u8::try_from(index).expect("small")])
            .expect("the peer writes");
    }
    for handle in handles {
        let (index, read, byte) = handle.join().expect("a reader").expect("reads");
        assert_eq!((read, usize::from(byte)), (1, index));
    }
    let again = block_on(net.connect(address));
    assert!(again.is_ok(), "a dropped stream gives its slot back");
    drop(held);
}

#[test]
fn timers_fire_in_deadline_order_and_never_early() {
    let net = runtime("timers");
    let start_ms = net.now_ms();
    let (sender, mut fired) = channel::mpsc::channel(8);
    for offset_ms in [30_u64, 10, 20] {
        let task_net = net.clone();
        let mut sender = sender.clone();
        net.spawn(Box::pin(async move {
            let deadline_ms = start_ms + offset_ms;
            task_net.sleep_until_ms(deadline_ms).await.expect("sleeps");
            assert!(
                task_net.now_ms() >= deadline_ms,
                "a timer never fires early"
            );
            sender.send(offset_ms).await.expect("the test listens");
        }))
        .expect("spawns");
    }
    drop(sender);
    let order: Vec<u64> = block_on(async {
        let mut order = Vec::new();
        while let Some(offset_ms) = fired.recv().await {
            order.push(offset_ms);
        }
        order
    });
    assert_eq!(order, [10, 20, 30]);
    let deadline_ms = net.now_ms() + 15;
    block_on(net.sleep_until_ms(deadline_ms)).expect("sleeps on the caller's thread");
    assert!(net.now_ms() >= deadline_ms);
}

#[test]
fn a_sleep_past_its_deadline_is_ready_while_the_loop_waits() {
    let net = runtime("past-deadline");
    let start_ms = net.now_ms();
    block_on(net.sleep_until_ms(start_ms + 10)).expect("sleeps");
    thread::sleep(Duration::from_millis(120));
    let mut late = net.sleep_until_ms(start_ms + 100);
    assert!(
        matches!(late.as_mut().poll(&mut noop_context()), Poll::Ready(Ok(()))),
        "a sleep whose deadline has passed waits for the loop to wake"
    );
}

#[test]
fn timers_stop_at_their_bound() {
    let net = runtime("timer-bound");
    let far_ms = net.now_ms() + 3_600_000;
    let mut context = noop_context();
    let mut sleeps: Vec<_> = (0..TIMERS_MAX)
        .map(|_| net.sleep_until_ms(far_ms))
        .collect();
    for sleep in &mut sleeps {
        assert!(sleep.as_mut().poll(&mut context).is_pending());
    }
    let mut past = net.sleep_until_ms(far_ms);
    assert_eq!(
        past.as_mut().poll(&mut context),
        Poll::Ready(Err(NetError::Full(Bound::Timers)))
    );
    drop(sleeps.pop());
    let mut freed = net.sleep_until_ms(far_ms);
    assert!(freed.as_mut().poll(&mut context).is_pending());
}

const HEAVY_TASKS: u32 = 64;
const HEAVY_STEPS: u32 = 4;

#[test]
fn heavy_steps_on_the_loop_all_finish_and_a_caller_takes_one_at_once() {
    let net = runtime("heavy-steps");
    let (done, finishes) = std_channel();
    for _ in 0..HEAVY_TASKS {
        let (task_net, done) = (net.clone(), done.clone());
        net.spawn(Box::pin(async move {
            for _ in 0..HEAVY_STEPS {
                poll_fn(|context| task_net.poll_heavy(context)).await;
            }
            done.send(()).expect("the test waits");
        }))
        .expect("spawns");
    }
    for _ in 0..HEAVY_TASKS {
        finishes
            .recv_timeout(Duration::from_secs(WATCHDOG_S))
            .expect("every heavy task finishes");
    }
    assert!(net.poll_heavy(&mut noop_context()).is_ready());
    net.shutdown();
}

#[test]
fn tasks_stop_at_their_bound() {
    let net = runtime("task-bound");
    for _ in 0..TASKS_MAX {
        net.spawn(Box::pin(std::future::pending()))
            .expect("spawns under the bound");
    }
    assert_eq!(
        net.spawn(Box::pin(async {})),
        Err(NetError::Full(Bound::Tasks))
    );
    net.shutdown();
}

#[test]
fn shutdown_fails_pending_io_on_other_threads() {
    let net = runtime("shutdown");
    let (address, peers) = holding_server();
    let mut stream = block_on(net.connect(address)).expect("connects");
    let _peer = peers.recv().expect("accepted");
    let (started, reading) = std_channel();
    let reader = thread::spawn(move || {
        let mut out = [0_u8; 8];
        block_on(poll_fn(|context| {
            let polled = stream.poll_read(context, &mut out);
            started.send(()).ok();
            polled
        }))
    });
    let sleeper_net = net.clone();
    let far_ms = net.now_ms() + 3_600_000;
    let sleeper = thread::spawn(move || block_on(sleeper_net.sleep_until_ms(far_ms)));
    reading.recv().expect("the read is pending");
    let mut task_sleep = net.sleep_until_ms(far_ms);
    assert!(task_sleep.as_mut().poll(&mut noop_context()).is_pending());
    net.shutdown();
    assert_eq!(reader.join().expect("the reader"), Err(NetError::Shutdown));
    assert_eq!(
        sleeper.join().expect("the sleeper"),
        Err(NetError::Shutdown)
    );
    assert_eq!(
        task_sleep.as_mut().poll(&mut noop_context()),
        Poll::Ready(Err(NetError::Shutdown))
    );
    assert_eq!(net.spawn(Box::pin(async {})), Err(NetError::Shutdown));
    assert_eq!(
        block_on(net.connect(address)).err(),
        Some(NetError::Shutdown)
    );
}

#[test]
fn localhost_resolves_to_a_loopback_address() {
    let net = runtime("resolve");
    let addresses = block_on(net.resolve("localhost", 443)).expect("resolves");
    assert!(addresses.iter().all(|address| address.port() == 443));
    assert!(addresses.iter().any(|address| address.ip().is_loopback()));
    let unknown = block_on(net.resolve("no-such-host.invalid", 443));
    assert_eq!(unknown, Err(NetError::Resolve));
}

#[test]
fn lookups_past_the_helper_bound_all_answer() {
    let net = runtime("helper-waiters");
    let (answered, answers) = std_channel();
    let lookups = 4 * HELPERS_MAX;
    for _ in 0..lookups {
        let (task_net, answered) = (net.clone(), answered.clone());
        net.spawn(Box::pin(async move {
            drop(answered.send(task_net.resolve("localhost", 443).await));
        }))
        .expect("spawns");
    }
    for count in 0..lookups {
        let answer = answers
            .recv_timeout(Duration::from_secs(WATCHDOG_S))
            .unwrap_or_else(|_| panic!("{count} of {lookups} lookups answered"));
        assert!(answer.is_ok(), "a lookup that waited for a helper resolves");
    }
}

#[test]
fn storage_round_trips_and_refuses_paths() {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("poll-loop-storage-{}", std::process::id()));
    drop(std::fs::remove_dir_all(&dir));
    let net = runtime_in("storage", Some(dir.clone()));
    assert_eq!(block_on(net.load("guards")), Ok(None));
    block_on(net.store("guards", b"first".to_vec())).expect("stores");
    block_on(net.store("guards", b"second".to_vec())).expect("replaces");
    assert_eq!(block_on(net.load("guards")), Ok(Some(b"second".to_vec())));
    let refused = NetError::Storage(std::io::ErrorKind::InvalidInput);
    for key in ["", "../guards", "a/b", "a\\b", ".hidden", "a..b", "nul\0"] {
        assert_eq!(
            block_on(net.load(key)),
            Err(refused.clone()),
            "load {key:?}"
        );
        assert_eq!(
            block_on(net.store(key, Vec::new())),
            Err(refused.clone()),
            "store {key:?}"
        );
    }
    let large = vec![0_u8; usize::try_from(STORED_BYTES_MAX).expect("fits") + 1];
    assert_eq!(
        block_on(net.store("large", large)),
        Err(NetError::Full(Bound::StoredBytes))
    );
    let names: Vec<_> = std::fs::read_dir(&dir)
        .expect("the directory")
        .map(|entry| entry.expect("an entry").file_name())
        .collect();
    assert_eq!(names, ["guards"], "no staging file is left behind");
    drop(std::fs::remove_dir_all(&dir));
    let memoryless = runtime("no-storage");
    block_on(memoryless.store("guards", b"x".to_vec())).expect("drops the bytes");
    assert_eq!(block_on(memoryless.load("guards")), Ok(None));
}

#[test]
fn entropy_fills_differ() {
    let net = runtime("entropy");
    let (mut first, mut second) = ([0_u8; 32], [0_u8; 32]);
    net.fill_entropy(&mut first).expect("fills");
    net.fill_entropy(&mut second).expect("fills");
    assert_ne!(first, second);
    assert!(net.unix_time_s() > 1_700_000_000);
}

#[test]
fn a_refused_connect_is_typed() {
    let net = runtime("refused");
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).expect("a loopback listener");
    let address = listener.local_addr().expect("its address");
    drop(listener);
    assert_eq!(
        block_on(net.connect(address)).err(),
        Some(NetError::Refused)
    );
}

#[test]
fn a_pending_sleep_wakes_a_task_driven_from_another_executor() {
    let net = runtime("foreign");
    let deadline_ms = net.now_ms() + 5;
    let sleeper = net.clone();
    let waiter = thread::spawn(move || {
        let mut sleep = pin!(sleeper.sleep_until_ms(deadline_ms));
        block_on(poll_fn(|context| sleep.as_mut().poll(context)))
    });
    assert_eq!(waiter.join().expect("the waiter"), Ok(()));
}

#[test]
fn a_sleep_and_a_stream_wake_the_owner_they_move_to() {
    let net = runtime("moved");
    let (address, peers) = holding_server();
    let mut stream = block_on(net.connect(address)).expect("connects");
    let mut peer = peers.recv().expect("accepted");
    let mut out = [0_u8; 4];
    assert!(stream.poll_read(&mut noop_context(), &mut out).is_pending());
    let mut sleep = net.sleep_until_ms(net.now_ms() + 20);
    assert!(sleep.as_mut().poll(&mut noop_context()).is_pending());
    let (answer, answered) = channel::oneshot::channel();
    net.spawn(Box::pin(async move {
        let slept = sleep.await;
        let mut out = [0_u8; 4];
        let read = poll_fn(|context| stream.poll_read(context, &mut out)).await;
        answer.send((slept, read, out)).ok();
    }))
    .expect("spawns");
    peer.write_all(b"ping").expect("the peer writes");
    let (slept, read, out) = block_on(answered).expect("the task answers");
    assert_eq!(slept, Ok(()));
    assert_eq!(read, Ok(4));
    assert_eq!(&out, b"ping");
}

#[test]
fn an_idle_loop_wakes_for_every_registration_from_another_thread() {
    let net = runtime("idle-wakes");
    let (address, peers) = holding_server();
    let mut stream = block_on(net.connect(address)).expect("connects");
    let mut peer = peers.recv().expect("accepted");
    let (done, finished) = std_channel();
    let driver = net.clone();
    thread::spawn(move || {
        for round in 0..ROUNDS {
            let deadline_ms = driver.now_ms() + 2;
            let slept = block_on(driver.sleep_until_ms(deadline_ms));
            peer.write_all(&[round]).expect("the peer writes");
            let mut out = [0_u8; 1];
            let read = block_on(poll_fn(|context| stream.poll_read(context, &mut out)));
            if done.send((slept, read, out[0])).is_err() {
                return;
            }
        }
    });
    for round in 0..ROUNDS {
        let answer = finished.recv_timeout(Duration::from_secs(WATCHDOG_S));
        assert_eq!(answer, Ok((Ok(()), Ok(1), round)), "round {round}");
    }
}

#[test]
#[cfg(any(target_vendor = "apple", target_os = "linux", target_os = "android"))]
fn a_driver_takes_its_callers_readiness_both_ways() {
    let net = runtime("driver-both-ways");
    let address = echo_server();
    let mut driver = net.driver().expect("a driver on this thread");
    assert!(net.driver().is_err(), "a thread holds one driver");
    let mut stream = driver.block_on(net.connect(address)).expect("connects");
    let sent = pattern(4 << 20, 11);
    let received = driver
        .block_on(exchange(&mut *stream, &sent))
        .expect("exchanges");
    assert_eq!(received, sent, "the echo returns every byte in order");
    for round in 0..64_u64 {
        let small = pattern(97, round);
        let echoed = driver
            .block_on(exchange(&mut *stream, &small))
            .expect("echoes");
        assert_eq!(echoed, small);
    }
}

#[test]
#[cfg(any(target_vendor = "apple", target_os = "linux", target_os = "android"))]
fn a_stream_moves_between_drivers_and_the_loop_mid_exchange() {
    let net = runtime("driver-moves");
    let address = echo_server();
    let mut stream = block_on(net.connect(address)).expect("connects");
    for round in 0..24_u64 {
        let sent = pattern(64 << 10, round);
        let (moved, received) = thread::scope(|scope| {
            scope
                .spawn(|| {
                    let mut driver = net.driver().expect("a driver on this thread");
                    let mut half = vec![0_u8; sent.len() / 2];
                    driver
                        .block_on(write_all(&mut *stream, &sent))
                        .expect("writes");
                    let read = driver
                        .block_on(read_exact(&mut *stream, half.len()))
                        .expect("reads half");
                    half.copy_from_slice(&read);
                    drop(driver);
                    (stream, half)
                })
                .join()
                .expect("the driver thread")
        });
        stream = moved;
        let rest = block_on(read_exact(&mut *stream, sent.len() - received.len()))
            .expect("reads the rest");
        assert_eq!(
            [received, rest].concat(),
            sent,
            "no byte is lost as the stream moves"
        );
    }
}

#[test]
#[cfg(any(target_vendor = "apple", target_os = "linux", target_os = "android"))]
fn a_driver_that_stops_turning_hands_its_callers_back() {
    let net = runtime("driver-stops");
    let (address, accepted) = holding_server();
    let mut stream = block_on(net.connect(address)).expect("connects");
    let mut peer = accepted.recv().expect("the peer");
    let mut driver = net.driver().expect("a driver on this thread");
    let mut buf = [0_u8; 4];
    let pending = driver.block_on(poll_fn(|context| {
        Poll::Ready(stream.poll_read(context, &mut buf).is_pending())
    }));
    assert!(pending, "nothing to read yet");
    drop(driver);
    peer.write_all(b"late").expect("the peer writes");
    let read = block_on(read_exact(&mut *stream, 4)).expect("another caller reads");
    assert_eq!(read, b"late");
}

#[test]
#[cfg(any(target_vendor = "apple", target_os = "linux", target_os = "android"))]
fn two_drivers_race_for_one_streams_edges() {
    let net = runtime("drivers-race");
    let address = echo_server();
    let stream = block_on(net.connect(address)).expect("connects");
    let (hand_a, take_a) = std::sync::mpsc::channel::<Box<dyn ByteStream>>();
    let (hand_b, take_b) = std::sync::mpsc::channel::<Box<dyn ByteStream>>();
    hand_a.send(stream).expect("starts");
    let rounds = 200_u64;
    thread::scope(|scope| {
        let ends = [(take_a, hand_b.clone()), (take_b, hand_a.clone())];
        for (index, (take, hand)) in ends.into_iter().enumerate() {
            let net = &net;
            scope.spawn(move || {
                let mut driver = net.driver().expect("a driver on this thread");
                for round in 0..rounds / 2 {
                    let Ok(mut stream) = take.recv() else { return };
                    let sent = pattern(
                        1 + usize::try_from(round).unwrap_or(0) * 31,
                        round * 2 + index as u64,
                    );
                    let echoed = driver
                        .block_on(exchange(&mut *stream, &sent))
                        .expect("echoes");
                    assert_eq!(echoed, sent);
                    if hand.send(stream).is_err() {
                        return;
                    }
                }
            });
        }
        drop((hand_a, hand_b));
    });
}
