use std::future::{Future, poll_fn};
use std::net::SocketAddr;
use std::pin::{Pin, pin};
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};
use std::time::Instant;

use poll_loop::{BoxFuture, ByteStream, Net, Runtime, RuntimeConfig, Sleep};

use crate::{
    CHUNK_BYTES, IDLE, MESSAGE_BYTES, SPAWN_ROUNDS, SPAWN_TASKS, Scenario, TIMER_ROUNDS,
    TIMER_TASKS,
};

struct Parker(Thread);

impl Wake for Parker {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.0.unpark();
    }
}

pub(crate) fn block_on<F: Future>(future: F) -> F::Output {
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

pub(crate) struct Echoer {
    stream: Box<dyn ByteStream>,
    message: Vec<u8>,
    buffer: Vec<u8>,
    written: usize,
    read: usize,
    left: u64,
    total: u64,
    chunked: bool,
}

impl Echoer {
    fn round_trips(stream: Box<dyn ByteStream>, round_trips: u32) -> Self {
        Self {
            stream,
            message: vec![7; MESSAGE_BYTES],
            buffer: vec![0; MESSAGE_BYTES],
            written: 0,
            read: 0,
            left: u64::from(round_trips),
            total: 0,
            chunked: false,
        }
    }

    fn bulk(stream: Box<dyn ByteStream>, bytes: u64) -> Self {
        Self {
            stream,
            message: vec![9; CHUNK_BYTES],
            buffer: vec![0; CHUNK_BYTES],
            written: 0,
            read: 0,
            left: bytes,
            total: bytes,
            chunked: true,
        }
    }

    fn poll(&mut self, context: &mut Context<'_>) -> Poll<()> {
        if self.chunked {
            self.poll_bulk(context)
        } else {
            self.poll_round_trips(context)
        }
    }

    fn poll_round_trips(&mut self, context: &mut Context<'_>) -> Poll<()> {
        loop {
            if self.left == 0 {
                return Poll::Ready(());
            }
            if self.written < MESSAGE_BYTES {
                match self
                    .stream
                    .poll_write(context, &self.message[self.written..])
                {
                    Poll::Ready(Ok(written)) => self.written += written,
                    Poll::Ready(Err(error)) => panic!("write: {error}"),
                    Poll::Pending => return Poll::Pending,
                }
                continue;
            }
            match self
                .stream
                .poll_read(context, &mut self.buffer[self.read..])
            {
                Poll::Ready(Ok(0)) => panic!("the echo closed"),
                Poll::Ready(Ok(read)) => self.read += read,
                Poll::Ready(Err(error)) => panic!("read: {error}"),
                Poll::Pending => return Poll::Pending,
            }
            if self.read == MESSAGE_BYTES {
                self.left -= 1;
                self.written = 0;
                self.read = 0;
            }
        }
    }

    fn poll_bulk(&mut self, context: &mut Context<'_>) -> Poll<()> {
        let mut sent = self.total - self.left;
        while sent < self.total {
            let size =
                usize::try_from((self.total - sent).min(CHUNK_BYTES as u64)).expect("a chunk");
            match self.stream.poll_write(context, &self.message[..size]) {
                Poll::Ready(Ok(written)) => sent += written as u64,
                Poll::Ready(Err(error)) => panic!("write: {error}"),
                Poll::Pending => break,
            }
        }
        self.left = self.total - sent;
        loop {
            if self.written as u64 == self.total {
                return Poll::Ready(());
            }
            match self.stream.poll_read(context, &mut self.buffer) {
                Poll::Ready(Ok(0)) => panic!("the echo closed"),
                Poll::Ready(Ok(read)) => self.written += read,
                Poll::Ready(Err(error)) => panic!("read: {error}"),
                Poll::Pending => return Poll::Pending,
            }
        }
    }
}

fn drive(net: &Runtime, mut echoers: Vec<Echoer>, caller: bool) {
    if caller {
        block_on(poll_fn(|context| {
            let mut pending = false;
            for echoer in &mut echoers {
                pending |= echoer.poll(context).is_pending();
            }
            if pending {
                Poll::Pending
            } else {
                Poll::Ready(())
            }
        }));
        return;
    }
    let count = echoers.len();
    let (done, mut finished) = channel::mpsc::channel(u32::try_from(count).expect("few"));
    for mut echoer in echoers {
        let mut done = done.clone();
        let task: BoxFuture<()> = Box::pin(async move {
            poll_fn(|context| echoer.poll(context)).await;
            done.send(()).await.expect("the bench waits");
        });
        net.spawn(task).expect("spawns");
    }
    block_on(async {
        for _ in 0..count {
            finished.recv().await.expect("a task reports");
        }
    });
}

fn connect(net: &Runtime, connections: u32, address: SocketAddr) -> Vec<Box<dyn ByteStream>> {
    (0..connections)
        .map(|_| block_on(net.connect(address)).expect("connects"))
        .collect()
}

pub(crate) fn run(scenario: Scenario, caller: bool, address: SocketAddr) -> String {
    let net = Runtime::start(RuntimeConfig {
        name: String::from("bench"),
        storage_dir: None,
    })
    .expect("the loop starts");
    match scenario {
        Scenario::Latency {
            connections,
            round_trips,
        } => {
            let echoers = connect(&net, connections, address)
                .into_iter()
                .map(|stream| Echoer::round_trips(stream, round_trips))
                .collect();
            let start = Instant::now();
            drive(&net, echoers, caller);
            let elapsed = start.elapsed().as_secs_f64();
            let each_us = elapsed * 1e6 / f64::from(connections * round_trips);
            format!("{elapsed:.6} wall s, {each_us:.2} us per round trip")
        }
        Scenario::Throughput { connections, bytes } => {
            let echoers = connect(&net, connections, address)
                .into_iter()
                .map(|stream| Echoer::bulk(stream, bytes))
                .collect();
            let start = Instant::now();
            drive(&net, echoers, caller);
            let elapsed = start.elapsed().as_secs_f64();
            let mib =
                f64::from(u32::try_from(bytes >> 20).expect("small")) * f64::from(connections);
            format!("{elapsed:.6} wall s, {:.0} MiB/s each way", mib / elapsed)
        }
        Scenario::Hop { round_trips } => hop(&net, round_trips),
        Scenario::Spawn => spawn(&net),
        Scenario::Connect { count } => connects(&net, count, caller, address),
        Scenario::Timers => timers(&net, caller),
        Scenario::Idle => idle(&net, address),
    }
}

fn timer_round(net: &Runtime) -> BoxFuture<()> {
    let net = net.clone();
    Box::pin(async move {
        let base_ms = net.now_ms();
        let (done, mut finished) = channel::mpsc::channel(TIMER_TASKS);
        for index in 0..TIMER_TASKS {
            let sleep = net.unboxed_sleep_until_ms(base_ms + 1 + u64::from(index % 8));
            let mut done = done.clone();
            net.spawn(Box::pin(async move {
                sleep.await.expect("sleeps");
                done.send(()).await.expect("the round waits");
            }))
            .expect("spawns");
        }
        for _ in 0..TIMER_TASKS {
            finished.recv().await.expect("a timer reports");
        }
    })
}

fn timers(net: &Runtime, caller: bool) -> String {
    let start = Instant::now();
    if caller {
        for _ in 0..TIMER_ROUNDS {
            let base_ms = net.now_ms();
            let mut sleeps: Vec<Sleep> = (0..TIMER_TASKS)
                .map(|index| net.unboxed_sleep_until_ms(base_ms + 1 + u64::from(index % 8)))
                .collect();
            block_on(poll_fn(|context| {
                sleeps.retain_mut(|sleep| Pin::new(sleep).poll(context).is_pending());
                if sleeps.is_empty() {
                    Poll::Ready(())
                } else {
                    Poll::Pending
                }
            }));
        }
    } else {
        let (answer, answered) = channel::oneshot::channel();
        let driver = net.clone();
        net.spawn(Box::pin(async move {
            for _ in 0..TIMER_ROUNDS {
                timer_round(&driver).await;
            }
            answer.send(()).expect("the bench waits");
        }))
        .expect("spawns");
        block_on(answered).expect("the rounds finish");
    }
    let elapsed = start.elapsed().as_secs_f64();
    format!("{elapsed:.6} wall s for {TIMER_ROUNDS} rounds of {TIMER_TASKS} timers")
}

fn idle(net: &Runtime, address: SocketAddr) -> String {
    let mut streams = connect(net, 1, address);
    let mut stream = streams.pop().expect("a stream");
    let reader = net.clone();
    net.spawn(Box::pin(async move {
        let mut buffer = [0_u8; 1];
        let _read = poll_fn(|context| stream.poll_read(context, &mut buffer)).await;
        drop(reader);
    }))
    .expect("spawns");
    let far_ms = net.now_ms() + 3_600_000;
    let sleeper = net.sleep_until_ms(far_ms);
    net.spawn(Box::pin(async move {
        let _slept = sleeper.await;
    }))
    .expect("spawns");
    thread::sleep(IDLE);
    format!(
        "{:.6} wall s idle, {} threads",
        IDLE.as_secs_f64(),
        crate::thread_count()
    )
}

pub(crate) struct YieldOnce(pub(crate) bool);

impl Future for YieldOnce {
    type Output = ();

    fn poll(mut self: Pin<&mut Self>, context: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            return Poll::Ready(());
        }
        self.0 = true;
        context.waker().wake_by_ref();
        Poll::Pending
    }
}

fn hop(net: &Runtime, round_trips: u32) -> String {
    let (mut ask, mut asked) = channel::mpsc::channel::<u32>(1);
    let (mut answer, mut answered) = channel::mpsc::channel::<u32>(1);
    net.spawn(Box::pin(async move {
        while let Some(value) = asked.recv().await {
            if answer.send(value + 1).await.is_err() {
                return;
            }
        }
    }))
    .expect("spawns");
    let start = Instant::now();
    block_on(async {
        for value in 0..round_trips {
            ask.send(value).await.expect("the loop task lives");
            assert_eq!(answered.recv().await, Some(value + 1));
        }
    });
    let elapsed = start.elapsed().as_secs_f64();
    let each_us = elapsed * 1e6 / f64::from(round_trips);
    format!("{elapsed:.6} wall s, {each_us:.2} us per hop")
}

fn spawn(net: &Runtime) -> String {
    let start = Instant::now();
    let (answer, answered) = channel::oneshot::channel();
    let driver = net.clone();
    net.spawn(Box::pin(async move {
        for _ in 0..SPAWN_ROUNDS {
            let (done, mut finished) = channel::mpsc::channel(SPAWN_TASKS);
            for _ in 0..SPAWN_TASKS {
                let mut done = done.clone();
                driver
                    .spawn(Box::pin(async move {
                        YieldOnce(false).await;
                        done.send(()).await.expect("the round waits");
                    }))
                    .expect("spawns");
            }
            for _ in 0..SPAWN_TASKS {
                finished.recv().await.expect("a task reports");
            }
        }
        answer.send(()).expect("the bench waits");
    }))
    .expect("spawns");
    block_on(answered).expect("the rounds finish");
    let elapsed = start.elapsed().as_secs_f64();
    format!("{elapsed:.6} wall s for {SPAWN_ROUNDS} rounds of {SPAWN_TASKS} tasks")
}

fn connects(net: &Runtime, count: u32, caller: bool, address: SocketAddr) -> String {
    let start = Instant::now();
    if caller {
        for _ in 0..count {
            drop(block_on(net.connect(address)).expect("connects"));
        }
    } else {
        let (answer, answered) = channel::oneshot::channel();
        let driver = net.clone();
        net.spawn(Box::pin(async move {
            for _ in 0..count {
                drop(driver.connect(address).await.expect("connects"));
            }
            answer.send(()).expect("the bench waits");
        }))
        .expect("spawns");
        block_on(answered).expect("the connects finish");
    }
    let elapsed = start.elapsed().as_secs_f64();
    let each_us = elapsed * 1e6 / f64::from(count);
    format!("{elapsed:.6} wall s, {each_us:.2} us per connect")
}
