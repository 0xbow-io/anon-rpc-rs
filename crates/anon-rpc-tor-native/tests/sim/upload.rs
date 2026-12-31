use std::cell::Cell;
use std::future::{Future, poll_fn};
use std::pin::Pin;
use std::rc::Rc;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};

use anon_rpc_tor_native::{FLUSH_MS_MAX, Tor, TorStream};
use poll_loop::{ByteStream as _, Net, NetError};

use crate::disk::Files;
use crate::plan::{Fault, plan};
use crate::run::{ECHO_PORT, Started, payload, start, start_holding};

pub const UPLOAD_SEEDS: &[u64] = &[0, 1];
const UPLOAD_LEN: usize = 3 << 20;
const SMALL_LEN: usize = 64;
const READ_CHUNK: usize = 16 * 1024;
const BLOCKED_AFTER_MS: u64 = 5;
const LOST_WRITE_MS_MAX: u64 = 1_000;
const SMALL_WRITE_MS_MAX: u64 = 5;
const CLOSE_MS_MAX: u64 = FLUSH_MS_MAX + 50;
const SMALL_REQUEST: u64 = 1;
const LARGE_REQUEST: u64 = 2;

struct Echo {
    stream: TorStream,
    sent: Vec<u8>,
    written: usize,
    echoed: Vec<u8>,
    buf: Vec<u8>,
}

impl Echo {
    async fn open(tor: &Tor, host: &str, sent: Vec<u8>) -> Result<Echo, String> {
        let stream = tor
            .connect(host, ECHO_PORT)
            .await
            .map_err(|failure| format!("{host}: open: {failure}"))?;
        Ok(Echo {
            stream,
            sent,
            written: 0,
            echoed: Vec::new(),
            buf: vec![0; READ_CHUNK],
        })
    }

    fn poll_write(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        // Bound: each turn writes at least one byte of a finite payload or returns.
        while self.written < self.sent.len() {
            match self.stream.poll_write(cx, &self.sent[self.written..]) {
                Poll::Ready(Ok(0)) => return Poll::Ready(Err(NetError::Shutdown)),
                Poll::Ready(Ok(written)) => self.written += written,
                Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                Poll::Pending => return Poll::Pending,
            }
        }
        Poll::Ready(Ok(()))
    }

    fn poll_echo(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), NetError>> {
        // Bound: each turn reads at least one byte of a finite echo or returns.
        while self.echoed.len() < self.sent.len() {
            match self.stream.poll_read(cx, &mut self.buf) {
                Poll::Ready(Ok(0)) => return Poll::Ready(Err(NetError::Shutdown)),
                Poll::Ready(Ok(read)) => self.echoed.extend_from_slice(&self.buf[..read]),
                Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                Poll::Pending => return Poll::Pending,
            }
        }
        Poll::Ready(Ok(()))
    }

    async fn run(mut self, label: &str) -> Result<(), String> {
        let mut wrote = false;
        poll_fn(|cx| {
            if !wrote {
                match self.poll_write(cx) {
                    Poll::Ready(Ok(())) => wrote = true,
                    Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                    Poll::Pending => {}
                }
            }
            match self.poll_echo(cx) {
                Poll::Ready(Ok(())) if wrote => Poll::Ready(Ok(())),
                Poll::Ready(Err(error)) => Poll::Ready(Err(error)),
                _ => Poll::Pending,
            }
        })
        .await
        .map_err(|error| format!("{label}: after {} bytes: {error}", self.written))?;
        if self.echoed != self.sent {
            return Err(format!("{label}: the echo differs"));
        }
        Ok(())
    }

    async fn until_blocked(&mut self, net: &Arc<dyn Net>) -> Result<(), String> {
        let mut settle = net.sleep_until_ms(net.now_ms() + BLOCKED_AFTER_MS);
        let blocked = poll_fn(|cx| match self.poll_write(cx) {
            Poll::Ready(result) => Poll::Ready(Some(result)),
            Poll::Pending => settle.as_mut().poll(cx).map(|_| None),
        })
        .await;
        match blocked {
            None => Ok(()),
            Some(result) => Err(format!(
                "a {UPLOAD_LEN}-byte write never waited for room: {result:?} after {} bytes",
                self.written
            )),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Links {
    Flowing,
    Paused,
    Cut,
}

pub fn drive<T>(
    started: &mut Started,
    links: &Rc<Cell<Links>>,
    scenario: impl Future<Output = T>,
) -> Result<T, String> {
    let relays = &mut started.relays;
    let mut scenario = Box::pin(scenario);
    started
        .world
        .block_on(poll_fn(|cx| {
            let before = links.get();
            match before {
                Links::Flowing => relays.poll(cx),
                Links::Paused => {}
                Links::Cut => {
                    relays.cut_all();
                    relays.poll(cx);
                }
            }
            let polled = Pin::as_mut(&mut scenario).poll(cx);
            if links.get() != before {
                cx.waker().wake_by_ref();
            }
            polled
        }))
        .map_err(|error| error.to_string())
}

pub fn plain(seed: u64) -> crate::plan::Plan {
    crate::plan::Plan {
        fault: Fault::None,
        congestion_control: seed.is_multiple_of(2),
        ..plan(seed)
    }
}

pub fn booted(seed: u64, armed: Option<&'static str>) -> (Started, Tor, Arc<dyn Net>) {
    let started = start(seed, &plain(seed), Files::default(), armed);
    let tor = started.tor.clone();
    let net = Arc::clone(&started.net);
    (started, tor, net)
}

pub fn booted_with_backlog(
    seed: u64,
    armed: Option<&'static str>,
    backlog_bytes_max: usize,
) -> (Started, Tor, Arc<dyn Net>) {
    let started = start_holding(seed, &plain(seed), armed, backlog_bytes_max);
    let tor = started.tor.clone();
    let net = Arc::clone(&started.net);
    (started, tor, net)
}

pub async fn within<T>(
    net: &Arc<dyn Net>,
    limit_ms: u64,
    mut poll: impl FnMut(&mut Context<'_>) -> Poll<T>,
) -> Option<T> {
    let mut limit = net.sleep_until_ms(net.now_ms() + limit_ms);
    poll_fn(|cx| match poll(cx) {
        Poll::Ready(value) => Poll::Ready(Some(value)),
        Poll::Pending => limit.as_mut().poll(cx).map(|_| None),
    })
    .await
}

async fn both(large: Echo, small: Echo) -> Result<(), String> {
    let mut large = Box::pin(large.run("large upload"));
    let mut small = Box::pin(small.run("small call beside it"));
    let mut small_done = false;
    poll_fn(|cx| {
        if !small_done {
            match small.as_mut().poll(cx) {
                Poll::Ready(Ok(())) => small_done = true,
                Poll::Ready(Err(error)) => return Poll::Ready(Err(error)),
                Poll::Pending => {}
            }
        }
        match large.as_mut().poll(cx) {
            Poll::Ready(Ok(())) if small_done => Poll::Ready(Ok(())),
            Poll::Ready(Ok(())) => Poll::Ready(Err(String::from(
                "the small call finished after the large upload",
            ))),
            Poll::Ready(Err(error)) => Poll::Ready(Err(error)),
            Poll::Pending => Poll::Pending,
        }
    })
    .await
}

pub fn two_streams_check(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    let (mut started, tor, net) = booted(seed, armed);
    let links = Rc::new(Cell::new(Links::Flowing));
    let pausing = Rc::clone(&links);
    drive(&mut started, &links, async move {
        tor.bootstrap()
            .await
            .map_err(|failure| format!("boot: {failure}"))?;
        let other = tor.isolated();
        let mut large =
            Echo::open(&tor, "upload.sim", payload(seed, LARGE_REQUEST, UPLOAD_LEN)).await?;
        let mut small =
            Echo::open(&other, "small.sim", payload(seed, SMALL_REQUEST, SMALL_LEN)).await?;
        pausing.set(Links::Paused);
        large.until_blocked(&net).await?;
        match within(&net, SMALL_WRITE_MS_MAX, |cx| small.poll_write(cx)).await {
            Some(Ok(())) => {}
            Some(Err(error)) => return Err(format!("the small write failed: {error}")),
            None => return Err(String::from("the small write waited behind the large one")),
        }
        pausing.set(Links::Flowing);
        both(large, small).await
    })?
    .map_err(|error| format!("two streams seed {seed}: {error}"))
}

pub fn close_while_blocked_check(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    let (mut started, tor, net) = booted(seed, armed);
    let links = Rc::new(Cell::new(Links::Flowing));
    let pausing = Rc::clone(&links);
    drive(&mut started, &links, async move {
        tor.bootstrap()
            .await
            .map_err(|failure| format!("boot: {failure}"))?;
        let mut large =
            Echo::open(&tor, "upload.sim", payload(seed, LARGE_REQUEST, UPLOAD_LEN)).await?;
        pausing.set(Links::Paused);
        large.until_blocked(&net).await?;
        let closing_ms = net.now_ms();
        tor.close().await;
        let closed_ms = net.now_ms() - closing_ms;
        if closed_ms > CLOSE_MS_MAX {
            return Err(format!("close took {closed_ms} ms"));
        }
        match within(&net, LOST_WRITE_MS_MAX, |cx| large.poll_write(cx)).await {
            Some(Err(_)) => Ok(()),
            Some(Ok(())) => Err(String::from("a write finished after close")),
            None => Err(String::from("a write still waited after close")),
        }
    })?
    .map_err(|error| format!("close while blocked seed {seed}: {error}"))
}

pub fn lost_while_blocked_check(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    let (mut started, tor, net) = booted(seed, armed);
    let links = Rc::new(Cell::new(Links::Flowing));
    let cutting = Rc::clone(&links);
    drive(&mut started, &links, async move {
        tor.bootstrap()
            .await
            .map_err(|failure| format!("boot: {failure}"))?;
        let mut large =
            Echo::open(&tor, "upload.sim", payload(seed, LARGE_REQUEST, UPLOAD_LEN)).await?;
        cutting.set(Links::Paused);
        large.until_blocked(&net).await?;
        cutting.set(Links::Cut);
        match within(&net, LOST_WRITE_MS_MAX, |cx| large.poll_write(cx)).await {
            Some(Err(NetError::Failed(_))) => Ok(()),
            Some(Err(error)) => Err(format!("the blocked write lost its Tor kind: {error:?}")),
            Some(Ok(())) => Err(String::from("the write finished on a lost stream")),
            None => Err(format!(
                "the write still waited {LOST_WRITE_MS_MAX} ms after the loss"
            )),
        }
    })?
    .map_err(|error| format!("lost while blocked seed {seed}: {error}"))
}

struct Tracked;

#[expect(
    clippy::manual_noop_waker,
    reason = "the check counts who holds this waker, which Waker::noop can't show"
)]
impl Wake for Tracked {
    fn wake(self: Arc<Self>) {}
}

pub fn writer_released_check(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    let (mut started, tor, _net) = booted(seed, armed);
    let links = Rc::new(Cell::new(Links::Flowing));
    let held = drive(&mut started, &links, async move {
        tor.bootstrap()
            .await
            .map_err(|failure| format!("boot: {failure}"))?;
        let mut small =
            Echo::open(&tor, "small.sim", payload(seed, SMALL_REQUEST, SMALL_LEN)).await?;
        let tracked = Arc::new(Tracked);
        let watch = Arc::downgrade(&tracked);
        let waker = Waker::from(tracked);
        match small.poll_write(&mut Context::from_waker(&waker)) {
            Poll::Ready(Ok(())) => {}
            Poll::Ready(Err(error)) => return Err(format!("the small write failed: {error}")),
            Poll::Pending => return Err(String::from("a small write waited for credit")),
        }
        drop(waker);
        poll_fn(|cx| small.poll_echo(cx))
            .await
            .map_err(|error| format!("the small echo failed: {error}"))?;
        Ok::<usize, String>(watch.strong_count())
    })??;
    if held > 0 {
        return Err(format!(
            "writer released seed {seed}: a stream with credit holds its last writer's waker"
        ));
    }
    Ok(())
}

pub fn upload_checks(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    writer_released_check(seed, armed)?;
    two_streams_check(seed, armed)?;
    close_while_blocked_check(seed, armed)?;
    lost_while_blocked_check(seed, armed)
}
