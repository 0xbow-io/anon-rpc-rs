use std::future::{Future, poll_fn};
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};

use anon_rpc_tor_native::{Area, Event, Events, FLUSH_MS_MAX, Failure, SpanRecord, Tor};
use poll_loop::ByteStream as _;

use crate::disk::Files;
use crate::plan::plan;
use crate::run::{ECHO_PORT, FIRST_HOLDER, Started, payload, start};

pub const CLOSE_SEEDS: &[u64] = &[0, 1];
const FLUSH_POLLS_MAX: u32 = 8;
const PROMPT_MS_MAX: u64 = 50;
const WARM_OPENS: u64 = 3;
const WARM_PAYLOAD_LEN: usize = 64;
const OPEN_DURING_FLUSH_AFTER_MS: u64 = 10;
const TIMED_WRITE_WAIT_MS: u64 = 12_000;
const RELEASE_AFTER_MS: u64 = 10;
const REWRITE_GROUPS_MAX: u32 = 8;
const UNDER_TEST: u64 = FIRST_HOLDER + 1;
const REPLACEMENT: u64 = FIRST_HOLDER + 2;

const _: () = assert!(PROMPT_MS_MAX < FLUSH_MS_MAX);
const _: () = assert!(OPEN_DURING_FLUSH_AFTER_MS < PROMPT_MS_MAX);

struct Watch {
    events: Events,
    spans: Vec<SpanRecord>,
    progress: u32,
    ended: bool,
}

impl Watch {
    fn new(tor: &Tor) -> Watch {
        Watch {
            events: tor.events(),
            spans: Vec::new(),
            progress: 0,
            ended: false,
        }
    }

    fn poll(&mut self, cx: &mut Context<'_>) {
        // Bound: the event queue holds at most EVENTS_QUEUE_MAX events, and an ended queue stops it.
        while !self.ended {
            match self.events.poll_next(cx) {
                Poll::Ready(Some(Event::Span(span))) => self.spans.push(span),
                Poll::Ready(Some(Event::Progress(_))) => self.progress += 1,
                Poll::Ready(Some(_)) => {}
                Poll::Ready(None) => self.ended = true,
                Poll::Pending => return,
            }
        }
    }

    async fn subscribe(&mut self) {
        poll_fn(|cx| {
            self.poll(cx);
            Poll::Ready(())
        })
        .await;
    }

    async fn until_ended(&mut self) {
        poll_fn(|cx| {
            self.poll(cx);
            if self.ended {
                Poll::Ready(())
            } else {
                Poll::Pending
            }
        })
        .await;
    }

    async fn watching<T>(&mut self, future: impl Future<Output = T>) -> T {
        let mut future = Box::pin(future);
        poll_fn(|cx| {
            self.poll(cx);
            future.as_mut().poll(cx)
        })
        .await
    }

    fn built(&self) -> usize {
        self.spans
            .iter()
            .filter(|span| span.detail.starts_with("build "))
            .count()
    }

    fn flush(&self) -> Option<&SpanRecord> {
        self.spans
            .iter()
            .find(|span| span.component == "storage" && span.event == "flush")
    }
}

fn drive<T>(started: &mut Started, scenario: impl Future<Output = T>) -> Result<T, String> {
    let relays = &mut started.relays;
    let mut scenario = Box::pin(scenario);
    started
        .world
        .block_on(poll_fn(|cx| {
            relays.poll(cx);
            Pin::as_mut(&mut scenario).poll(cx)
        }))
        .map_err(|error| error.to_string())
}

async fn warm(seed: u64, tor: &Tor) -> Result<(), String> {
    tor.bootstrap()
        .await
        .map_err(|failure| format!("boot: {failure}"))?;
    for request in 0..WARM_OPENS {
        let host = format!("close{request}.sim");
        let mut stream = tor
            .connect(&host, ECHO_PORT)
            .await
            .map_err(|failure| format!("open: {failure}"))?;
        let sent = payload(seed, request, WARM_PAYLOAD_LEN);
        poll_fn(|cx| stream.poll_write(cx, &sent))
            .await
            .map_err(|error| format!("write: {error}"))?;
    }
    Ok(())
}

fn flushed_within(watch: &Watch, label: &str) -> Result<(), String> {
    let flush = watch
        .flush()
        .ok_or_else(|| format!("{label}: the driver ended without a flush span"))?;
    let numbers: Vec<u32> = flush
        .detail
        .split(' ')
        .filter_map(|word| word.parse().ok())
        .collect();
    let (polls, unfinished) = match numbers.as_slice() {
        [polls, unfinished] => (*polls, *unfinished),
        _ => return Err(format!("{label}: a flush span reads {}", flush.detail)),
    };
    if unfinished == 0 {
        return Err(format!(
            "{label}: nothing was left to flush ({})",
            flush.detail
        ));
    }
    if flush.elapsed_ms > FLUSH_MS_MAX + PROMPT_MS_MAX || polls > FLUSH_POLLS_MAX {
        return Err(format!(
            "{label}: the flush took {} ms and {polls} polls",
            flush.elapsed_ms
        ));
    }
    Ok(())
}

fn under_test(seed: u64, armed: Option<&'static str>) -> (Started, Tor) {
    let started = start(seed, &plan(seed), Files::default(), armed);
    let tor = started.launch(seed, UNDER_TEST);
    (started, tor)
}

pub fn dropped_handle_check(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    let (mut started, tor) = under_test(seed, armed);
    let disk = started.disk.clone();
    let watch = drive(&mut started, async move {
        let mut watch = Watch::new(&tor);
        watch.subscribe().await;
        warm(seed, &tor).await?;
        disk.hold_stores(UNDER_TEST);
        drop(tor);
        watch.until_ended().await;
        Ok::<Watch, String>(watch)
    })??;
    flushed_within(&watch, &format!("dropped handle seed {seed}"))
}

pub fn held_store_check(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    let (mut started, tor) = under_test(seed, armed);
    let disk = started.disk.clone();
    let net = Arc::clone(&started.net);
    let (watch, closed_ms) = drive(&mut started, async move {
        let mut watch = Watch::new(&tor);
        watch.subscribe().await;
        warm(seed, &tor).await?;
        disk.hold_stores(UNDER_TEST);
        let closing_ms = net.now_ms();
        tor.close().await;
        let closed_ms = net.now_ms() - closing_ms;
        watch.until_ended().await;
        Ok::<(Watch, u64), String>((watch, closed_ms))
    })??;
    if closed_ms > FLUSH_MS_MAX + PROMPT_MS_MAX {
        return Err(format!("held store seed {seed}: close took {closed_ms} ms"));
    }
    flushed_within(&watch, &format!("held store seed {seed}"))
}

pub fn open_during_flush_check(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    let (mut started, tor) = under_test(seed, armed);
    let disk = started.disk.clone();
    let net = Arc::clone(&started.net);
    let (refused, waited_ms) = drive(&mut started, async move {
        warm(seed, &tor).await?;
        disk.hold_stores(UNDER_TEST);
        let mut closing = tor.close();
        let mut closed = false;
        let mut slept = net.sleep_until_ms(net.now_ms() + OPEN_DURING_FLUSH_AFTER_MS);
        poll_fn(|cx| {
            if !closed {
                closed = closing.as_mut().poll(cx).is_ready();
            }
            slept.as_mut().poll(cx).map(drop)
        })
        .await;
        let opening_ms = net.now_ms();
        let opened = tor.connect("late.sim", ECHO_PORT).await;
        let waited_ms = net.now_ms() - opening_ms;
        if !closed {
            closing.await;
        }
        Ok::<(bool, u64), String>((matches!(opened, Err(Failure::Closed)), waited_ms))
    })??;
    if !refused || waited_ms > PROMPT_MS_MAX {
        return Err(format!(
            "open during flush seed {seed}: refused {refused} after {waited_ms} ms"
        ));
    }
    Ok(())
}

pub fn boot_close_check(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    let (mut started, tor) = under_test(seed, armed);
    let disk = started.disk.clone();
    let net = Arc::clone(&started.net);
    disk.hold_stores(UNDER_TEST);
    let (booted, booted_late_ms, closing_ms, watch) = drive(&mut started, async move {
        let mut watch = Watch::new(&tor);
        watch.subscribe().await;
        let mut booting = tor.bootstrap();
        let early = poll_fn(|cx| {
            watch.poll(cx);
            if let Poll::Ready(booted) = booting.as_mut().poll(cx) {
                return Poll::Ready(Some(booted));
            }
            if watch.progress > 0 {
                Poll::Ready(None)
            } else {
                Poll::Pending
            }
        })
        .await;
        let closing_ms = net.now_ms();
        let mut closing = tor.close();
        let mut closed = false;
        let booted = match early {
            Some(booted) => booted,
            None => {
                poll_fn(|cx| {
                    if !closed {
                        closed = closing.as_mut().poll(cx).is_ready();
                    }
                    booting.as_mut().poll(cx)
                })
                .await
            }
        };
        let booted_late_ms = net.now_ms() - closing_ms;
        if !closed {
            closing.await;
        }
        watch.until_ended().await;
        (booted, booted_late_ms, closing_ms, watch)
    })?;
    if booted.is_ok() || booted_late_ms > PROMPT_MS_MAX {
        return Err(format!(
            "boot close seed {seed}: bootstrap gave {booted:?} {booted_late_ms} ms after close"
        ));
    }
    let after: Vec<&SpanRecord> = watch
        .spans
        .iter()
        .filter(|span| span.component != "storage" && span.at_ms > closing_ms + PROMPT_MS_MAX)
        .collect();
    if let Some(span) = after.first() {
        return Err(format!(
            "boot close seed {seed}: the client ran on after close: {} {}",
            span.component, span.event
        ));
    }
    match watch.flush() {
        Some(flush) if flush.elapsed_ms <= FLUSH_MS_MAX + PROMPT_MS_MAX => Ok(()),
        flush => Err(format!("boot close seed {seed}: flush {flush:?}")),
    }
}

pub fn replacement_check(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    let (mut started, old) = under_test(seed, armed);
    let disk = started.disk.clone();
    let new = started.launch(seed ^ 1, REPLACEMENT);
    drive(&mut started, async move {
        warm(seed, &old).await?;
        disk.hold_stores(UNDER_TEST);
        let mut closing = old.close();
        let mut booting = new.bootstrap();
        let mut booted = None;
        poll_fn(|cx| {
            if booted.is_none()
                && let Poll::Ready(result) = booting.as_mut().poll(cx)
            {
                booted = Some(result);
            }
            closing.as_mut().poll(cx)
        })
        .await;
        drop(old);
        match booted {
            Some(result) => result.map_err(|failure| format!("replacement boot: {failure}"))?,
            None => booting
                .await
                .map_err(|failure| format!("replacement boot: {failure}"))?,
        }
        warm(seed, &new).await?;
        new.close().await;
        Ok::<(), String>(())
    })??;
    let files = started.disk.files();
    let writes = files.state_writes.get(&REPLACEMENT).copied().unwrap_or(0);
    if writes == 0 {
        return Err(format!(
            "replacement seed {seed}: the replacement never wrote state ({:?})",
            files.state_writes
        ));
    }
    Ok(())
}

fn stored_build_times(files: &Files) -> usize {
    files
        .map
        .get(&(Area::State, String::from("build-times")))
        .map_or(0, |bytes| {
            bytes
                .split(|byte| *byte == b'\n')
                .filter(|line| line.starts_with(b"t "))
                .count()
        })
}

pub fn rewrite_check(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    let (mut started, tor) = under_test(seed, armed);
    let disk = started.disk.clone();
    let net = Arc::clone(&started.net);
    let (watch, held_stored) = drive(&mut started, async move {
        let mut watch = Watch::new(&tor);
        watch.subscribe().await;
        watch.watching(warm(seed, &tor)).await?;
        disk.hold_stores(UNDER_TEST);
        let wait = net.sleep_until_ms(net.now_ms() + TIMED_WRITE_WAIT_MS);
        let _ = watch.watching(wait).await;
        let held_stored = stored_build_times(&disk.files());
        for group in 0..REWRITE_GROUPS_MAX {
            if watch.built() > held_stored {
                break;
            }
            let other = tor.isolated();
            let host = format!("rewrite{group}.sim");
            watch
                .watching(other.connect(&host, ECHO_PORT))
                .await
                .map_err(|failure| format!("open: {failure}"))?;
        }
        let mut closing = tor.close();
        let mut closed = false;
        let mut release = net.sleep_until_ms(net.now_ms() + RELEASE_AFTER_MS);
        poll_fn(|cx| {
            if !closed {
                closed = closing.as_mut().poll(cx).is_ready();
            }
            release.as_mut().poll(cx).map(drop)
        })
        .await;
        disk.release_stores();
        if !closed {
            closing.await;
        }
        watch.until_ended().await;
        Ok::<(Watch, usize), String>((watch, held_stored))
    })??;
    let built = watch.built();
    let stored = stored_build_times(&started.disk.files());
    if held_stored == 0 || held_stored >= built {
        return Err(format!(
            "rewrite seed {seed}: no write was in flight with newer samples ({held_stored} of {built})"
        ));
    }
    if stored < built {
        return Err(format!(
            "rewrite seed {seed}: {stored} of {built} build times on disk after a clean close"
        ));
    }
    Ok(())
}

pub fn close_checks(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    rewrite_check(seed, armed)?;
    dropped_handle_check(seed, armed)?;
    held_store_check(seed, armed)?;
    open_during_flush_check(seed, armed)?;
    boot_close_check(seed, armed)?;
    replacement_check(seed, armed)
}
