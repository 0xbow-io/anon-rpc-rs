use std::cell::Cell;
use std::future::poll_fn;
use std::rc::Rc;
use std::sync::Arc;

use anon_rpc_tor_native::{Tor, TorStream};
use anon_rpc_tor_sim::verdict::PACED_XOFF_BYTES_MAX;
use poll_loop::{ByteStream as _, Net, NetError};

use crate::run::{ECHO_PORT, payload};
use crate::upload::{Links, booted, booted_with_backlog, drive, within};

pub const SLOW_SEEDS: &[u64] = &[0, 1];
const SLOW_LEN: usize = 6 << 20;
const SMALL_LEN: usize = 4_096;
const SETTLE_MS: u64 = 2_000;
const BESIDE_MS_MAX: u64 = 2_000;
const READ_PIECE_BYTES: usize = 16 * 1024;
const READ_EVERY_MS: u64 = 2;
const READ_IDLE_MS_MAX: u64 = 5_000;
const SLOW_REQUEST: u64 = 3;
const BESIDE_REQUEST: u64 = 4;
const CROWD_STREAMS: u64 = 5;
const CROWD_LEN: usize = 1 << 20;
const CROWD_BACKLOG_BYTES_MAX: usize = 768 * 1024;
const CROWD_REQUEST_FROM: u64 = 10;

struct Slow {
    stream: TorStream,
    sent: Vec<u8>,
    echoed: Vec<u8>,
}

impl Slow {
    async fn open(tor: &Tor, host: &str, sent: Vec<u8>) -> Result<Slow, String> {
        let stream = tor
            .connect(host, ECHO_PORT)
            .await
            .map_err(|failure| format!("{host}: open: {failure}"))?;
        Ok(Slow {
            stream,
            sent,
            echoed: Vec::new(),
        })
    }

    async fn write_unread(&mut self) -> Result<(), NetError> {
        let mut at = 0;
        // Bound: each turn writes at least one byte of a finite payload or returns.
        while at < self.sent.len() {
            let sent = &self.sent[at..];
            match poll_fn(|cx| self.stream.poll_write(cx, sent)).await? {
                0 => return Err(NetError::Shutdown),
                written => at += written,
            }
        }
        Ok(())
    }

    async fn read_slowly(&mut self, net: &Arc<dyn Net>) -> Result<(), String> {
        let mut buf = vec![0_u8; READ_PIECE_BYTES];
        // Bound: each turn reads at least one byte of a finite echo or returns.
        while self.echoed.len() < self.sent.len() {
            let read = within(net, READ_IDLE_MS_MAX, |cx| {
                self.stream.poll_read(cx, &mut buf)
            })
            .await
            .ok_or_else(|| format!("no echo byte for {READ_IDLE_MS_MAX} ms"))?
            .map_err(|error| {
                format!(
                    "after {} echoed bytes: {error}, ended {:?}",
                    self.echoed.len(),
                    self.stream.end_kind()
                )
            })?;
            if read == 0 {
                return Err(format!("the echo ended after {} bytes", self.echoed.len()));
            }
            self.echoed.extend_from_slice(&buf[..read]);
            let _ = net.sleep_until_ms(net.now_ms() + READ_EVERY_MS).await;
        }
        if self.echoed != self.sent {
            return Err(String::from("the echo differs"));
        }
        Ok(())
    }
}

async fn settle(net: &Arc<dyn Net>) {
    let _ = net.sleep_until_ms(net.now_ms() + SETTLE_MS).await;
}

async fn beside(tor: &Tor, net: &Arc<dyn Net>, seed: u64) -> Result<(), String> {
    let mut small = Slow::open(tor, "beside.sim", payload(seed, BESIDE_REQUEST, SMALL_LEN)).await?;
    let started_ms = net.now_ms();
    small
        .write_unread()
        .await
        .map_err(|error| format!("the call beside the slow reader: {error}"))?;
    small.read_slowly(net).await?;
    let took_ms = net.now_ms() - started_ms;
    if took_ms > BESIDE_MS_MAX {
        return Err(format!("the call beside the slow reader took {took_ms} ms"));
    }
    Ok(())
}

pub fn slow_reader_check(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    let (mut started, tor, net) = booted(seed, armed);
    let links = Rc::new(Cell::new(Links::Flowing));
    drive(&mut started, &links, async move {
        tor.bootstrap()
            .await
            .map_err(|failure| format!("boot: {failure}"))?;
        let mut slow = Slow::open(&tor, "slow.sim", payload(seed, SLOW_REQUEST, SLOW_LEN)).await?;
        slow.write_unread()
            .await
            .map_err(|error| format!("the slow reader's upload: {error}"))?;
        settle(&net).await;
        let (held, _) = tor.backlog().await;
        if u64::try_from(held).unwrap_or(u64::MAX) > PACED_XOFF_BYTES_MAX {
            return Err(format!(
                "the driver held {held} unread bytes, past the paced bound {PACED_XOFF_BYTES_MAX}"
            ));
        }
        beside(&tor, &net, seed).await?;
        slow.read_slowly(&net).await
    })?
    .map_err(|error| format!("slow reader seed {seed}: {error}"))
}

async fn crowd(tor: &Tor, net: &Arc<dyn Net>, seed: u64) -> Result<Vec<u32>, String> {
    let mut opened = Vec::new();
    for index in 0..CROWD_STREAMS {
        let request = CROWD_REQUEST_FROM + index;
        let host = format!("crowd{index}.sim");
        let mut slow = Slow::open(tor, &host, payload(seed, request, CROWD_LEN)).await?;
        let wrote = slow.write_unread().await;
        settle(net).await;
        let (held, _) = tor.backlog().await;
        if held > CROWD_BACKLOG_BYTES_MAX {
            return Err(format!(
                "the driver held {held} bytes, past its bound {CROWD_BACKLOG_BYTES_MAX}"
            ));
        }
        if index + 1 == CROWD_STREAMS {
            wrote.map_err(|error| format!("the newest stream's upload: {error}"))?;
        }
        opened.push(slow);
    }
    Ok(opened.iter().map(|slow| slow.stream.stream_id()).collect())
}

pub fn crowded_check(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    let (mut started, tor, net) = booted_with_backlog(seed, armed, CROWD_BACKLOG_BYTES_MAX);
    let links = Rc::new(Cell::new(Links::Flowing));
    drive(&mut started, &links, async move {
        tor.bootstrap()
            .await
            .map_err(|failure| format!("boot: {failure}"))?;
        let opened = crowd(&tor, &net, seed).await?;
        let (_, ended) = tor.backlog().await;
        let Some(newest) = opened.last() else {
            return Err(String::from("no stream opened"));
        };
        if ended.is_empty() {
            return Err(String::from(
                "no stream ended though the crowd passed the bound",
            ));
        }
        if ended.contains(newest) {
            return Err(format!(
                "the newest stream ended under pressure: {ended:?} of {opened:?}"
            ));
        }
        if !opened.starts_with(&ended) {
            return Err(format!(
                "the streams ended out of age order: {ended:?} of {opened:?}"
            ));
        }
        Ok(())
    })?
    .map_err(|error| format!("crowded seed {seed}: {error}"))
}

pub fn slow_checks(seed: u64, armed: Option<&'static str>) -> Result<(), String> {
    slow_reader_check(seed, armed)?;
    crowded_check(seed, armed)
}
