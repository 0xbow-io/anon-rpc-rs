// Drives the copied Arti code the way tor-proto's client reactor and
// DataWriter do, with a clock the fuzz target sets. Not copied from Arti,
// except `rate_to_config` (tor-proto src/client/stream/data.rs).

use std::num::NonZero;
use std::pin::Pin;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll};

use futures::io::Sink;
use futures::stream::{Fuse, Map};
use futures::{AsyncWrite, Stream, StreamExt};
use postage::watch;
use tor_async_utils::rate_limited_writer::{
    DynamicRateLimitedWriter, RateLimitedWriter, RateLimitedWriterConfig,
};
use tor_cell::chancell::BoxedCellBody;
use tor_cell::relaycell::extend::{CcRequest, CircRequestExt, CircResponseExt};
use tor_cell::relaycell::flow_ctrl::{Xoff, Xon, XonKBpsEwma};
use tor_cell::relaycell::msg::{AnyRelayMsg, Data, Sendme};
use tor_cell::relaycell::{RelayCellFormat, RelayCmd, UnparsedRelayMsg};
use tor_rtcompat::{
    CoarseInstant, CoarseTimeProvider, DynTimeProvider, RealCoarseTimeProvider, SleepProvider,
};
use web_time_compat::{Duration, Instant};

use crate::FlowCtrlParameters;
use crate::ccparams::CongestionControlParams;
use crate::circmgr;
use crate::congestion::sendme::StreamSendWindow;
use crate::congestion::{CongestionControl, CongestionSignals};
use crate::extender::{HopSettings, NtorV3Client};
use crate::stream::flow_ctrl::state::{
    FlowCtrlHooks, StreamFlowCtrl, StreamRateLimit, WithSidechannelMitigations,
};
use crate::stream::flow_ctrl::xon_xoff::reader::DrainRateRequest;
use crate::util::notify::{NotifyReceiver, NotifySender};

#[derive(Clone)]
pub struct Clock {
    base: Instant,
    now: Arc<Mutex<Instant>>,
    sleeps: Arc<Mutex<Vec<Duration>>>,
}

impl Clock {
    pub fn new() -> Self {
        let base = Instant::now();
        Self {
            base,
            now: Arc::new(Mutex::new(base)),
            sleeps: Arc::new(Mutex::new(Vec::new())),
        }
    }

    pub fn set_us(&self, now_us: u64) {
        *self.now.lock().unwrap() = self.base + Duration::from_micros(now_us);
    }

    fn take_sleep(&self) -> Option<Duration> {
        self.sleeps.lock().unwrap().pop()
    }

    fn now_us(&self) -> u64 {
        u64::try_from((*self.now.lock().unwrap() - self.base).as_micros()).unwrap()
    }
}

impl SleepProvider for Clock {
    type SleepFuture = futures::future::Pending<()>;

    fn sleep(&self, duration: Duration) -> Self::SleepFuture {
        self.sleeps.lock().unwrap().push(duration);
        futures::future::pending()
    }

    fn now(&self) -> Instant {
        *self.now.lock().unwrap()
    }
}

impl CoarseTimeProvider for Clock {
    fn now_coarse(&self) -> CoarseInstant {
        RealCoarseTimeProvider::new().now_coarse()
    }
}

pub struct Params {
    pub ccontrol: CongestionControlParams,
    pub flow_ctrl: FlowCtrlParameters,
}

pub fn exit_params(pairs: &[(String, i32)]) -> Params {
    let netstatus: tor_netdoc::doc::netstatus::NetParams = pairs.iter().cloned().collect();
    let net = tor_netdir::params::NetParameters::from_netstatus(&netstatus);
    let circ = circmgr::exit_circparams_from_netparams(&net).unwrap();
    Params {
        ccontrol: circ.ccontrol,
        flow_ctrl: circ.flow_ctrl,
    }
}

impl Params {
    pub fn is_enabled(&self) -> bool {
        self.ccontrol.is_enabled()
    }

    pub fn use_fallback_alg(&mut self) {
        self.ccontrol.use_fallback_alg();
    }

    pub fn sendme_inc(&self) -> u8 {
        self.ccontrol.cwnd_params().sendme_inc()
    }

    pub fn request_message(&self) -> Vec<u8> {
        let mut exts = Vec::new();
        if self.ccontrol.is_enabled() {
            exts.push(CircRequestExt::CcRequest(CcRequest::default()));
        }
        let mut out = Vec::new();
        CircRequestExt::write_many_onto(&exts, &mut out).unwrap();
        out
    }

    pub fn accept_reply(&mut self, message: &[u8]) -> Result<usize, String> {
        let exts = CircResponseExt::decode(message).map_err(|e| e.to_string())?;
        let mut settings = HopSettings {
            ccontrol: self.ccontrol.clone(),
        };
        NtorV3Client::handle_server_aux_data(&mut settings, &exts).map_err(|e| e.to_string())?;
        self.ccontrol = settings.ccontrol;
        Ok(exts.len())
    }
}

fn unparsed(cmd: RelayCmd, stream_id: u16, data: &[u8]) -> Option<UnparsedRelayMsg> {
    let mut body: BoxedCellBody = Box::new([0; 509]);
    body[0] = cmd.into();
    body[3..5].copy_from_slice(&stream_id.to_be_bytes());
    let len = u16::try_from(data.len()).ok()?;
    body[9..11].copy_from_slice(&len.to_be_bytes());
    body.get_mut(11..11 + data.len())?.copy_from_slice(data);
    UnparsedRelayMsg::from_singleton_body(RelayCellFormat::V0, body).ok()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CcView {
    pub can_send: bool,
    pub slow_start: bool,
    pub cwnd_cells: Option<u32>,
    pub cwnd_full: Option<bool>,
    pub inflight_cells: Option<u32>,
    pub send_window_cells: u32,
    pub ewma_us: Option<u64>,
    pub min_us: Option<u64>,
    pub max_us: Option<u64>,
    pub clock_stalled: bool,
}

pub struct Cc {
    clock: Clock,
    time: DynTimeProvider,
    inner: CongestionControl,
}

impl Cc {
    pub fn new(params: &Params, clock: &Clock) -> Self {
        Self {
            clock: clock.clone(),
            time: DynTimeProvider::new(clock.clone()),
            inner: CongestionControl::new(&params.ccontrol),
        }
    }

    pub fn data_sent(&mut self, tag: [u8; 20], now_us: u64) -> Result<bool, String> {
        self.clock.set_us(now_us);
        let tag = tor_cell::relaycell::msg::SendmeTag::from(tag);
        self.inner
            .note_data_sent(&self.time, &tag)
            .map_err(|e| e.to_string())?;
        Ok(self.inner.is_next_cell_sendme())
    }

    pub fn data_received(&mut self) -> Result<bool, String> {
        let due = self.inner.note_data_received().map_err(|e| e.to_string())?;
        if due {
            self.inner.note_sendme_sent().map_err(|e| e.to_string())?;
        }
        Ok(due)
    }

    pub fn sendme_received(
        &mut self,
        body: &[u8],
        channel_blocked: bool,
        channel_outbound_cells: u32,
        now_us: u64,
    ) -> Result<(), String> {
        self.clock.set_us(now_us);
        let msg = unparsed(RelayCmd::SENDME, 0, body).ok_or("unparsable cell")?;
        let sendme = msg
            .decode::<Sendme>()
            .map_err(|e| e.to_string())?
            .into_msg();
        let tag = sendme
            .into_sendme_tag()
            .ok_or_else(|| "missing tag on circuit sendme".to_string())?;
        let signals = CongestionSignals::new(channel_blocked, channel_outbound_cells as usize);
        self.inner
            .note_sendme_received(&self.time, tag, signals)
            .map_err(|e| e.to_string())
    }

    pub fn view(&self) -> CcView {
        let cwnd = self.inner.cwnd();
        let rtt = self.inner.rtt();
        let us = |d: Option<Duration>| d.map(|d| u64::try_from(d.as_micros()).unwrap());
        CcView {
            can_send: self.inner.can_send(),
            slow_start: self.inner.state().in_slow_start(),
            cwnd_cells: cwnd.map(|c| c.get()),
            cwnd_full: cwnd.map(|c| c.is_full()),
            inflight_cells: self.inner.inflight(),
            send_window_cells: self.inner.send_window(),
            ewma_us: us(rtt.ewma_rtt()),
            min_us: us(rtt.min_rtt()),
            max_us: us(rtt.max_rtt()),
            clock_stalled: rtt.clock_stalled(),
        }
    }
}

fn encode<B: tor_cell::relaycell::msg::Body>(body: B) -> Vec<u8> {
    let mut out = Vec::new();
    body.encode_onto(&mut out).unwrap();
    out
}

fn rate_to_config(rate: StreamRateLimit) -> RateLimitedWriterConfig {
    let rate = rate.bytes_per_sec();
    RateLimitedWriterConfig {
        rate,
        burst: rate,
        wake_when_bytes_available: NonZero::new(200).expect("200 != 0"),
    }
}

type RateConfigStream =
    Map<Fuse<watch::Receiver<StreamRateLimit>>, fn(StreamRateLimit) -> RateLimitedWriterConfig>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Admission {
    Bytes(u64),
    RetryAtUs(u64),
    Blocked,
}

pub struct Flow {
    clock: Clock,
    ctrl: StreamFlowCtrl,
    drain_requests: NotifyReceiver<DrainRateRequest>,
    writer: Pin<Box<DynamicRateLimitedWriter<Sink, RateConfigStream, Clock>>>,
}

impl Flow {
    pub fn new(params: &Params, clock: &Clock, now_us: u64) -> Self {
        clock.set_us(now_us);
        let uses_stream_sendme = CongestionControl::new(&params.ccontrol).uses_stream_sendme();
        let (rate_limit_tx, rate_limit_rx) = watch::channel_with(StreamRateLimit::MAX);
        let mut drain_rate_request_tx = NotifySender::new_typed();
        let drain_requests = drain_rate_request_tx.subscribe();
        let ctrl = if uses_stream_sendme {
            StreamFlowCtrl::new_window(StreamSendWindow::new(500))
        } else {
            StreamFlowCtrl::new_xon_xoff(
                Arc::new(params.flow_ctrl.clone()),
                WithSidechannelMitigations::Enabled,
                rate_limit_tx,
                drain_rate_request_tx,
            )
        };
        let initial_rate: StreamRateLimit = *rate_limit_rx.borrow();
        let updates: RateConfigStream = rate_limit_rx.fuse().map(rate_to_config as fn(_) -> _);
        let writer = RateLimitedWriter::new(
            futures::io::sink(),
            &rate_to_config(initial_rate),
            clock.clone(),
        );
        Self {
            clock: clock.clone(),
            ctrl,
            drain_requests,
            writer: Box::pin(DynamicRateLimitedWriter::new(writer, updates)),
        }
    }

    pub fn can_send_data(&self) -> bool {
        self.ctrl.can_send(&Data::new(&[0]).unwrap())
    }

    pub fn data_sent(&mut self, payload_bytes: u16) -> Result<(), String> {
        let data = Data::new(&vec![0; usize::from(payload_bytes)]).map_err(|e| e.to_string())?;
        self.ctrl
            .about_to_send(&AnyRelayMsg::Data(data))
            .map_err(|e| e.to_string())
    }

    fn incoming(&mut self, cmd: RelayCmd, data: &[u8]) -> Result<(), String> {
        let msg = unparsed(cmd, 1, data).ok_or("unparsable cell")?;
        match cmd {
            RelayCmd::SENDME => self.ctrl.put_for_incoming_sendme(msg),
            RelayCmd::XON => self.ctrl.handle_incoming_xon(msg),
            _ => self.ctrl.handle_incoming_xoff(msg),
        }
        .map_err(|e| e.to_string())
    }

    pub fn sendme_received(&mut self, data: &[u8]) -> Result<(), String> {
        self.incoming(RelayCmd::SENDME, data)
    }

    pub fn xon_received(&mut self, data: &[u8]) -> Result<(), String> {
        self.incoming(RelayCmd::XON, data)
    }

    pub fn xoff_received(&mut self, data: &[u8]) -> Result<(), String> {
        self.incoming(RelayCmd::XOFF, data)
    }

    pub fn maybe_xoff(&mut self, buffered_bytes: u64) -> Result<Option<Vec<u8>>, String> {
        let buffer_len = usize::try_from(buffered_bytes).unwrap();
        let xoff: Option<Xoff> = self
            .ctrl
            .maybe_send_xoff(buffer_len)
            .map_err(|e| e.to_string())?;
        Ok(xoff.map(encode))
    }

    pub fn maybe_xon(
        &mut self,
        kbytes_per_s: u32,
        buffered_bytes: u64,
    ) -> Result<Option<Vec<u8>>, String> {
        let rate = NonZero::new(kbytes_per_s).map_or(XonKBpsEwma::Unlimited, XonKBpsEwma::Limited);
        let buffer_len = usize::try_from(buffered_bytes).unwrap();
        let xon: Option<Xon> = self
            .ctrl
            .maybe_send_xon(rate, buffer_len)
            .map_err(|e| e.to_string())?;
        Ok(xon.map(encode))
    }

    pub fn drain_requested(&mut self) -> bool {
        let waker = futures::task::noop_waker();
        let mut cx = Context::from_waker(&waker);
        let mut requested = false;
        while let Poll::Ready(Some(_)) = Pin::new(&mut self.drain_requests).poll_next(&mut cx) {
            requested = true;
        }
        requested
    }

    pub fn admit(&mut self, now_us: u64, wanted_bytes: u64) -> Admission {
        self.clock.set_us(now_us);
        let waker = futures::task::noop_waker();
        let mut cx = Context::from_waker(&waker);
        let buf = vec![0; usize::try_from(wanted_bytes).unwrap()];
        let _ = self.clock.take_sleep();
        match self.writer.as_mut().poll_write(&mut cx, &buf) {
            Poll::Ready(Ok(n)) => Admission::Bytes(u64::try_from(n).unwrap()),
            Poll::Ready(Err(e)) => panic!("sink failed: {e}"),
            Poll::Pending => match self.clock.take_sleep() {
                Some(d) => Admission::RetryAtUs(
                    self.clock.now_us() + u64::try_from(d.as_micros()).unwrap(),
                ),
                None => Admission::Blocked,
            },
        }
    }
}
