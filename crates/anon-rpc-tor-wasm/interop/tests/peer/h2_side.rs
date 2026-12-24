use std::cell::RefCell;
use std::collections::VecDeque;
use std::future::Future;
use std::io;
use std::pin::Pin;
use std::rc::Rc;
use std::task::{Context, Poll, Waker};

use anon_rpc_tor_wasm::sim::burst::{Reply, SENT_CODED, Server, reply_to};
use bytes::Bytes;
use h2::server::{Connection, Handshake, SendResponse};
use h2::{Reason, RecvStream};
use tokio::io::{AsyncRead, AsyncWrite, ReadBuf};

const DRIVE_ROUNDS_MAX: usize = 256;
const CHUNKS_MAX: usize = 1_024;
const REFUSED_AT: u32 = 0;
const FAILED_AT: u32 = 1;

#[derive(Default)]
pub struct Records {
    pub received: Vec<Vec<u8>>,
    pub processed: Vec<Vec<u8>>,
}

#[derive(Default)]
struct Pipe {
    to_server: VecDeque<u8>,
    to_client: Vec<u8>,
}

#[derive(Clone, Default)]
struct End(Rc<RefCell<Pipe>>);

impl AsyncRead for End {
    fn poll_read(
        self: Pin<&mut Self>,
        _: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<io::Result<()>> {
        let mut pipe = self.0.borrow_mut();
        if pipe.to_server.is_empty() {
            return Poll::Pending;
        }
        let take = buf.remaining().min(pipe.to_server.len());
        let bytes: Vec<u8> = pipe.to_server.drain(..take).collect();
        buf.put_slice(&bytes);
        Poll::Ready(Ok(()))
    }
}

impl AsyncWrite for End {
    fn poll_write(
        self: Pin<&mut Self>,
        _: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        self.0.borrow_mut().to_client.extend_from_slice(buf);
        Poll::Ready(Ok(buf.len()))
    }

    fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }

    fn poll_shutdown(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }
}

enum State {
    Handshaking(Pin<Box<Handshake<End, Bytes>>>),
    Ready(Box<Connection<End, Bytes>>),
    Closed,
}

type Handler = Pin<Box<dyn Future<Output = ()>>>;

pub struct H2Side {
    end: End,
    server: Server,
    state: State,
    handlers: Vec<Handler>,
    shared: Rc<RefCell<Records>>,
    streams: u32,
    shut: bool,
}

impl H2Side {
    pub fn new(server: Server) -> Self {
        let end = End::default();
        let handshake = h2::server::Builder::new().handshake::<_, Bytes>(end.clone());
        Self {
            end,
            server,
            state: State::Handshaking(Box::pin(handshake)),
            handlers: Vec::new(),
            shared: Rc::new(RefCell::new(Records::default())),
            streams: 0,
            shut: false,
        }
    }

    pub fn drive(&mut self, plain: &[u8], records: &mut Records) -> Vec<u8> {
        self.end
            .0
            .borrow_mut()
            .to_server
            .extend(plain.iter().copied());
        let mut cx = Context::from_waker(Waker::noop());
        let mut last = None;
        for _ in 0..DRIVE_ROUNDS_MAX {
            self.turn(&mut cx);
            let now = {
                let pipe = self.end.0.borrow();
                (
                    pipe.to_server.len(),
                    pipe.to_client.len(),
                    self.handlers.len(),
                    self.streams,
                )
            };
            if last == Some(now) {
                break;
            }
            last = Some(now);
        }
        let mut shared = self.shared.borrow_mut();
        records.received.append(&mut shared.received);
        records.processed.append(&mut shared.processed);
        core::mem::take(&mut self.end.0.borrow_mut().to_client)
    }

    fn turn(&mut self, cx: &mut Context<'_>) {
        if let State::Handshaking(handshake) = &mut self.state {
            match handshake.as_mut().poll(cx) {
                Poll::Ready(Ok(connection)) => self.state = State::Ready(Box::new(connection)),
                Poll::Ready(Err(_)) => self.state = State::Closed,
                Poll::Pending => return,
            }
        }
        let State::Ready(connection) = &mut self.state else {
            return;
        };
        if self.server == Server::GoAway && !self.shut && !self.shared.borrow().processed.is_empty()
        {
            connection.graceful_shutdown();
            self.shut = true;
        }
        for _ in 0..DRIVE_ROUNDS_MAX {
            match connection.poll_accept(cx) {
                Poll::Ready(Some(Ok((request, respond)))) => {
                    let at = self.streams;
                    self.streams += 1;
                    let asked = request
                        .headers()
                        .get("accept-encoding")
                        .is_some_and(|value| value.as_bytes() == b"gzip");
                    let handler = handle(
                        self.server,
                        (at, asked),
                        request.into_body(),
                        respond,
                        Rc::clone(&self.shared),
                    );
                    self.handlers.push(Box::pin(handler));
                }
                Poll::Ready(Some(Err(_)) | None) => {
                    self.state = State::Closed;
                    break;
                }
                Poll::Pending => break,
            }
        }
        self.handlers
            .retain_mut(|handler| handler.as_mut().poll(cx).is_pending());
    }
}

struct YieldOnce(bool);

impl Future for YieldOnce {
    type Output = ();

    fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            return Poll::Ready(());
        }
        self.0 = true;
        Poll::Pending
    }
}

async fn handle(
    server: Server,
    (at, asked): (u32, bool),
    mut body: RecvStream,
    mut respond: SendResponse<Bytes>,
    shared: Rc<RefCell<Records>>,
) {
    let mut got = Vec::new();
    for _ in 0..CHUNKS_MAX {
        let Some(Ok(chunk)) = body.data().await else {
            break;
        };
        let _ = body.flow_control().release_capacity(chunk.len());
        got.extend_from_slice(&chunk);
    }
    shared.borrow_mut().received.push(got.clone());
    match (server, at) {
        (Server::Mute, _) => return std::future::pending().await,
        (Server::Refuse, REFUSED_AT) => return respond.send_reset(Reason::REFUSED_STREAM),
        (Server::Refuse, FAILED_AT) => {
            shared.borrow_mut().processed.push(got);
            return respond.send_reset(Reason::INTERNAL_ERROR);
        }
        _ => {}
    }
    let Reply {
        coded,
        data,
        reset_at,
    } = reply_to(&got, asked);
    shared.borrow_mut().processed.push(got);
    let mut response = http::Response::builder()
        .status(200)
        .header("content-length", data.len());
    if coded {
        response = response
            .header("content-encoding", "gzip")
            .header(SENT_CODED, "gzip");
    }
    let response = response.body(()).expect("a response head");
    let Ok(mut send) = respond.send_response(response, false) else {
        return;
    };
    let Some(at) = reset_at else {
        let _ = send.send_data(Bytes::from(data), true);
        return;
    };
    let mut data = Bytes::from(data);
    let _ = send.send_data(data.split_to(at), false);
    YieldOnce(false).await;
    send.send_reset(Reason::INTERNAL_ERROR);
}
