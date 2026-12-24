use anon_rpc_tor::client::{Component, Output, RequestId, Transport};
use anon_rpc_tor::kind::Kind;

use super::{Boot, Driver, Feeding};
use crate::event::Event;
use crate::failure::Failure;
use crate::stream::Chunk;

impl<T: Transport> Driver<T> {
    pub(super) fn dispatch(&mut self, output: Output) {
        match output {
            Output::Connect { conn, address } => self.dial(conn, address),
            Output::Send { conn, bytes } => self.send(conn, bytes),
            Output::Close { conn } => self.close(conn),
            Output::WakeAt { now_ms } => self.wake_at(now_ms),
            Output::Load { key } => self.storage.load(key, self.net.now_ms()),
            Output::Store { key, bytes } => self.storage.store(key, bytes, self.net.now_ms()),
            Output::Append {
                key,
                offset_bytes,
                bytes,
            } => {
                let now_ms = self.net.now_ms();
                self.storage.append(key, offset_bytes, bytes, now_ms);
            }
            Output::Progress { text } => {
                self.last_progress = Some(text.clone());
                self.publish(&Event::Progress(text));
            }
            Output::Span(span) => {
                if let (Component::Channel, "open", Feeding::Conn(conn)) =
                    (span.component, span.event, self.feeding)
                {
                    self.linked(conn);
                }
                if !self.subscribers.is_empty() {
                    let scope = span.scope;
                    self.publish_span(scope, span.into());
                }
            }
            Output::Bootstrapped => self.bootstrapped(),
            Output::Opened { request, stream } => self.opened(request, stream),
            Output::Connected { stream } => self.deliver(stream, Chunk::Connected),
            Output::Data { stream, bytes } => self.deliver(stream, Chunk::Data(bytes)),
            Output::Ended { stream, kind } => self.deliver(stream, Chunk::End(kind)),
            Output::Failed {
                request,
                kind,
                detail,
            } => self.failed(request, kind, detail),
        }
    }

    fn wake_at(&mut self, now_ms: u64) {
        if self.timer.is_some() && sim_canary!(self.armed, "wake-dropped") {
            return;
        }
        self.timer = Some(self.net.sleep_until_ms(now_ms));
    }

    fn bootstrapped(&mut self) {
        self.boot = Boot::Ready;
        for waiter in self.waiters.drain(..) {
            drop(waiter.send(Ok(())));
        }
        self.publish(&Event::Ready);
    }

    fn failed(&mut self, request: Option<RequestId>, kind: Kind, detail: String) {
        let failure = Failure::Tor { kind, detail };
        let Some(request) = request else {
            self.boot = Boot::Failed(failure.clone());
            for waiter in self.waiters.drain(..) {
                drop(waiter.send(Err(failure.clone())));
            }
            self.publish(&Event::Blocked(failure));
            return;
        };
        if let Some(open) = self.opens.remove(&request) {
            drop(open.reply.send(Err(failure)));
        }
    }
}
