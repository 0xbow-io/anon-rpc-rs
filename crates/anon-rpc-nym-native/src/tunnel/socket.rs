use std::sync::Arc;
use std::task::{Context, Poll};

use anon_rpc_nym::kind::Kind;
use anon_rpc_nym::link::Address;

use super::{Actor, now};
use crate::bounds::{READS_PER_PASS_MAX, REDIALS_MAX, REDIALS_UNOPENED_MAX};
use crate::dial::{Door, Missed, dial};
use crate::failure::Failure;

impl Actor {
    pub(super) fn dial(&mut self) {
        let entry = self.topology.gateway(&self.gateway);
        let Some(entry) = entry.ok().and_then(|gateway| gateway.entry.as_ref()) else {
            let detail = "the gateway takes no clients";
            return self.end(Failure::nym(Kind::GatewayUnavailable, detail));
        };
        self.door = Some(Door::of(entry));
        let (net, tls) = (Arc::clone(&self.net), Arc::clone(&self.tls));
        self.dialing = Some(dial(net, tls, Door::of(entry)));
    }

    pub(super) fn lost_link(&mut self, kind: Kind) {
        self.socket = None;
        if self.linked && self.acks() > self.acks_at_link {
            self.redials = 0;
        }
        let retry = matches!(kind, Kind::GatewayUnavailable | Kind::LocalNetworkError);
        if !retry || !self.may_redial() {
            return self.end(Failure::nym(kind, "the gateway session ended"));
        }
        self.redials += 1;
        self.dial();
    }

    pub(super) fn poll_dialing(&mut self, cx: &mut Context<'_>) -> bool {
        let Some(dialing) = &mut self.dialing else {
            return false;
        };
        let Poll::Ready(dialed) = dialing.as_mut().poll(cx) else {
            return false;
        };
        self.dialing = None;
        let socket = match dialed {
            Ok(socket) => socket,
            Err(missed) => {
                self.retry_dial(missed);
                return true;
            }
        };
        let Some(door) = &self.door else {
            self.end(Failure::Closed);
            return true;
        };
        let address = Address {
            host: &door.host,
            port: door.port,
            tls: door.tls,
            identity: self.gateway,
        };
        match self.core.open_link(&address, now(&*self.net)) {
            Ok(()) => self.socket = Some(socket),
            Err(kind) => self.end(Failure::nym(kind, "the gateway address is unusable")),
        }
        true
    }

    fn may_redial(&self) -> bool {
        let most = if self.linked {
            REDIALS_MAX
        } else {
            REDIALS_UNOPENED_MAX
        };
        self.redials < most
    }

    fn retry_dial(&mut self, missed: Missed) {
        let (failure, tried_twice) = match missed {
            Missed::Failed(failure) => (failure, false),
            Missed::Silent(failure) => (failure, !sim_canary!("silent-gateway-dialed-again")),
        };
        if self.may_redial() && (self.linked || !tried_twice) {
            self.redials += 1;
            self.dial();
        } else {
            self.end(failure);
        }
    }

    pub(super) fn poll_socket_read(&mut self, cx: &mut Context<'_>) -> bool {
        for turn in 0..READS_PER_PASS_MAX {
            let Some(socket) = &mut self.socket else {
                return turn > 0;
            };
            let read = match socket.poll_read(cx, &mut self.read_buf) {
                Poll::Pending => return turn > 0,
                Poll::Ready(read) => read.unwrap_or(0),
            };
            let bytes = self.read_buf.get(..read).unwrap_or_default();
            if bytes.is_empty() {
                self.core.drop_link(Kind::GatewayUnavailable);
                return true;
            }
            let (stack, at) = (&mut self.stack, now(&*self.net));
            let received = self.core.receive(bytes, at, |packet| {
                if let Some(stack) = stack {
                    let _ = stack.receive(packet, at.nanos);
                }
            });
            if received.is_err() {
                return true;
            }
        }
        true
    }

    pub(super) fn poll_socket_write(&mut self, cx: &mut Context<'_>) -> bool {
        let Some(socket) = &mut self.socket else {
            return false;
        };
        let output = self.core.output();
        if output.is_empty() {
            return false;
        }
        match socket.poll_write(cx, output) {
            Poll::Pending => false,
            Poll::Ready(Ok(len)) if len > 0 => {
                self.core.wrote(len);
                true
            }
            Poll::Ready(_) => {
                self.core.drop_link(Kind::GatewayUnavailable);
                true
            }
        }
    }
}
