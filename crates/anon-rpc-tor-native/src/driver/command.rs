use std::task::{Context, Poll};

use anon_rpc_tor::client::{Input, IsolationKey, RequestId, Target, Transport};
use channel::{mpsc, oneshot};

use super::{Boot, Driver, Open, offer};
use crate::bounds::{
    BOOT_WAITERS_MAX, COMMANDS_PER_PASS_MAX, OPENS_MAX, OWNERS_MAX, SUBSCRIBERS_MAX,
};
use crate::event::Event;
use crate::failure::Failure;
use crate::handle::Command;

impl<T: Transport> Driver<T> {
    pub(super) fn poll_commands(&mut self, cx: &mut Context<'_>) -> bool {
        let mut progressed = false;
        for _ in 0..COMMANDS_PER_PASS_MAX {
            match self.commands.poll_recv(cx) {
                Poll::Pending => break,
                Poll::Ready(None) => {
                    self.flush_and_close();
                    return true;
                }
                Poll::Ready(Some(command)) => {
                    progressed = true;
                    self.command(command);
                }
            }
            if self.closing || self.flush.is_some() {
                break;
            }
        }
        progressed
    }

    fn flush_and_close(&mut self) {
        if self.flush.is_some() {
            return;
        }
        let Ok(client) = &mut self.client else {
            self.closing = true;
            return;
        };
        if !sim_canary!(self.armed, "close-skips-flush") {
            client.save_state();
            self.drain();
        }
        if !sim_canary!(self.armed, "flush-keeps-client-running") {
            self.release();
        }
        self.start_flush();
    }

    pub(super) fn refuse_commands(&mut self, cx: &mut Context<'_>) {
        for _ in 0..COMMANDS_PER_PASS_MAX {
            match self.commands.poll_recv(cx) {
                Poll::Ready(Some(Command::Close(reply)))
                    if self.closers.len() < BOOT_WAITERS_MAX =>
                {
                    self.closers.push(reply);
                }
                Poll::Ready(Some(command)) if sim_canary!(self.armed, "flush-serves-commands") => {
                    self.command(command);
                }
                Poll::Ready(Some(command)) => refuse(command, &Failure::Closed),
                Poll::Ready(None) | Poll::Pending => return,
            }
        }
        cx.waker().wake_by_ref();
    }

    fn command(&mut self, command: Command) {
        if let Err(failure) = &self.client {
            return refuse(command, failure);
        }
        match command {
            Command::Bootstrap(reply) => self.bootstrap(reply),
            Command::BootWaiting(reply) => drop(reply.send(self.boot_waiting())),
            Command::Subscribe(subscriber, owner) => self.subscribe(subscriber, owner),
            Command::Open {
                isolation,
                owner,
                target,
                mailbox,
                reply,
            } => {
                self.own(isolation, owner);
                self.open(isolation, &target, Open { reply, mailbox });
            }
            Command::Write { stream, bytes } => {
                self.wrote(stream, bytes.len());
                self.feed(Input::Write {
                    stream,
                    bytes: &bytes,
                });
            }
            Command::Shutdown { stream } => self.feed(Input::Shutdown { stream }),
            Command::Recover(reply) => {
                self.boot = Boot::Idle;
                self.storage.move_aside(reply);
            }
            Command::Close(reply) => {
                if self.closers.len() < BOOT_WAITERS_MAX {
                    self.closers.push(reply);
                }
                self.flush_and_close();
            }
        }
    }

    fn boot_waiting(&self) -> Option<Failure> {
        if sim_canary!(self.armed, "boot-waiting-unanswered") {
            return None;
        }
        let (kind, detail) = self.client.as_ref().ok()?.boot_waiting()?;
        Some(Failure::Tor {
            kind,
            detail: detail.into(),
        })
    }

    fn bootstrap(&mut self, reply: oneshot::Sender<Result<(), Failure>>) {
        if self.boot == Boot::Ready {
            drop(reply.send(Ok(())));
            return;
        }
        self.waiters.retain_mut(|waiter| !canceled(waiter));
        if self.waiters.len() >= BOOT_WAITERS_MAX {
            drop(reply.send(Err(Failure::Full("bootstrap waiters"))));
            return;
        }
        self.waiters.push(reply);
        if self.boot != Boot::Running {
            self.boot = Boot::Running;
            self.feed(Input::Bootstrap);
        }
    }

    fn own(&mut self, isolation: u64, owner: u64) {
        if self.owners.len() >= OWNERS_MAX && !self.owners.contains_key(&isolation) {
            self.owners.pop_first();
        }
        self.owners.insert(isolation, owner);
    }

    fn subscribe(&mut self, subscriber: mpsc::Sender<Event>, owner: u64) {
        if self.subscribers.len() >= SUBSCRIBERS_MAX {
            return;
        }
        let latest = match &self.boot {
            Boot::Ready => Some(Event::Ready),
            Boot::Failed(failure) => Some(Event::Blocked(failure.clone())),
            Boot::Idle | Boot::Running => self.last_progress.clone().map(Event::Progress),
        };
        if latest.is_none_or(|event| offer(&subscriber, event)) {
            self.subscribers.push((subscriber, owner));
        }
    }

    fn open(&mut self, isolation: u64, target: &Target, open: Open) {
        if self.opens.len() >= OPENS_MAX {
            drop(open.reply.send(Err(Failure::Full("pending opens"))));
            return;
        }
        let request = RequestId(self.next_request);
        self.next_request = self.next_request.wrapping_add(1);
        assert!(!self.opens.contains_key(&request));
        self.opens.insert(request, open);
        self.feed(Input::Open {
            request,
            isolation: IsolationKey(isolation),
            target,
        });
    }
}

fn refuse(command: Command, failure: &Failure) {
    match command {
        Command::Bootstrap(reply) => drop(reply.send(Err(failure.clone()))),
        Command::Open { reply, .. } => drop(reply.send(Err(failure.clone()))),
        Command::Recover(reply) => drop(reply.send(None)),
        Command::BootWaiting(reply) => drop(reply.send(None)),
        Command::Subscribe(subscriber, _) => {
            let _ = offer(&subscriber, Event::Blocked(failure.clone()));
        }
        Command::Write { .. } | Command::Shutdown { .. } | Command::Close(_) => {}
    }
}

fn canceled<T>(sender: &mut oneshot::Sender<T>) -> bool {
    let mut cx = Context::from_waker(std::task::Waker::noop());
    sender.poll_canceled(&mut cx).is_ready()
}
