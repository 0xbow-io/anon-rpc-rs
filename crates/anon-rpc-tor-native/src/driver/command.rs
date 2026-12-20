use std::task::{Context, Poll};

use anon_rpc_tor::client::{Input, IsolationKey, RequestId, Target, Transport};
use channel::{mpsc, oneshot};

use super::{Boot, Driver, Open, offer};
use crate::bounds::{BOOT_WAITERS_MAX, COMMANDS_PER_PASS_MAX, OPENS_MAX, SUBSCRIBERS_MAX};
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
                    self.closing = true;
                    return true;
                }
                Poll::Ready(Some(command)) => {
                    progressed = true;
                    self.command(cx, command);
                }
            }
            if self.closing {
                break;
            }
        }
        progressed
    }

    fn command(&mut self, cx: &mut Context<'_>, command: Command) {
        if let Err(failure) = &self.client {
            return refuse(command, failure);
        }
        match command {
            Command::Bootstrap(reply) => self.bootstrap(cx, reply),
            Command::Subscribe(subscriber) => self.subscribe(subscriber),
            Command::Open {
                isolation,
                target,
                mailbox,
                reply,
            } => self.open(cx, isolation, &target, Open { reply, mailbox }),
            Command::Write { stream, bytes } => {
                self.feed(
                    cx,
                    Input::Write {
                        stream,
                        bytes: &bytes,
                    },
                );
            }
            Command::Shutdown { stream } => self.feed(cx, Input::Shutdown { stream }),
            Command::Recover(reply) => {
                self.boot = Boot::Idle;
                self.storage.move_aside(reply);
            }
            Command::Close => self.closing = true,
        }
    }

    fn bootstrap(&mut self, cx: &mut Context<'_>, reply: oneshot::Sender<Result<(), Failure>>) {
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
            self.feed(cx, Input::Bootstrap);
        }
    }

    fn subscribe(&mut self, subscriber: mpsc::Sender<Event>) {
        if self.subscribers.len() >= SUBSCRIBERS_MAX {
            return;
        }
        let latest = match &self.boot {
            Boot::Ready => Some(Event::Ready),
            Boot::Failed(failure) => Some(Event::Blocked(failure.clone())),
            Boot::Idle | Boot::Running => self.last_progress.clone().map(Event::Progress),
        };
        if latest.is_none_or(|event| offer(&subscriber, event)) {
            self.subscribers.push(subscriber);
        }
    }

    fn open(&mut self, cx: &mut Context<'_>, isolation: u64, target: &Target, open: Open) {
        if self.opens.len() >= OPENS_MAX {
            drop(open.reply.send(Err(Failure::Full("pending opens"))));
            return;
        }
        let request = RequestId(self.next_request);
        self.next_request = self.next_request.wrapping_add(1);
        assert!(!self.opens.contains_key(&request));
        self.opens.insert(request, open);
        self.feed(
            cx,
            Input::Open {
                request,
                isolation: IsolationKey(isolation),
                target,
            },
        );
    }
}

fn refuse(command: Command, failure: &Failure) {
    match command {
        Command::Bootstrap(reply) => drop(reply.send(Err(failure.clone()))),
        Command::Open { reply, .. } => drop(reply.send(Err(failure.clone()))),
        Command::Recover(reply) => drop(reply.send(None)),
        Command::Subscribe(subscriber) => drop(offer(&subscriber, Event::Blocked(failure.clone()))),
        Command::Write { .. } | Command::Shutdown { .. } | Command::Close => {}
    }
}

fn canceled<T>(sender: &mut oneshot::Sender<T>) -> bool {
    let mut cx = Context::from_waker(std::task::Waker::noop());
    sender.poll_canceled(&mut cx).is_ready()
}
