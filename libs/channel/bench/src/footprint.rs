use std::task::{Context, Poll, Waker};

use crate::counting;

const CAPACITY: u32 = 1024;
const QUEUED: u64 = 1024;
const ROUNDS: u64 = 10_000;
const IN_FLIGHT: u64 = 4;

const _: () = assert!(QUEUED <= CAPACITY as u64 && IN_FLIGHT <= QUEUED);

pub(crate) struct Footprint {
    pub(crate) channel: u64,
    pub(crate) full: u64,
    pub(crate) settled: u64,
}

impl Footprint {
    #[expect(clippy::cast_precision_loss, reason = "byte counts far below 2^52")]
    pub(crate) fn per_message(&self) -> f64 {
        self.full.saturating_sub(self.channel) as f64 / QUEUED as f64
    }
}

fn since(before: u64) -> u64 {
    counting::live().saturating_sub(before)
}

pub(crate) fn ours() -> Footprint {
    let before = counting::live();
    let (mut sender, mut receiver) = channel::mpsc::channel::<u64>(CAPACITY);
    let channel = since(before);
    let mut context = Context::from_waker(Waker::noop());
    let mut send = |value| {
        let sent = sender.poll_send(&mut Some(value), &mut Context::from_waker(Waker::noop()));
        assert_eq!(sent, Poll::Ready(Ok(())));
    };
    let mut receive = |value| {
        assert_eq!(receiver.poll_recv(&mut context), Poll::Ready(Some(value)));
    };
    (0..QUEUED).for_each(&mut send);
    let full = since(before);
    (0..QUEUED).for_each(&mut receive);
    for round in 0..ROUNDS {
        (0..IN_FLIGHT).for_each(|value| send(round * IN_FLIGHT + value));
        (0..IN_FLIGHT).for_each(|value| receive(round * IN_FLIGHT + value));
    }
    Footprint {
        channel,
        full,
        settled: since(before),
    }
}

pub(crate) fn tokio() -> Footprint {
    let before = counting::live();
    let (sender, mut receiver) = tokio::sync::mpsc::channel::<u64>(CAPACITY as usize);
    let channel = since(before);
    let mut send = |value| sender.try_send(value).expect("the queue has room");
    let mut receive = |value| assert_eq!(receiver.try_recv(), Ok(value));
    (0..QUEUED).for_each(&mut send);
    let full = since(before);
    (0..QUEUED).for_each(&mut receive);
    for round in 0..ROUNDS {
        (0..IN_FLIGHT).for_each(|value| send(round * IN_FLIGHT + value));
        (0..IN_FLIGHT).for_each(|value| receive(round * IN_FLIGHT + value));
    }
    Footprint {
        channel,
        full,
        settled: since(before),
    }
}

pub(crate) fn futures() -> Footprint {
    let before = counting::live();
    let (mut sender, mut receiver) = futures_channel::mpsc::channel::<u64>(CAPACITY as usize);
    let channel = since(before);
    let mut send = |value| sender.try_send(value).expect("the queue has room");
    let mut receive = |value| assert_eq!(receiver.try_recv().ok(), Some(value));
    (0..QUEUED).for_each(&mut send);
    let full = since(before);
    (0..QUEUED).for_each(&mut receive);
    for round in 0..ROUNDS {
        (0..IN_FLIGHT).for_each(|value| send(round * IN_FLIGHT + value));
        (0..IN_FLIGHT).for_each(|value| receive(round * IN_FLIGHT + value));
    }
    Footprint {
        channel,
        full,
        settled: since(before),
    }
}

pub(crate) fn report() {
    let rows = [
        ("channel", ours()),
        ("tokio", tokio()),
        ("futures", futures()),
    ];
    for (name, footprint) in &rows {
        println!(
            "{:<14} {name:<8} channel {} B per queued message {:.2} B settled {} B",
            "mpsc-memory",
            footprint.channel,
            footprint.per_message(),
            footprint.settled,
        );
    }
    let [(_, ours), (_, tokio), _] = &rows;
    assert!(
        ours.channel < tokio.channel,
        "a new channel of capacity {CAPACITY} holds {} B, tokio's {} B",
        ours.channel,
        tokio.channel
    );
    assert!(
        ours.per_message() < tokio.per_message(),
        "a queued message holds {:.2} B, tokio's {:.2} B",
        ours.per_message(),
        tokio.per_message()
    );
    assert!(
        ours.settled < tokio.settled,
        "a channel with {IN_FLIGHT} messages in flight holds {} B, tokio's {} B",
        ours.settled,
        tokio.settled
    );
}
