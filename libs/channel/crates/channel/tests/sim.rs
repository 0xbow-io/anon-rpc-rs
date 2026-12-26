use std::collections::BTreeSet;
use std::future::{Future, poll_fn};
use std::sync::Arc;
use std::sync::mpsc::{SyncSender, sync_channel};
use std::task::{Context, Poll, Wake, Waker};

use channel::mpsc::SENDERS_MAX;
use channel::{mpsc, oneshot};
use poll_loop::Net;
use poll_loop::sim::World;

const SEEDS: &[u64] = &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
const PRODUCERS_MIN: u32 = 2;
const PRODUCERS_MAX: u32 = 4;
const SENDS_MIN: u32 = 3;
const SENDS_MAX: u32 = 6;
const CAPACITY_MAX: u32 = 4;
const SLEEP_MS_MAX: u32 = 5;
const RACE_DEADLINE_MS_MAX: u32 = 8;
const LATE_MS: u32 = 1_000;
const PAIRS: u32 = 8;
const PAIR_MODES: u32 = 4;
const PARKED_SENDERS: u32 = 2;
const LOG_EVENTS_MAX: u32 = 512;
const HUNT_FROM: u64 = 1_000;
const HUNT_COUNT: u64 = 256;

const _: () = assert!(PRODUCERS_MIN > 0 && PRODUCERS_MIN <= PRODUCERS_MAX);
const _: () = assert!(PRODUCERS_MAX < SENDERS_MAX);
const _: () = assert!(SENDS_MIN > 0 && SENDS_MIN <= SENDS_MAX);
const _: () = assert!(CAPACITY_MAX >= 2);
const _: () = assert!(PRODUCERS_MIN * SENDS_MIN > CAPACITY_MAX);
const _: () = assert!(PAIRS.is_multiple_of(PAIR_MODES));
const _: () = assert!(LATE_MS > PRODUCERS_MAX * SENDS_MAX * (SLEEP_MS_MAX + 1));
const _: () =
    assert!(LOG_EVENTS_MAX >= 2 * (2 * PRODUCERS_MAX * SENDS_MAX + PRODUCERS_MAX + 2) + 3 * PAIRS);

macro_rules! sim_canary {
    ($armed:expr, $name:literal) => {
        $armed == Some($name)
    };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Canary {
    name: &'static str,
    sentence: &'static str,
}

const CANARIES: &[Canary] = &[
    Canary {
        name: "consumer-loses-its-last-item",
        sentence: "The draining consumer discards its last item without recording it.",
    },
    Canary {
        name: "consumer-duplicates-an-item",
        sentence: "The draining consumer records its first item twice.",
    },
    Canary {
        name: "consumer-wake-lost",
        sentence: "The draining consumer polls with a waker that does nothing.",
    },
    Canary {
        name: "closed-send-recorded-as-sent",
        sentence: "A producer records a send that returned Closed as delivered.",
    },
    Canary {
        name: "canceled-wake-lost",
        sentence: "A oneshot sender waits for the cancel with a waker that does nothing.",
    },
    Canary {
        name: "lane-built-one-larger",
        sentence: "Each lane's queue holds one value more than its plan says.",
    },
    Canary {
        name: "sender-drop-recorded-late",
        sentence: "A producer records its sender's drop long after the drop.",
    },
    Canary {
        name: "oneshot-value-altered",
        sentence: "A oneshot receiver records one more than the value it got.",
    },
    Canary {
        name: "parked-waker-woken-after-drop",
        sentence: "The parked receiver's task wakes its waker after it drops the receiver.",
    },
];

fn arm(name: &str) -> Option<&'static str> {
    CANARIES
        .iter()
        .find(|canary| canary.name == name)
        .map(|canary| canary.name)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Lane {
    Drained,
    Closing,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Item {
    producer: u32,
    seq: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
    Sent {
        delivered: bool,
        returned: Option<u32>,
    },
    SenderDropped,
    CancelSeen,
    Got(Option<u32>),
    ReceiverDropped,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Event {
    Sent {
        lane: Lane,
        item: Item,
        closed: bool,
        kept: bool,
        waited: bool,
    },
    Received {
        lane: Lane,
        item: Item,
    },
    Ended {
        lane: Lane,
    },
    ReceiverDropped {
        lane: Lane,
    },
    SenderDropped {
        lane: Lane,
        producer: u32,
    },
    Pair {
        pair: u32,
        step: Step,
    },
    Parked(Parked),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Parked {
    Waiting,
    ReceiverDropped,
    SenderDropped,
    Woken,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LanePlan {
    lane: Lane,
    capacity: u32,
    producers: u32,
    sends: u32,
    drop_after: Option<u32>,
    shared: bool,
}

impl LanePlan {
    fn total(&self) -> u32 {
        self.producers * self.sends
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Verdict {
    Pass,
    Fail(String),
    Inconclusive(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Outcome {
    verdict: Verdict,
    digest: u64,
    plans: [LanePlan; 2],
    events: Vec<Event>,
}

#[derive(Clone)]
struct Rig {
    net: Arc<dyn Net>,
    log: SyncSender<Event>,
    armed: Option<&'static str>,
}

impl Rig {
    fn record(&self, event: Event) {
        assert!(
            self.log.try_send(event).is_ok(),
            "the log holds every event of a run"
        );
    }

    fn draw(&self, bound: u32) -> u32 {
        draw(&*self.net, bound)
    }

    async fn nap(&self, floor_ms: u32) {
        let nap_ms = u64::from(floor_ms + self.draw(SLEEP_MS_MAX + 1));
        let slept = self.net.sleep_until_ms(self.net.now_ms() + nap_ms).await;
        assert!(slept.is_ok(), "a run stays under the world's timer bound");
    }
}

fn draw(net: &dyn Net, bound: u32) -> u32 {
    assert!(bound > 0, "a draw has at least one outcome");
    let mut bytes = [0_u8; 8];
    assert!(net.fill_entropy(&mut bytes).is_ok(), "the world's entropy");
    let drawn = u64::from_le_bytes(bytes) % u64::from(bound);
    u32::try_from(drawn).unwrap_or(0)
}

fn plan_lane(net: &dyn Net, lane: Lane, small: bool) -> LanePlan {
    let capacity = if small {
        1
    } else {
        2 + draw(net, CAPACITY_MAX - 1)
    };
    let producers = PRODUCERS_MIN + draw(net, PRODUCERS_MAX - PRODUCERS_MIN + 1);
    let sends = SENDS_MIN + draw(net, SENDS_MAX - SENDS_MIN + 1);
    let drop_after = match lane {
        Lane::Drained => None,
        Lane::Closing => Some(draw(net, producers * sends - capacity)),
    };
    LanePlan {
        lane,
        capacity,
        producers,
        sends,
        drop_after,
        shared: draw(net, 2) == 0,
    }
}

fn spawn(
    rig: &Rig,
    joins: &mut Vec<oneshot::Receiver<()>>,
    task: impl Future<Output = ()> + Send + 'static,
) {
    let (finished, joined) = oneshot::channel();
    let spawned = rig.net.spawn(Box::pin(async move {
        task.await;
        finished.send(()).ok();
    }));
    assert!(spawned.is_ok(), "a run stays under the world's task bound");
    joins.push(joined);
}

enum Feed {
    Own(mpsc::Sender<Item>),
    Shared(Arc<mpsc::Sender<Item>>),
}

async fn produce(rig: Rig, mut feed: Feed, lane: Lane, producer: u32, sends: u32) {
    for seq in 0..sends {
        rig.nap(u32::from(seq == 0)).await;
        let item = Item { producer, seq };
        let mut value = Some(item);
        let mut waited = false;
        let mut per_send;
        let sender = match &mut feed {
            Feed::Own(sender) => sender,
            Feed::Shared(shared) => {
                per_send = (**shared).clone();
                &mut per_send
            }
        };
        let sent = poll_fn(|context| {
            let polled = sender.poll_send(&mut value, context);
            waited |= polled.is_pending();
            polled
        })
        .await;
        let closed = sent.is_err() && !sim_canary!(rig.armed, "closed-send-recorded-as-sent");
        rig.record(Event::Sent {
            lane,
            item,
            closed,
            kept: value.is_some(),
            waited,
        });
    }
    drop(feed);
    if sim_canary!(rig.armed, "sender-drop-recorded-late") {
        rig.nap(LATE_MS).await;
    }
    rig.record(Event::SenderDropped { lane, producer });
}

async fn drain(rig: Rig, mut receiver: mpsc::Receiver<Item>, plan: LanePlan) {
    let wake_lost = sim_canary!(rig.armed, "consumer-wake-lost");
    for round in 0..=plan.total() {
        if round > 0 {
            rig.nap(0).await;
        }
        let arrival = poll_fn(|context| {
            if wake_lost {
                receiver.poll_recv(&mut Context::from_waker(Waker::noop()))
            } else {
                receiver.poll_recv(context)
            }
        })
        .await;
        let Some(item) = arrival else {
            rig.record(Event::Ended { lane: plan.lane });
            return;
        };
        if round + 1 == plan.total() && sim_canary!(rig.armed, "consumer-loses-its-last-item") {
            continue;
        }
        rig.record(Event::Received {
            lane: plan.lane,
            item,
        });
        if round == 0 && sim_canary!(rig.armed, "consumer-duplicates-an-item") {
            rig.record(Event::Received {
                lane: plan.lane,
                item,
            });
        }
    }
}

async fn close_early(rig: Rig, mut receiver: mpsc::Receiver<Item>, lane: Lane, drop_after: u32) {
    for round in 0..drop_after {
        if round > 0 {
            rig.nap(0).await;
        }
        let Some(item) = receiver.recv().await else {
            rig.record(Event::Ended { lane });
            return;
        };
        rig.record(Event::Received { lane, item });
    }
    rig.nap(0).await;
    drop(receiver);
    rig.record(Event::ReceiverDropped { lane });
}

fn spawn_lane(rig: &Rig, plan: LanePlan, joins: &mut Vec<oneshot::Receiver<()>>) {
    let built = u32::from(sim_canary!(rig.armed, "lane-built-one-larger"));
    let (sender, receiver) = mpsc::channel(plan.capacity + built);
    match plan.drop_after {
        None => spawn(rig, joins, drain(rig.clone(), receiver, plan)),
        Some(drop_after) => spawn(
            rig,
            joins,
            close_early(rig.clone(), receiver, plan.lane, drop_after),
        ),
    }
    let shared = plan.shared.then(|| Arc::new(sender.clone()));
    for producer in 0..plan.producers {
        let feed = shared.as_ref().map_or_else(
            || Feed::Own(sender.clone()),
            |shared| Feed::Shared(Arc::clone(shared)),
        );
        let task = produce(rig.clone(), feed, plan.lane, producer, plan.sends);
        spawn(rig, joins, task);
    }
    drop(shared);
}

fn pair_value(pair: u32) -> u32 {
    pair * 7_919 + 1
}

async fn send_after(rig: Rig, pair: u32, sender: oneshot::Sender<u32>) {
    rig.nap(1).await;
    send_pair(&rig, pair, sender);
}

fn send_pair(rig: &Rig, pair: u32, sender: oneshot::Sender<u32>) {
    let sent = sender.send(pair_value(pair));
    let step = Step::Sent {
        delivered: sent.is_ok(),
        returned: sent.err(),
    };
    rig.record(Event::Pair { pair, step });
}

async fn drop_sender_after(rig: Rig, pair: u32, sender: oneshot::Sender<u32>) {
    rig.nap(1).await;
    drop(sender);
    rig.record(Event::Pair {
        pair,
        step: Step::SenderDropped,
    });
}

async fn cancel_then_send(rig: Rig, pair: u32, mut sender: oneshot::Sender<u32>) {
    let wake_lost = sim_canary!(rig.armed, "canceled-wake-lost");
    poll_fn(|context| {
        if wake_lost {
            sender.poll_canceled(&mut Context::from_waker(Waker::noop()))
        } else {
            sender.poll_canceled(context)
        }
    })
    .await;
    rig.record(Event::Pair {
        pair,
        step: Step::CancelSeen,
    });
    send_pair(&rig, pair, sender);
}

async fn race(rig: Rig, pair: u32, mut sender: oneshot::Sender<u32>) {
    rig.nap(1).await;
    let deadline_ms = rig.net.now_ms() + u64::from(rig.draw(RACE_DEADLINE_MS_MAX + 1));
    let mut sleep = rig.net.sleep_until_ms(deadline_ms);
    let canceled = poll_fn(|context| {
        if sender.poll_canceled(context).is_ready() {
            return Poll::Ready(true);
        }
        sleep.as_mut().poll(context).map(|_| false)
    })
    .await;
    drop(sleep);
    if canceled {
        rig.record(Event::Pair {
            pair,
            step: Step::CancelSeen,
        });
    }
    send_pair(&rig, pair, sender);
}

async fn await_value(rig: Rig, pair: u32, receiver: oneshot::Receiver<u32>) {
    let altered = u32::from(sim_canary!(rig.armed, "oneshot-value-altered"));
    let got = receiver.await.ok().map(|value| value + altered);
    rig.record(Event::Pair {
        pair,
        step: Step::Got(got),
    });
}

async fn drop_receiver_after(rig: Rig, pair: u32, receiver: oneshot::Receiver<u32>) {
    rig.nap(1).await;
    drop(receiver);
    rig.record(Event::Pair {
        pair,
        step: Step::ReceiverDropped,
    });
}

struct Watch(SyncSender<Event>);

impl Wake for Watch {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        let _ = self.0.try_send(Event::Parked(Parked::Woken));
    }
}

async fn drop_parked_sender(rig: Rig, sender: mpsc::Sender<u32>) {
    rig.nap(0).await;
    drop(sender);
    rig.record(Event::Parked(Parked::SenderDropped));
}

async fn drop_parked(rig: Rig, receiver: mpsc::Receiver<u32>, waker: Waker) {
    rig.nap(0).await;
    drop(receiver);
    rig.record(Event::Parked(Parked::ReceiverDropped));
    if sim_canary!(rig.armed, "parked-waker-woken-after-drop") {
        waker.wake_by_ref();
    }
}

fn spawn_parked(rig: &Rig, joins: &mut Vec<oneshot::Receiver<()>>) {
    let (sender, mut receiver) = mpsc::channel(1);
    let waker = Waker::from(Arc::new(Watch(rig.log.clone())));
    let parked = receiver.poll_recv(&mut Context::from_waker(&waker));
    assert!(
        parked.is_pending(),
        "the parked receiver waits on an empty queue"
    );
    rig.record(Event::Parked(Parked::Waiting));
    for _ in 1..PARKED_SENDERS {
        spawn(rig, joins, drop_parked_sender(rig.clone(), sender.clone()));
    }
    spawn(rig, joins, drop_parked_sender(rig.clone(), sender));
    spawn(rig, joins, drop_parked(rig.clone(), receiver, waker));
}

fn position(events: &[Event], wanted: Parked) -> Option<usize> {
    events
        .iter()
        .rposition(|event| *event == Event::Parked(wanted))
}

fn judge_parked(events: &[Event]) -> Result<(), String> {
    if position(events, Parked::Woken) > position(events, Parked::ReceiverDropped) {
        return Err("a dropped receiver's waker was woken".to_owned());
    }
    Ok(())
}

fn last_sender_after_receiver(outcome: &Outcome) -> bool {
    position(&outcome.events, Parked::SenderDropped)
        > position(&outcome.events, Parked::ReceiverDropped)
}

fn spawn_pair(rig: &Rig, pair: u32, joins: &mut Vec<oneshot::Receiver<()>>) {
    let (sender, receiver) = oneshot::channel();
    let tasks = rig.clone();
    match pair % PAIR_MODES {
        0 => {
            spawn(rig, joins, send_after(tasks.clone(), pair, sender));
            spawn(rig, joins, await_value(tasks, pair, receiver));
        }
        1 => {
            spawn(rig, joins, drop_sender_after(tasks.clone(), pair, sender));
            spawn(rig, joins, await_value(tasks, pair, receiver));
        }
        2 => {
            spawn(rig, joins, cancel_then_send(tasks.clone(), pair, sender));
            spawn(rig, joins, drop_receiver_after(tasks, pair, receiver));
        }
        _ => {
            spawn(rig, joins, race(tasks.clone(), pair, sender));
            spawn(rig, joins, drop_receiver_after(tasks, pair, receiver));
        }
    }
}

async fn join(joins: Vec<oneshot::Receiver<()>>) -> bool {
    let mut every = true;
    for joined in joins {
        every &= joined.await.is_ok();
    }
    every
}

fn run(seed: u64, armed: Option<&'static str>) -> Outcome {
    let world = World::new(seed);
    let net = world.net();
    let log_events_max = usize::try_from(LOG_EVENTS_MAX).unwrap_or(0);
    let (log, logged) = sync_channel(log_events_max);
    let rig = Rig { net, log, armed };
    let small_drained = seed.is_multiple_of(2);
    let plans = [
        plan_lane(&*rig.net, Lane::Drained, small_drained),
        plan_lane(&*rig.net, Lane::Closing, !small_drained),
    ];
    let mut joins = Vec::new();
    for plan in plans {
        spawn_lane(&rig, plan, &mut joins);
    }
    for pair in 0..PAIRS {
        spawn_pair(&rig, pair, &mut joins);
    }
    spawn_parked(&rig, &mut joins);
    drop(rig);
    let joined = world.block_on(join(joins));
    let events: Vec<Event> = logged.try_iter().collect();
    let verdict = match joined {
        Err(error) => Verdict::Fail(error.to_string()),
        Ok(false) => Verdict::Fail("a task ended without reporting".to_owned()),
        Ok(true) => judge(&plans, &events),
    };
    if std::env::var_os("SIM_TRACE").is_some() {
        for event in &events {
            eprintln!("sim {seed}: {event:?}");
        }
    }
    Outcome {
        verdict,
        digest: world.digest(),
        plans,
        events,
    }
}

struct Tally {
    sent: Vec<u32>,
    delivered: Vec<u32>,
    received: Vec<u32>,
    senders_dropped: Vec<bool>,
    receiver_dropped: bool,
    ended: bool,
}

fn slot(counts: &mut [u32], producer: u32) -> Result<&mut u32, String> {
    usize::try_from(producer)
        .ok()
        .and_then(|index| counts.get_mut(index))
        .ok_or_else(|| format!("producer {producer} isn't in the plan"))
}

impl Tally {
    fn new(plan: &LanePlan) -> Self {
        let producers = usize::try_from(plan.producers).unwrap_or(0);
        Self {
            sent: vec![0; producers],
            delivered: vec![0; producers],
            received: vec![0; producers],
            senders_dropped: vec![false; producers],
            receiver_dropped: false,
            ended: false,
        }
    }

    fn queued(&self) -> u32 {
        let delivered: u32 = self.delivered.iter().sum();
        let received: u32 = self.received.iter().sum();
        delivered.saturating_sub(received)
    }

    fn sent(
        &mut self,
        plan: &LanePlan,
        item: Item,
        closed: bool,
        kept: bool,
    ) -> Result<(), String> {
        let sent = slot(&mut self.sent, item.producer)?;
        if *sent != item.seq {
            return Err(format!("{item:?} was recorded out of its producer's order"));
        }
        *sent += 1;
        if closed && !self.receiver_dropped {
            return Err(format!(
                "{item:?}: a send returned Closed while the receiver lived"
            ));
        }
        if !closed && self.receiver_dropped {
            return Err(format!(
                "{item:?}: a send succeeded after the receiver dropped"
            ));
        }
        if closed != kept {
            return Err(format!(
                "{item:?}: a send kept its value against its result"
            ));
        }
        if !closed {
            *slot(&mut self.delivered, item.producer)? += 1;
        }
        if self.queued() > plan.capacity {
            return Err(format!(
                "the queue held more than its capacity of {}",
                plan.capacity
            ));
        }
        Ok(())
    }

    fn received(&mut self, item: Item) -> Result<(), String> {
        if self.receiver_dropped || self.ended {
            return Err(format!("{item:?} arrived after the receiver ended"));
        }
        let delivered = *slot(&mut self.delivered, item.producer)?;
        let received = slot(&mut self.received, item.producer)?;
        if item.seq != *received {
            return Err(format!(
                "{item:?} arrived when item {received} was next: lost, duplicated or out of order"
            ));
        }
        if item.seq >= delivered {
            return Err(format!("{item:?} arrived before its send returned"));
        }
        *received += 1;
        Ok(())
    }

    fn ended(&mut self) -> Result<(), String> {
        if self.senders_dropped.iter().any(|dropped| !dropped) {
            return Err("the receiver ended while a sender lived".to_owned());
        }
        if self.received != self.delivered {
            return Err("the receiver ended with items queued".to_owned());
        }
        self.ended = true;
        Ok(())
    }

    fn sender_dropped(&mut self, plan: &LanePlan, producer: u32) -> Result<(), String> {
        if *slot(&mut self.sent, producer)? != plan.sends {
            return Err(format!("producer {producer} dropped before its last send"));
        }
        let index = usize::try_from(producer).unwrap_or(usize::MAX);
        match self.senders_dropped.get_mut(index) {
            Some(dropped) if !*dropped => *dropped = true,
            _ => return Err(format!("producer {producer} dropped twice")),
        }
        Ok(())
    }

    fn finish(&self, plan: &LanePlan) -> Result<(), String> {
        if self.senders_dropped.iter().any(|dropped| !dropped) {
            return Err("a producer never finished".to_owned());
        }
        let received: u32 = self.received.iter().sum();
        let delivered: u32 = self.delivered.iter().sum();
        match plan.drop_after {
            None if !self.ended => Err("the receiver never ended".to_owned()),
            None if received != plan.total() => {
                Err(format!("{received} of {} items arrived", plan.total()))
            }
            Some(_) if !self.receiver_dropped => Err("the receiver never dropped".to_owned()),
            Some(drop_after) if received != drop_after => {
                Err(format!("{received} items arrived, not {drop_after}"))
            }
            Some(_) if delivered == plan.total() => {
                Err("every send succeeded although the receiver dropped early".to_owned())
            }
            _ => Ok(()),
        }
    }
}

fn judge_lane(plan: &LanePlan, events: &[Event]) -> Result<(), String> {
    let mut tally = Tally::new(plan);
    for event in events {
        match *event {
            Event::Sent {
                lane,
                item,
                closed,
                kept,
                ..
            } if lane == plan.lane => tally.sent(plan, item, closed, kept)?,
            Event::Received { lane, item } if lane == plan.lane => tally.received(item)?,
            Event::Ended { lane } if lane == plan.lane => tally.ended()?,
            Event::ReceiverDropped { lane } if lane == plan.lane => tally.receiver_dropped = true,
            Event::SenderDropped { lane, producer } if lane == plan.lane => {
                tally.sender_dropped(plan, producer)?;
            }
            _ => {}
        }
    }
    tally.finish(plan)
}

fn judge_pair(pair: u32, events: &[Event]) -> Result<(), String> {
    let steps: Vec<Step> = events
        .iter()
        .filter_map(|event| match *event {
            Event::Pair { pair: of, step } if of == pair => Some(step),
            _ => None,
        })
        .collect();
    let value = pair_value(pair);
    let delivered = Step::Sent {
        delivered: true,
        returned: None,
    };
    let refused = Step::Sent {
        delivered: false,
        returned: Some(value),
    };
    let allowed = match pair % PAIR_MODES {
        0 => vec![vec![delivered, Step::Got(Some(value))]],
        1 => vec![vec![Step::SenderDropped, Step::Got(None)]],
        2 => vec![vec![Step::ReceiverDropped, Step::CancelSeen, refused]],
        _ => vec![
            vec![delivered, Step::ReceiverDropped],
            vec![Step::ReceiverDropped, Step::CancelSeen, refused],
        ],
    };
    if allowed.contains(&steps) {
        return Ok(());
    }
    Err(format!("oneshot pair {pair} went {steps:?}"))
}

fn judge(plans: &[LanePlan; 2], events: &[Event]) -> Verdict {
    for plan in plans {
        if let Err(reason) = judge_lane(plan, events) {
            return Verdict::Fail(format!("{:?} lane: {reason}", plan.lane));
        }
    }
    for pair in 0..PAIRS {
        if let Err(reason) = judge_pair(pair, events) {
            return Verdict::Fail(reason);
        }
    }
    if let Err(reason) = judge_parked(events) {
        return Verdict::Fail(reason);
    }
    let waited = events
        .iter()
        .any(|event| matches!(event, Event::Sent { waited: true, .. }));
    if !waited {
        return Verdict::Inconclusive("no sender waited on a full queue".to_owned());
    }
    Verdict::Pass
}

fn run_set(armed: Option<&'static str>) -> Vec<(u64, Outcome)> {
    SEEDS.iter().map(|&seed| (seed, run(seed, armed))).collect()
}

fn waited_on(outcomes: &[(u64, Outcome)], wanted: Lane) -> bool {
    outcomes.iter().any(|(_, outcome)| {
        outcome
            .events
            .iter()
            .any(|event| matches!(event, Event::Sent { lane, waited: true, .. } if *lane == wanted))
    })
}

fn shared_waits(outcomes: &[(u64, Outcome)]) -> u32 {
    let mut most = 0;
    for (_, outcome) in outcomes {
        for plan in outcome.plans.iter().filter(|plan| plan.shared) {
            let waits = outcome.events.iter().filter(|event| {
                matches!(event, Event::Sent { lane, waited: true, .. } if *lane == plan.lane)
            });
            most = most.max(u32::try_from(waits.count()).unwrap_or(u32::MAX));
        }
    }
    most
}

fn raced(outcomes: &[(u64, Outcome)], first: Step) -> bool {
    outcomes.iter().any(|(_, outcome)| {
        outcome.events.iter().any(|event| {
            matches!(event, Event::Pair { pair, step }
                if pair % PAIR_MODES == 3 && *step == first)
        })
    })
}

fn judge_set(outcomes: &[(u64, Outcome)]) -> Result<(), String> {
    for (seed, outcome) in outcomes {
        if let Verdict::Fail(reason) = &outcome.verdict {
            return Err(format!("seed {seed}: {reason}"));
        }
    }
    if !outcomes
        .iter()
        .any(|(_, outcome)| outcome.verdict == Verdict::Pass)
    {
        return Err("no seed passed".to_owned());
    }
    for lane in [Lane::Drained, Lane::Closing] {
        if !waited_on(outcomes, lane) {
            return Err(format!("no {lane:?} sender ever waited on a full queue"));
        }
    }
    if shared_waits(outcomes) < 2 {
        return Err("no two sends waited through clones of one shared sender".to_owned());
    }
    let delivered = Step::Sent {
        delivered: true,
        returned: None,
    };
    if !raced(outcomes, delivered) || !raced(outcomes, Step::CancelSeen) {
        return Err("the races never went both ways".to_owned());
    }
    let late = outcomes
        .iter()
        .filter(|(_, outcome)| last_sender_after_receiver(outcome))
        .count();
    if late == 0 || late == outcomes.len() {
        return Err(
            "the parked receiver never dropped both before and after its last sender".to_owned(),
        );
    }
    Ok(())
}

fn capacities(outcomes: &[(u64, Outcome)], lane: Lane) -> BTreeSet<bool> {
    outcomes
        .iter()
        .flat_map(|(_, outcome)| outcome.plans)
        .filter(|plan| plan.lane == lane)
        .map(|plan| plan.capacity == 1)
        .collect()
}

#[test]
fn committed_seeds_pass_and_replay() {
    let first = run_set(None);
    let again = run_set(None);
    assert_eq!(first, again, "a seed replayed differently");
    judge_set(&first).unwrap_or_else(|reason| panic!("{reason}"));
    for lane in [Lane::Drained, Lane::Closing] {
        assert_eq!(
            capacities(&first, lane).len(),
            2,
            "{lane:?} lanes ran at capacity 1 and above"
        );
    }
    let digests: BTreeSet<u64> = first.iter().map(|(_, outcome)| outcome.digest).collect();
    assert_eq!(
        digests.len(),
        SEEDS.len(),
        "the digest tells every seed apart"
    );
    for (seed, outcome) in &first {
        println!(
            "seed {seed}: {:?}, digest {:016x}",
            outcome.verdict, outcome.digest
        );
    }
}

#[test]
fn every_canary_fails_every_committed_seed() {
    let mut uncaught = Vec::new();
    for canary in CANARIES {
        let armed = arm(canary.name).unwrap_or_else(|| panic!("{} is known", canary.name));
        for (seed, outcome) in run_set(Some(armed)) {
            match outcome.verdict {
                Verdict::Fail(reason) => println!("canary {} seed {seed}: {reason}", canary.name),
                _ => uncaught.push((canary.name, seed)),
            }
        }
    }
    assert!(uncaught.is_empty(), "canaries no seed caught: {uncaught:?}");
    assert_eq!(arm("no-such-canary"), None);
}

#[test]
fn the_comparator_sees_a_changed_run() {
    let first = run(1, None);
    assert_eq!(first, run(1, None));
    let mut changed = first.clone();
    changed.digest ^= 1;
    assert_ne!(first, changed);
    let mut reordered = first.clone();
    reordered.events.swap(0, 1);
    assert_ne!(first, reordered);
    assert_ne!(first.digest, run(2, None).digest);
}

#[test]
#[ignore = "a hunt: SIM_FROM and SIM_COUNT pick the seeds, SIM_TRACE prints each event"]
fn hunt() {
    let from: u64 =
        std::env::var("SIM_FROM").map_or(HUNT_FROM, |value| value.parse().expect("SIM_FROM"));
    let count: u64 =
        std::env::var("SIM_COUNT").map_or(HUNT_COUNT, |value| value.parse().expect("SIM_COUNT"));
    let (mut passed, mut inconclusive, mut failed) = (0_u64, 0_u64, Vec::new());
    for seed in from..from + count {
        match run(seed, None).verdict {
            Verdict::Pass => passed += 1,
            Verdict::Inconclusive(_) => inconclusive += 1,
            Verdict::Fail(reason) => failed.push(format!("seed {seed}: {reason}")),
        }
    }
    println!(
        "seeds {from}..{}: {passed} passed, {} failed, {inconclusive} inconclusive",
        from + count,
        failed.len()
    );
    assert!(failed.is_empty(), "{failed:#?}");
}
