use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};
use std::task::{Poll, Wake, Waker};

use super::{AtomicWaker, Queue, REGISTERING, WAITING, WAKING, WaitNode, WaitStack, oneshot};

struct Count(AtomicU32);

impl Wake for Count {
    fn wake(self: Arc<Self>) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }
}

fn counted() -> (Arc<Count>, Waker) {
    let count = Arc::new(Count(AtomicU32::new(0)));
    let waker = Waker::from(Arc::clone(&count));
    (count, waker)
}

fn wakes(count: &Count) -> u32 {
    count.0.load(Ordering::Relaxed)
}

#[kani::proof]
fn an_atomic_waker_keeps_the_last_waker_and_wakes_it_once() {
    let (first_count, first) = counted();
    let (second_count, second) = counted();
    let cell = AtomicWaker::new();
    cell.register(&first);
    if kani::any() {
        cell.register(&first);
    }
    let replaced: bool = kani::any();
    if replaced {
        cell.register(&second);
    }
    cell.wake();
    cell.wake();
    assert_eq!(wakes(&first_count), u32::from(!replaced));
    assert_eq!(wakes(&second_count), u32::from(replaced));
}

#[kani::proof]
fn a_wake_during_a_register_reaches_the_registered_waker() {
    let (count, waker) = counted();
    let cell = AtomicWaker::new();
    cell.state.store(REGISTERING, Ordering::Relaxed);
    assert!(cell.take().is_none());
    assert_eq!(cell.state.load(Ordering::Relaxed), REGISTERING | WAKING);
    cell.hold(&waker);
    assert_eq!(wakes(&count), 1);
    assert_eq!(cell.state.load(Ordering::Relaxed), WAITING);
    cell.wake();
    assert_eq!(wakes(&count), 1);
}

#[kani::proof]
fn a_oneshot_hands_its_value_over_once_in_any_order() {
    let (rx_count, rx_waker) = counted();
    let (tx_count, tx_waker) = counted();
    let (_, other) = counted();
    let (mut tx, mut rx) = oneshot::<Box<u8>>();
    if kani::any() {
        assert!(rx.poll(&rx_waker).is_pending());
        let again = if kani::any() { &rx_waker } else { &other };
        assert!(rx.poll(again).is_pending());
    }
    if kani::any() {
        assert!(tx.poll_closed(&other).is_pending());
        assert!(tx.poll_closed(&tx_waker).is_pending());
    }
    let rx_first: bool = kani::any();
    if rx_first {
        drop(rx);
        assert!(tx.poll_closed(&tx_waker).is_ready());
        assert_eq!(tx.send(Box::new(7)), Err(Box::new(7)));
        return;
    }
    let sent: bool = kani::any();
    if sent {
        assert!(tx.send(Box::new(7)).is_ok());
    } else {
        drop(tx);
    }
    assert!(wakes(&tx_count) == 0 && wakes(&rx_count) <= 1);
    if kani::any() {
        let got = rx.poll(&rx_waker);
        assert_eq!(got, Poll::Ready(sent.then(|| Box::new(7))));
        assert_eq!(rx.poll(&rx_waker), Poll::Ready(None));
    }
}

#[kani::proof]
#[kani::unwind(9)]
fn a_queue_returns_its_values_in_order_and_drops_the_rest() {
    let capacity = 2;
    let (queue, mut taker) = Queue::<Box<u32>>::new(capacity);
    let mut pushed = 0_u32;
    let mut popped = 0_u32;
    for _ in 0..8 {
        if kani::any() {
            let room = pushed - popped < capacity;
            assert_eq!(queue.has_room(), room);
            assert_eq!(queue.push(Box::new(pushed)).is_ok(), room);
            pushed += u32::from(room);
        } else {
            let value = queue.pop(&mut taker);
            assert_eq!(value.is_some(), pushed > popped);
            if let Some(value) = value {
                assert_eq!(*value, popped);
                popped += 1;
            }
        }
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn a_closed_queue_drops_each_value_once() {
    let (queue, mut taker) = Queue::<Box<u32>>::new(2);
    let held: u32 = kani::any_where(|held| *held <= 2);
    for value in 0..held {
        assert!(queue.push(Box::new(value)).is_ok());
    }
    if kani::any() {
        queue.drain_closed();
    }
    queue.close(&mut taker);
    assert_eq!(queue.head.load(Ordering::Relaxed), held as usize);
    if kani::any() {
        assert!(queue.push(Box::new(held)).is_ok());
        queue.drain_closed();
        assert_eq!(
            queue.head.load(Ordering::Relaxed),
            queue.tail.load(Ordering::Relaxed)
        );
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn a_wait_stack_wakes_each_node_once_and_lets_go_of_it() {
    let (first_count, first_waker) = counted();
    let (second_count, second_waker) = counted();
    let first = Arc::new(WaitNode::new());
    let second = Arc::new(WaitNode::new());
    first.waker.register(&first_waker);
    second.waker.register(&second_waker);
    let stack = WaitStack::new();
    stack.push(&first);
    stack.push(&first);
    let both: bool = kani::any();
    if both {
        stack.push(&second);
    }
    if kani::any() {
        stack.wake_all();
    } else {
        drop(stack);
    }
    assert_eq!(wakes(&first_count), 1);
    assert_eq!(wakes(&second_count), u32::from(both));
    assert_eq!(Arc::strong_count(&first), 1);
    assert_eq!(Arc::strong_count(&second), 1);
}
