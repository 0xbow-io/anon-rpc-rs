#![expect(
    clippy::disallowed_methods,
    reason = "a simulated world runs on one thread, so each test thread arms its own canary and parallel tests never see another's"
)]

use std::cell::Cell;

pub struct Canary {
    pub name: &'static str,
    pub sentence: &'static str,
}

pub const CANARIES: &[Canary] = &[
    Canary {
        name: "boot-hides-the-waiting-call",
        sentence: "A network that boots never hears which host the first call waits for.",
    },
    Canary {
        name: "boot-hint-ignores-the-key",
        sentence: "The host a keyed call waits for reaches the network without its key.",
    },
    Canary {
        name: "lost-exit-fails-the-nox-call",
        sentence: "A call over Nox fails when the first exit never answers, though another exit could take it.",
    },
    Canary {
        name: "lost-gateway-fails-the-call",
        sentence: "A call over Nym fails when its gateway or exit is lost before the server answers.",
    },
    Canary {
        name: "nym-handshake-lost-once-fails-the-call",
        sentence: "A call over Nym fails when the server resets its first TLS handshake.",
    },
    Canary {
        name: "tls-stall-answer-unheard",
        sentence: "A Tor stream that reads CONNECTED during the handshake never starts the handshake bound.",
    },
    Canary {
        name: "tls-stall-unbounded",
        sentence: "A TLS handshake over Tor that stalls after CONNECTED waits without a bound.",
    },
    Canary {
        name: "tls-loss-unnamed",
        sentence: "A Tor stream lost before the TLS handshake ends fails its call without a Tor kind.",
    },
    Canary {
        name: "tls-handshake-skips-its-turn-share",
        sentence: "A TLS handshake runs its steps without taking a share of the loop's turn.",
    },
    Canary {
        name: "client-write-ignores-early-answer",
        sentence: "A request body write that waits never looks for a response that arrived early.",
    },
    Canary {
        name: "client-write-stops-on-any-early-answer",
        sentence: "A request body write stops at an early 200 that keeps the connection open.",
    },
    Canary {
        name: "client-write-error-drops-answer",
        sentence: "A request body write that fails drops a response that already arrived.",
    },
    Canary {
        name: "replacing-never-retires-a-route",
        sentence: "Route health never retires a worker whose route stopped carrying calls.",
    },
    Canary {
        name: "replacing-close-keeps-the-worker",
        sentence: "Closing a replacing worker leaves the worker in use open.",
    },
    Canary {
        name: "replacing-keeps-a-failed-worker",
        sentence: "A call that failed because its worker failed leaves that worker in use.",
    },
    Canary {
        name: "replacing-body-outlives-deadline",
        sentence: "A response body keeps flowing past the call deadline.",
    },
    Canary {
        name: "replacing-counts-abandoned-calls",
        sentence: "Route health counts an abandoned call as a failed one.",
    },
    Canary {
        name: "replacing-counts-keyed-calls",
        sentence: "Route health counts calls made under an isolation key.",
    },
    Canary {
        name: "replacing-one-host-for-all",
        sentence: "Route health files every call under one host.",
    },
    Canary {
        name: "gzip-asked-over-caller-coding",
        sentence: "A call that sets Accept-Encoding or Range still gets Accept-Encoding: gzip added.",
    },
    Canary {
        name: "gzip-keeps-length",
        sentence: "A decoded gzip response keeps its Content-Encoding and Content-Length headers.",
    },
    Canary {
        name: "gzip-truncated-ends-clean",
        sentence: "A gzip body that ends inside a member ends as if it were whole.",
    },
    Canary {
        name: "gzip-bomb-unbounded",
        sentence: "A gzip body decodes without the decoded-size bound.",
    },
    Canary {
        name: "pool-groups-share-a-worker",
        sentence: "A group that needs a worker gets one that another group holds.",
    },
    Canary {
        name: "pool-overspends-its-budget",
        sentence: "The pool starts a worker although max_workers are alive.",
    },
    Canary {
        name: "pool-close-spares-groups",
        sentence: "Closing the pool leaves its groups and their waiting calls running.",
    },
    Canary {
        name: "pool-close-keeps-spares",
        sentence: "Closing the pool leaves its spares open.",
    },
    Canary {
        name: "pool-close-skips-its-group",
        sentence: "Closing a group handle leaves its group open.",
    },
    Canary {
        name: "pool-loses-a-close-on-a-full-mailbox",
        sentence: "A close that finds the pool's mailbox full is never seen.",
    },
    Canary {
        name: "pool-ends-a-call-on-a-full-queue",
        sentence: "Freed group handles fill the queue that ends a call, so a cut call stays counted.",
    },
    Canary {
        name: "pool-binds-handles-in-a-table",
        sentence: "Freed group handles fill a bounded table, so a later handle's close is lost.",
    },
    Canary {
        name: "pool-spare-passed-over",
        sentence: "A group that needs a worker starts a new one although a spare is ready.",
    },
    Canary {
        name: "pool-failed-spare-restarts",
        sentence: "A spare that failed is replaced by another spare at once.",
    },
    Canary {
        name: "pool-idle-never-closes",
        sentence: "A group's worker with no call pending past idle_close stays open.",
    },
    Canary {
        name: "pool-turnover-drains-newest",
        sentence: "Turnover drains the most recently used group instead of the least.",
    },
    Canary {
        name: "pool-takes-zero-workers",
        sentence: "The pool accepts a max_workers of 0.",
    },
    Canary {
        name: "shelf-drops-every-connection",
        sentence: "The shelf drops each connection checked in instead of keeping it for reuse.",
    },
    Canary {
        name: "shelf-hides-idle-connections",
        sentence: "A connection kept for a later call never tells its network, so an idle mixnet client stays open.",
    },
    Canary {
        name: "shared-connection-never-rests",
        sentence: "A connection that served calls together stays busy while idle, so it holds a mixnet client that another key waits for.",
    },
    Canary {
        name: "nox-offers-http2",
        sentence: "A call over Nox offers HTTP/2, whose connection outlives the one exchange that a Nox stream carries.",
    },
    Canary {
        name: "first-call-leaves-no-spare",
        sentence: "A network that needs a stream per call opens no spare connections after its first call.",
    },
    Canary {
        name: "spares-ignore-other-hosts",
        sentence: "Each host's first call tops up its own spares although the client has enough connections, so a screen that calls many hosts opens far more tunnels than it uses.",
    },
    Canary {
        name: "shelf-forgets-waiting-calls",
        sentence: "A connection that frees up goes to the shelf while a call to its origin waits out a new handshake.",
    },
    Canary {
        name: "released-connection-fails-the-call",
        sentence: "A call fails when its network closes the kept connection it took, though it sent nothing.",
    },
    Canary {
        name: "resent-call-takes-a-kept-connection",
        sentence: "A call that lost a released connection takes another kept one, which can be released too.",
    },
    Canary {
        name: "shelf-skips-the-probe",
        sentence: "A call takes a kept HTTP/1.1 connection without reading it first, so it can take one the server closed.",
    },
    Canary {
        name: "shelf-keeps-the-last-caller",
        sentence: "A kept connection still holds the waker of the last call that read it.",
    },
    Canary {
        name: "inbox-rest-keeps-a-byte",
        sentence: "A connection that goes idle keeps one stale byte for its next response.",
    },
    Canary {
        name: "shelf-shares-across-workers",
        sentence: "Every worker on a thread takes idle connections from one shared shelf.",
    },
    Canary {
        name: "replacing-start-error-lost",
        sentence: "Calls waiting for a worker whose start failed get closed instead of that failure.",
    },
    Canary {
        name: "replacing-keeps-a-rejected-worker",
        sentence: "A worker whose ready rejected is left open.",
    },
    Canary {
        name: "replacing-reason-read-unbounded",
        sentence: "After the ready timeout, the read of the bootstrap's wait reason has no deadline of its own.",
    },
    Canary {
        name: "replacing-late-start-drops-reason",
        sentence: "A worker that is not ready in time reports a bare timeout while its bootstrap waits to retry.",
    },
    Canary {
        name: "replacing-wait-outside-ready-timeout",
        sentence: "ready_timeout bounds the worker's ready but not the wait for its start.",
    },
    Canary {
        name: "replacing-timeout-ignores-answers",
        sentence: "A timeout retires the route although another call was answered during its deadline.",
    },
    Canary {
        name: "pool-drain-cuts-calls",
        sentence: "Turnover closes a drained worker at once, with its calls still running.",
    },
    Canary {
        name: "replacing-late-start-drops-kind",
        sentence: "A worker that is not ready in time hides the Tor kind its bootstrap waits on, such as ClockSkew.",
    },
    Canary {
        name: "pool-group-keeps-the-pools-timeout",
        sentence: "A group's own call timeout is ignored and the pool's ends its calls.",
    },
    Canary {
        name: "pool-drain-never-times-out",
        sentence: "A drained worker with a body still held stays open past call_timeout.",
    },
    Canary {
        name: "pool-drain-ignores-bodies",
        sentence: "A drained worker closes while one of its response bodies is still open.",
    },
    Canary {
        name: "pool-serves-newest-waiter-first",
        sentence: "A freed place goes to the group that waited least.",
    },
    Canary {
        name: "pool-freed-place-goes-to-a-spare",
        sentence: "A freed place starts a spare while a group waits.",
    },
    Canary {
        name: "host-refusal-lost",
        sentence: "A host call that its network loop refuses reports that it started.",
    },
    Canary {
        name: "pool-abort-ends-its-group",
        sentence: "An aborted call closes its group's worker, so the calls waiting beside it end too.",
    },
    Canary {
        name: "pool-idle-waits-for-bodies",
        sentence: "A response body still being read keeps a group's worker from idling out.",
    },
    Canary {
        name: "mux-shared-across-keys",
        sentence: "Calls under different isolation keys share one HTTP/2 connection to an origin.",
    },
    Canary {
        name: "mux-waiter-opens-its-own",
        sentence: "A call that arrives during the first handshake to an origin opens its own connection.",
    },
    Canary {
        name: "mux-lone-offers-h2",
        sentence: "A call alone on its origin and key offers h2 in its TLS hello.",
    },
    Canary {
        name: "mux-leaves-a-waiter",
        sentence: "A handshake that has a call waiting on it offers HTTP/1.1 alone.",
    },
    Canary {
        name: "mux-forgets-http1",
        sentence: "A call to an origin that chose HTTP/1.1 waits for another call's handshake again.",
    },
    Canary {
        name: "mux-forgets-grouped",
        sentence: "A lone call to an origin and key whose calls chose h2 before offers HTTP/1.1 alone.",
    },
    Canary {
        name: "mux-remembers-a-lone-connection",
        sentence: "An origin whose last HTTP/2 connection carried one lone call is offered h2 on the next lone call.",
    },
    Canary {
        name: "mux-grouped-after-http1",
        sentence: "An origin that chose HTTP/1.1 when offered h2 is offered h2 again.",
    },
    Canary {
        name: "mux-goaway-fails-unprocessed",
        sentence: "A call the server never processed fails instead of being sent again.",
    },
    Canary {
        name: "mux-window-never-returned",
        sentence: "Response bytes read by the caller never return window to the server.",
    },
    Canary {
        name: "mux-stall-unbounded",
        sentence: "A call on an HTTP/2 connection that stopped answering waits without a bound.",
    },
    Canary {
        name: "mux-resends-written",
        sentence: "A call whose request left while another call's bytes waited reads as unsent and goes again.",
    },
    Canary {
        name: "mux-failed-body-reads-complete",
        sentence: "A response body whose stream failed partway reads as complete.",
    },
    Canary {
        name: "mux-drops-a-received-body",
        sentence: "A response whose last byte arrived fails when its connection closes before the reader takes it.",
    },
    Canary {
        name: "mux-stall-invites-a-resend",
        sentence: "A call that may have reached the server fails with a Tor kind that invites a resend.",
    },
    Canary {
        name: "mux-unsent-loss-unnamed",
        sentence: "A call that never left a lost connection fails without the Tor kind of the loss.",
    },
    Canary {
        name: "mux-unwritable-takes-calls",
        sentence: "A connection whose writes failed takes new calls and stays alive while the server pings.",
    },
    Canary {
        name: "mux-encodes-behind-a-call",
        sentence: "A request is encoded while another call's bytes still wait to reach TLS.",
    },
    Canary {
        name: "mux-dies-with-its-leader",
        sentence: "Dropping the call that drives a connection drops the connection and the other calls on it.",
    },
    Canary {
        name: "mux-sends-a-dropped-call",
        sentence: "A call dropped while it waits for a stream is still sent.",
    },
    Canary {
        name: "mux-joins-a-quiet-connection",
        sentence: "A connection that has heard nothing for 15 s, or whose PING went unanswered, takes new calls, and stays open after its last call leaves.",
    },
    Canary {
        name: "mux-holds-calls-behind-a-ping",
        sentence: "Calls queued on a connection that has gone quiet wait for it instead of going elsewhere.",
    },
    Canary {
        name: "mux-holds-calls-on-a-full-connection",
        sentence: "A call that waits for a stream on a quiet connection at its stream limit keeps waiting instead of going elsewhere.",
    },
    Canary {
        name: "shelf-ways-cross-keys",
        sentence: "The registry's ways share one bound of 64 across isolation keys, so one key's handshakes and remembered ways push out another key's.",
    },
    Canary {
        name: "mux-body-ends-before-its-end",
        sentence: "A body reads as cut short when its piece channel closes before the body's end arrives.",
    },
    Canary {
        name: "mux-sends-three-times",
        sentence: "A call the server refused twice goes a third time.",
    },
    Canary {
        name: "mux-waiters-share-a-failure",
        sentence: "When the call leading a handshake fails, the calls waiting on it fail too.",
    },
    Canary {
        name: "registry-ignores-a-live-client",
        sentence: "A worker starts a new Tor client although its directories already have a live one.",
    },
    Canary {
        name: "worker-shares-the-client-isolation",
        sentence: "A worker routes through the shared client's own isolation instead of drawing one.",
    },
    Canary {
        name: "client-outlives-its-workers",
        sentence: "A shared Tor client stays open after its last worker leaves.",
    },
    Canary {
        name: "client-recovers-every-report",
        sentence: "Every worker that reports corrupt state moves the state aside again.",
    },
    Canary {
        name: "client-closes-on-every-leave",
        sentence: "A shared Tor client closes when any worker leaves, under the workers still on it.",
    },
    Canary {
        name: "client-retires-under-live-workers",
        sentence: "A worker whose bootstrap fails closes the shared Tor client under the other workers on it.",
    },
    Canary {
        name: "client-keeps-an-ended-driver",
        sentence: "The shared client keeps handing out a Tor client whose driver has ended.",
    },
    Canary {
        name: "register-drops-past-the-bound",
        sentence: "A worker past the bound on one client runs on it unregistered.",
    },
    Canary {
        name: "worker-never-spawns-its-parked-actor",
        sentence: "A direct worker's first call leaves the actor it parked at creation unspawned.",
    },
    Canary {
        name: "registry-trusts-a-stale-alias",
        sentence: "The registry hands a worker the client that its directories' identity once named, after another pair of directories took that identity.",
    },
    Canary {
        name: "registry-hands-out-an-ended-actor",
        sentence: "The registry hands a new worker the actor of a client whose actor has ended.",
    },
    Canary {
        name: "registry-forgets-the-obsolete-version",
        sentence: "A worker starts a Tor client after the Tor network called this version obsolete.",
    },
];

thread_local! {
    static ARMED: Cell<usize> = const { Cell::new(0) };
}

pub fn arm(name: Option<&str>) {
    let index = name.map_or(0, |name| {
        let position = CANARIES.iter().position(|canary| canary.name == name);
        assert!(position.is_some(), "no canary is named {name}");
        position.map_or(0, |position| position + 1)
    });
    ARMED.set(index);
}

pub fn is_known(name: &str) -> bool {
    CANARIES.iter().any(|canary| canary.name == name)
}

pub fn armed(name: &str) -> bool {
    let index = ARMED.get();
    index != 0
        && CANARIES
            .get(index - 1)
            .is_some_and(|canary| canary.name == name)
}

pub(crate) fn ends_late(
    net: &std::sync::Arc<dyn poll_loop::Net>,
) -> Option<std::sync::Arc<dyn poll_loop::Net>> {
    let mut drawn = [0_u8; 1];
    net.fill_entropy(&mut drawn).ok()?;
    (drawn[0] & 1 == 1).then(|| std::sync::Arc::clone(net))
}

pub(crate) fn send_late(net: &std::sync::Arc<dyn poll_loop::Net>, send: Box<dyn FnOnce() + Send>) {
    let mut send = Some(send);
    let mut yielded = false;
    let late = std::future::poll_fn(move |cx| {
        if !std::mem::replace(&mut yielded, true) {
            cx.waker().wake_by_ref();
            return std::task::Poll::Pending;
        }
        if let Some(send) = send.take() {
            send();
        }
        std::task::Poll::Ready(())
    });
    drop(net.spawn(Box::pin(late)));
}
