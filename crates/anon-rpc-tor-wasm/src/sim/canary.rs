#![expect(
    clippy::disallowed_types,
    reason = "the canary switch the simulator flips is the bundle's one shared state, built only with `sim`"
)]

use core::sync::atomic::{AtomicUsize, Ordering};

pub struct Canary {
    pub name: &'static str,
    pub sentence: &'static str,
}

pub const CANARIES: &[Canary] = &[
    Canary {
        name: "wasm-dead-gateway-kept",
        sentence: "A gateway that stops answering keeps its connection, so every call waits on it until the page reloads.",
    },
    Canary {
        name: "wasm-silence-hangs-up",
        sentence: "A quiet gateway loses its connection before it is asked whether it still answers.",
    },
    Canary {
        name: "wasm-tunnel-waits",
        sentence: "A relay that never finishes its handshake keeps its channel, so its guard is never dialed again.",
    },
    Canary {
        name: "wasm-corrupt-guards-block",
        sentence: "Stored guards that don't decode stop every start until the site's data is cleared.",
    },
    Canary {
        name: "wasm-trusts-part-archive",
        sentence: "The gateway leaves relays out of its archive and the guards are chosen from the rest.",
    },
    Canary {
        name: "wasm-keys-reuse-ids",
        sentence: "A new isolation key takes the id of an older one once the key table fills and starts over.",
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
        name: "client-skip-signatures",
        sentence: "The client accepts a consensus whatever its signatures say.",
    },
    Canary {
        name: "client-skip-md-digest",
        sentence: "The client files a microdescriptor under a digest it does not have.",
    },
    Canary {
        name: "accept-stale-cache",
        sentence: "A stored directory past the client's tolerance after its valid-until time is used.",
    },
    Canary {
        name: "wasm-read-failure-blocks",
        sentence: "A failed read of the stored archive stops the page instead of fetching from a gateway.",
    },
    Canary {
        name: "wasm-corrupt-cache-blocks",
        sentence: "A stored archive that doesn't verify stops the page instead of fetching from a gateway.",
    },
    Canary {
        name: "wasm-store-failure-blocks",
        sentence: "A failed store takes a usable page out of service instead of running on from memory.",
    },
    Canary {
        name: "wasm-dir-ignores-stored",
        sentence: "A page always fetches the gateway's archive, whatever directory it stored.",
    },
    Canary {
        name: "wasm-dir-keeps-archive",
        sentence: "The old archive stays in storage after the documents replace it.",
    },
    Canary {
        name: "wasm-dir-trusts-mixed-segment",
        sentence: "A microdescriptor segment joins the chain without following the one before it.",
    },
    Canary {
        name: "wasm-dir-appends-past-bound",
        sentence: "An append past the last segment key overwrites the last segment.",
    },
    Canary {
        name: "wasm-dir-rewrites-stored",
        sentence: "A page that loaded stored documents writes them all again.",
    },
    Canary {
        name: "wasm-dir-advances-on-failed-write",
        sentence: "A refused segment write still moves the chain, so the next append follows a segment storage never held.",
    },
    Canary {
        name: "wasm-dir-seeds-consensus-early",
        sentence: "The consensus is written before md.0 and the certificates are confirmed, so a page that closes or fails there leaves an incomplete set.",
    },
    Canary {
        name: "wasm-dir-seeds-beside-mark",
        sentence: "A page seeds the documents again beside an archive where they already failed to fit.",
    },
    Canary {
        name: "wasm-dir-reload-waits-on-writes",
        sentence: "A microdescriptor reload waits for the segment writes, so a write that never settles holds a refresh back.",
    },
    Canary {
        name: "wasm-dir-refetches-stored",
        sentence: "A boot retry on stored documents fetches the consensus and certificates again instead of reading them.",
    },
    Canary {
        name: "wasm-dir-settles-orphan",
        sentence: "A refused client's late write completion settles the next client's write to the same key.",
    },
    Canary {
        name: "wasm-dir-keeps-mark",
        sentence: "The full mark stays in storage after the archive it describes is removed.",
    },
    Canary {
        name: "wasm-dir-appends-before-set",
        sentence: "The client's microdescriptor appends take the room the fetched directory's set needs.",
    },
    Canary {
        name: "wasm-dir-holds-state",
        sentence: "The guards and circuit times wait for the fetched directory's set.",
    },
    Canary {
        name: "wasm-wake-once",
        sentence: "A tick that comes before its time leaves the gateway phase with no timer.",
    },
    Canary {
        name: "wasm-gateway-tries-once",
        sentence: "The driver tries each gateway once, so one lost exchange ends the start.",
    },
    Canary {
        name: "ignore-deadline",
        sentence: "A gateway that never answers is waited on forever.",
    },
    Canary {
        name: "ignore-connect-status",
        sentence: "A tunnel counts as open whatever status the gateway answers CONNECT with.",
    },
    Canary {
        name: "tunnel-without-connect",
        sentence: "A gateway whose metadata leaves out connect is tunnelled through.",
    },
    Canary {
        name: "wasm-waits-to-restart",
        sentence: "The browser client waits and restarts on a directory it could not bootstrap from, instead of handing back to the driver.",
    },
    Canary {
        name: "http-truncated-ok",
        sentence: "A response cut off before its framing says it ends counts as whole.",
    },
    Canary {
        name: "wasm-handshake-loss-unnamed",
        sentence: "A stream lost before the TLS handshake ends fails its call without a Tor kind.",
    },
    Canary {
        name: "http-unbounded-interims",
        sentence: "Interim responses are read past their bound.",
    },
    Canary {
        name: "tls-stall-unbounded",
        sentence: "A TLS handshake that stalls after the exit answers CONNECTED waits without a bound.",
    },
    Canary {
        name: "stall-wake-replaces",
        sentence: "The handshake limit's wake time replaces the Tor client's own instead of joining it.",
    },
    Canary {
        name: "http-reuse-unended",
        sentence: "A connection whose response did not end by its framing carries the next request.",
    },
    Canary {
        name: "wasm-hold-fails-newest",
        sentence: "Past the module's bound on held Tor bytes, the call that just received bytes fails, not the one that has held bytes longest.",
    },
    Canary {
        name: "wasm-gateway-second-round-late",
        sentence: "A start whose first round of gateways outlasts the retry window never asks them a second time.",
    },
    Canary {
        name: "wasm-gateway-archive-round-late",
        sentence: "A gateway that answers after a failed round and then drops its first archive past the retry window is never asked for it again.",
    },
];

pub const PEER_CANARIES: &[Canary] = &[
    Canary {
        name: "tls-cut-reads-as-end",
        sentence: "A TLS response framed by the connection's end reads as whole when an exit cuts it before close_notify.",
    },
    Canary {
        name: "tls-reuse-closed",
        sentence: "A connection waits for another call after its server sent close_notify.",
    },
    Canary {
        name: "wasm-memo-forgets",
        sentence: "Each handshake checks the server's chain, even when the same isolation key and origin checked it in the burst.",
    },
    Canary {
        name: "wasm-memo-crosses-isolation",
        sentence: "A chain checked under one isolation key skips the check under another.",
    },
    Canary {
        name: "wasm-idle-keeps-buffers",
        sentence: "An idle connection keeps its TLS record buffers.",
    },
    Canary {
        name: "wasm-h2-shared-across-keys",
        sentence: "Calls under different isolation keys share one HTTP/2 connection.",
    },
    Canary {
        name: "wasm-lone-offers-h2",
        sentence: "A call alone at its origin offers h2 in its ClientHello.",
    },
    Canary {
        name: "wasm-leaves-a-waiter",
        sentence: "A leader that offers only http/1.1 leaves the calls waiting on its handshake behind.",
    },
    Canary {
        name: "wasm-forgets-http1",
        sentence: "An origin that chose HTTP/1.1 makes later calls wait for a handshake again.",
    },
    Canary {
        name: "wasm-waiter-opens-its-own",
        sentence: "A call that finds a handshake running to its origin opens a connection of its own.",
    },
    Canary {
        name: "wasm-h2-resends-written",
        sentence: "A call whose request reached TLS goes again when its HTTP/2 connection is lost.",
    },
    Canary {
        name: "wasm-h2-resends-a-reset",
        sentence: "A call the server reset after processing it goes again.",
    },
    Canary {
        name: "wasm-h2-stall-unbounded",
        sentence: "A shared HTTP/2 connection that falls silent holds its calls forever.",
    },
    Canary {
        name: "wasm-h2-carried-unread",
        sentence: "HTTP/2 frames that arrive with the last handshake flight wait for the next bytes.",
    },
    Canary {
        name: "wasm-h2-times-only-shared",
        sentence: "An HTTP/2 connection left with one call stops its PING and stall timer.",
    },
    Canary {
        name: "wasm-ways-cross-keys",
        sentence: "The handshakes one isolation key has pending change what another key offers and shares.",
    },
    Canary {
        name: "wasm-h2-closes-silently",
        sentence: "An idle HTTP/2 connection closes without GOAWAY or close_notify.",
    },
    Canary {
        name: "wasm-h2-joins-quiet",
        sentence: "A call joins a shared HTTP/2 connection that has heard nothing from its server for 15 s, with calls or without.",
    },
    Canary {
        name: "wasm-window-given-early",
        sentence: "An HTTP/2 stream's window grows back when its data arrives, not when the reader takes it.",
    },
    Canary {
        name: "wasm-http1-reads-ahead",
        sentence: "An HTTP/1.1 call takes Tor bytes however far its reader falls behind.",
    },
    Canary {
        name: "wasm-h2-asks-no-gzip",
        sentence: "A call on HTTP/2 that leaves the coding open goes out without Accept-Encoding: gzip.",
    },
    Canary {
        name: "wasm-gunzip-ignores-room",
        sentence: "A gzip body decodes however far its reader falls behind.",
    },
    Canary {
        name: "wasm-gunzip-room-under-batch",
        sentence: "A gzip body waits for room smaller than the host's read report, so a reader that keeps up never gets more.",
    },
    Canary {
        name: "wasm-h2-credits-decoded",
        sentence: "An HTTP/2 stream that carries a gzip body grows its window by the decoded bytes its reader takes.",
    },
    Canary {
        name: "wasm-h2-reset-reads-as-end",
        sentence: "An HTTP/2 stream reset inside a gzip body ends the body as if the server had sent END_STREAM.",
    },
];

const CLIENT_PREFIX: &str = "client-";

fn every() -> impl Iterator<Item = &'static Canary> {
    CANARIES.iter().chain(PEER_CANARIES)
}

static ARMED: AtomicUsize = AtomicUsize::new(0);

pub fn arm(name: Option<&str>) {
    let client = name.filter(|name| name.starts_with(CLIENT_PREFIX));
    anon_rpc_tor::sim::arm(client);
    let name = name.filter(|name| !name.starts_with(CLIENT_PREFIX));
    let index = name.map_or(0, |name| {
        let position = every().position(|canary| canary.name == name);
        assert!(position.is_some(), "no canary is named {name}");
        position.map_or(0, |position| position + 1)
    });
    ARMED.store(index, Ordering::SeqCst);
}

pub fn armed(name: &str) -> bool {
    let index = ARMED.load(Ordering::SeqCst);
    index != 0
        && every()
            .nth(index - 1)
            .is_some_and(|canary| canary.name == name)
}
