use http_url::Url;
use poll_loop::ByteStream;

use crate::signed::{Connection, exchange};

pub struct Canary {
    pub name: &'static str,
    pub sentence: &'static str,
}

pub const CANARIES: &[Canary] = &[
    Canary {
        name: "avoided-exits-lost",
        sentence: "Once every exit has failed, the client gives up instead of trying the oldest again.",
    },
    Canary {
        name: "boot-ignores-the-waiting-call",
        sentence: "The boot probes a fixed name while a call waits, so that call needs a second lookup.",
    },
    Canary {
        name: "booting-client-evicted",
        sentence: "A key that waits for a client takes the place of one that boots for another key.",
    },
    Canary {
        name: "busy-key-keeps-its-client",
        sentence: "Keys that never pause keep every client, and another key fails at the client limit.",
    },
    Canary {
        name: "routed-call-loses-its-client",
        sentence: "A client counts as idle while a call it took has yet to open its stream.",
    },
    Canary {
        name: "busy-client-evicted",
        sentence: "At the client limit a client that serves a request is closed for the next key.",
    },
    Canary {
        name: "choices-forgotten",
        sentence: "A restarted client ignores its stored gateway and picks another.",
    },
    Canary {
        name: "closed-client-lingers",
        sentence: "A closed client keeps its gateway session while its resolver still works.",
    },
    Canary {
        name: "dead-exit-waits-for-boot",
        sentence: "An exit that forwards nothing is kept until the whole boot times out.",
    },
    Canary {
        name: "dial-unbounded",
        sentence: "A dial to a silent gateway runs to the connect timeout instead of failing at DIAL_MS_MAX.",
    },
    Canary {
        name: "slow-dial-never-hedged",
        sentence: "A dial whose first address is silent starts no second attempt.",
    },
    Canary {
        name: "directory-page-stays-compressed",
        sentence: "A compressed directory page reaches the parser as it came.",
    },
    Canary {
        name: "directory-page-unbounded",
        sentence: "A small compressed page decodes to any number of bytes.",
    },
    Canary {
        name: "ended-client-fails-the-call",
        sentence: "A call fails when its client ends before the stream opens, though another client could carry it.",
    },
    Canary {
        name: "failed-gateway-kept",
        sentence: "A gateway that cannot be reached is dialed again instead of another one.",
    },
    Canary {
        name: "finished-pings-kept",
        sentence: "Finished pings stay in their table, so a long-lived client can send no fifth one.",
    },
    Canary {
        name: "idle-client-kept",
        sentence: "A client that serves no request never closes.",
    },
    Canary {
        name: "isolation-merged",
        sentence: "Two isolated handles share one client.",
    },
    Canary {
        name: "link-waits-for-the-directory",
        sentence: "A client that holds an expired directory opens its link only once the next one has arrived.",
    },
    Canary {
        name: "lossy-gateway-kept",
        sentence: "A client that boots through a gateway that loses its packets tries exit after exit.",
    },
    Canary {
        name: "looked-up-client-goes-to-any-key",
        sentence: "A client that looked up a host for one isolation key serves another key.",
    },
    Canary {
        name: "lookup-any-answer",
        sentence: "A DNS message with another id or question ends the lookup.",
    },
    Canary {
        name: "lookup-from-anyone",
        sentence: "A DNS answer counts whatever address it came from.",
    },
    Canary {
        name: "lookup-never-retried",
        sentence: "A lookup whose first query is lost is never sent again.",
    },
    Canary {
        name: "redials-forgotten-at-once",
        sentence: "The client redials forever a gateway that opens its link and then hangs up.",
    },
    Canary {
        name: "released-stream-reads-as-ended",
        sentence: "A resting stream closed to make room reads as ended, so its next call cannot tell it is safe to resend.",
    },
    Canary {
        name: "resting-stream-stays-busy",
        sentence: "A stream kept for a later call keeps its client open and holds its place.",
    },
    Canary {
        name: "probe-ignores-host",
        sentence: "The boot probes a fixed name, so the first request needs a second lookup.",
    },
];

pub(crate) use anon_rpc_nym::sim::armed;

pub fn arm(name: Option<&'static str>) {
    anon_rpc_nym::sim::arm(name);
}

pub async fn directory_page(stream: Box<dyn ByteStream>) -> Option<Vec<u8>> {
    let url = Url::parse("https://signer.sim.test/page").ok()?;
    let connection = Connection {
        host: url.host_str().to_owned(),
        stream,
    };
    let (status, body, _) = exchange(connection, &url).await?;
    (status == 200).then_some(body)
}
