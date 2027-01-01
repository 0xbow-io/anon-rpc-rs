#![expect(
    clippy::disallowed_methods,
    reason = "the canary switch the simulator flips is the stack's one shared state, built only with `sim`"
)]
#![expect(
    clippy::cast_possible_truncation,
    reason = "the simulator narrows drawn values and test-sized lengths that are bounded far below each target type"
)]
#![expect(
    clippy::struct_excessive_bools,
    reason = "the model peer and the scenario are flag sets by design"
)]

pub mod check;
pub mod inject;
pub mod path;
pub mod peer;
pub mod world;

use core::cell::Cell;

pub struct Canary {
    pub name: &'static str,
    pub sentence: &'static str,
}

pub const CANARIES: &[Canary] = &[
    Canary {
        name: "ipv4-checksum-ignored",
        sentence: "An IPv4 header with a bad checksum is read.",
    },
    Canary {
        name: "ipv4-fragment-accepted",
        sentence: "An IPv4 fragment is read as a whole datagram.",
    },
    Canary {
        name: "ipv6-extension-skipped",
        sentence: "An IPv6 extension header is skipped instead of refused.",
    },
    Canary {
        name: "tcp-checksum-ignored",
        sentence: "A TCP segment with a bad checksum is read.",
    },
    Canary {
        name: "udp-checksum-ignored",
        sentence: "A UDP datagram with a bad checksum is delivered.",
    },
    Canary {
        name: "rto-no-sack-growth",
        sentence: "After a timeout, data the peer SACKs does not open the congestion window.",
    },
    Canary {
        name: "syn-sent-bad-ack-silent",
        sentence: "In SYN-SENT, an ACK for something never sent draws no reset.",
    },
    Canary {
        name: "udp-queue-unbounded",
        sentence: "A UDP socket queues datagrams past its bound.",
    },
    Canary {
        name: "icmp-checksum-ignored",
        sentence: "An ICMP message with a bad checksum is read.",
    },
    Canary {
        name: "icmp-seq-unchecked",
        sentence: "An ICMP error is applied to a stream without checking the sequence number it quotes.",
    },
    Canary {
        name: "echo-reply-unchecked",
        sentence: "Any echo reply answers an outstanding ping, whatever its identifier and payload.",
    },
    Canary {
        name: "rst-in-window-accepted",
        sentence: "A reset anywhere in the window closes the stream (RFC 5961 section 3).",
    },
    Canary {
        name: "syn-in-window-resets",
        sentence: "A SYN on a synchronized stream closes it (RFC 5961 section 4).",
    },
    Canary {
        name: "ack-check-skipped",
        sentence: "A segment whose acknowledgment lies outside what was sent is read (RFC 5961 section 5).",
    },
    Canary {
        name: "seq-compare-unwrapped",
        sentence: "The receive window compares sequence numbers without wrapping.",
    },
    Canary {
        name: "reassembly-off-by-one",
        sentence: "Out-of-order data is stored one byte past its place.",
    },
    Canary {
        name: "duplicate-delivered",
        sentence: "A read gives its last byte again.",
    },
    Canary {
        name: "fin-before-data",
        sentence: "A close sends FIN ahead of queued data.",
    },
    Canary {
        name: "window-overrun",
        sentence: "The sender ignores the peer's receive window.",
    },
    Canary {
        name: "window-rounds-down",
        sentence: "The advertised window is rounded down to the scale, so its right edge can move left.",
    },
    Canary {
        name: "sack-block-overstated",
        sentence: "A SACK block claims one byte more than arrived.",
    },
    Canary {
        name: "ack-every-segment",
        sentence: "Every data segment is acknowledged at once instead of coalescing.",
    },
    Canary {
        name: "delayed-ack-never-fires",
        sentence: "The delayed acknowledgment timer is never armed.",
    },
    Canary {
        name: "rack-disabled",
        sentence: "Lost segments wait for the retransmission timeout even when later data was acknowledged.",
    },
    Canary {
        name: "rto-initial-one-second",
        sentence: "The first SYN retransmission fires after one second, inside an ordinary mixnet round trip.",
    },
    Canary {
        name: "rto-no-backoff",
        sentence: "Retransmission timeouts do not double.",
    },
    Canary {
        name: "retries-unbounded",
        sentence: "A stream retransmits forever and never times out.",
    },
    Canary {
        name: "zero-window-unprobed",
        sentence: "A zero window is never probed, so a lost window update stalls the stream.",
    },
    Canary {
        name: "keepalive-silent",
        sentence: "Keep-alive probes are never sent, so a dead path goes unnoticed.",
    },
    Canary {
        name: "packet-too-big-ignored",
        sentence: "An ICMP packet-too-big message does not lower the segment size.",
    },
    Canary {
        name: "time-wait-silent",
        sentence: "TIME-WAIT does not acknowledge a retransmitted FIN.",
    },
    Canary {
        name: "time-wait-port-reused",
        sentence: "A new stream reuses a port whose old stream to the same peer is in TIME-WAIT.",
    },
    Canary {
        name: "address-change-keeps-streams",
        sentence: "Streams survive a change of the IPR's addresses.",
    },
];

std::thread_local! {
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

pub fn armed(name: &str) -> bool {
    let index = ARMED.get();
    index != 0
        && CANARIES
            .get(index - 1)
            .is_some_and(|canary| canary.name == name)
}
