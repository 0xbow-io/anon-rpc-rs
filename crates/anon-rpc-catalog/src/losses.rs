pub struct Loss {
    pub name: &'static str,
    pub https: bool,
    pub connected: bool,
    pub reused: bool,
    pub reply: &'static [u8],
    pub end: Option<&'static str>,
    pub code: &'static str,
    pub kind: Option<&'static str>,
}

pub const WHOLE_REPLY: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok";
const HEAD_PART: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Le";
const BODY_PART: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\n01234";
const CHUNK_PART: &[u8] = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\n012";
const HELLO_PART: &[u8] = &[0x16, 0x03, 0x03, 0x00, 0x7a, 0x02, 0x00];

const REFUSED: Option<&str> = Some("ExitPolicyRejected");
const COLLAPSED: Option<&str> = Some("CircuitCollapse");
const RESET: Option<&str> = Some("RemoteStreamReset");
const CLOSED: Option<&str> = Some("RemoteStreamClosed");

const fn tls(name: &'static str, end: Option<&'static str>, kind: Option<&'static str>) -> Loss {
    Loss {
        https: true,
        kind,
        ..plain(name, end)
    }
}

const fn plain(name: &'static str, end: Option<&'static str>) -> Loss {
    Loss {
        name,
        https: false,
        connected: true,
        reused: false,
        reply: b"",
        end,
        code: "network-error",
        kind: None,
    }
}

pub const LOSSES: &[Loss] = &[
    Loss {
        connected: false,
        ..tls("tls refused before CONNECTED", REFUSED, REFUSED)
    },
    Loss {
        connected: false,
        ..tls("tls closed before CONNECTED", None, CLOSED)
    },
    tls("tls circuit lost in the handshake", COLLAPSED, COLLAPSED),
    tls("tls stream reset in the handshake", RESET, RESET),
    tls("tls closed in the handshake", None, CLOSED),
    Loss {
        reply: HELLO_PART,
        ..tls("tls lost inside the server's hello", COLLAPSED, COLLAPSED)
    },
    Loss {
        reply: HELLO_PART,
        ..tls("tls closed inside the server's hello", None, CLOSED)
    },
    Loss {
        connected: false,
        ..plain("plain refused with the request queued", REFUSED)
    },
    plain("plain lost after the request", RESET),
    plain("plain closed after the request", None),
    plain("circuit collapse after the request", COLLAPSED),
    Loss {
        reply: HEAD_PART,
        ..plain("lost in the response head", COLLAPSED)
    },
    Loss {
        reply: HEAD_PART,
        ..plain("closed in the response head", None)
    },
    Loss {
        reply: BODY_PART,
        ..plain("lost in the response body", RESET)
    },
    Loss {
        reply: BODY_PART,
        ..plain("closed in the response body", None)
    },
    Loss {
        reply: CHUNK_PART,
        ..plain("closed inside a chunk", None)
    },
    Loss {
        reused: true,
        ..plain("lost on a reused connection", COLLAPSED)
    },
];
