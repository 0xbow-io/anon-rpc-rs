use std::fmt::Write as _;
use std::future::Future;
use std::pin::pin;
use std::sync::Arc;
use std::task::{Context, Poll, Wake, Waker};
use std::thread::{self, Thread};

use anon_rpc_nox::directory::{Directory, Pinned};
use anon_rpc_nox::pinned::PINNED;
use anon_rpc_nox_native::fetch;
use poll_loop::{Net, Runtime, RuntimeConfig};
use tls_stream::TlsConfig;

struct Parker(Thread);

impl Wake for Parker {
    fn wake(self: Arc<Self>) {
        self.0.unpark();
    }
}

fn block_on<F: Future>(future: F) -> F::Output {
    let mut future = pin!(future);
    let waker = Waker::from(Arc::new(Parker(thread::current())));
    let mut cx = Context::from_waker(&waker);
    // Bound: the fetch's own deadlines end it.
    loop {
        if let Poll::Ready(output) = future.as_mut().poll(&mut cx) {
            return output;
        }
        thread::park();
    }
}

fn bytes(out: &mut String, bytes: &[u8]) {
    out.push('[');
    for (at, byte) in bytes.iter().enumerate() {
        if at > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "0x{byte:02x}");
    }
    out.push(']');
}

fn grouped(value: u64) -> String {
    let digits = value.to_string();
    let mut out = String::new();
    for (at, digit) in digits.chars().enumerate() {
        if at > 0 && (digits.len() - at).is_multiple_of(3) {
            out.push('_');
        }
        out.push(digit);
    }
    out
}

fn source(directory: &Directory) -> String {
    let mut out = String::from("use crate::directory::{Pinned, PinnedMember};\n\n");
    let _ = writeln!(out, "pub const PINNED: Pinned = Pinned {{");
    let _ = writeln!(out, "    chain_id: {},", grouped(PINNED.chain_id));
    let _ = writeln!(out, "    block: {},", grouped(directory.block));
    out.push_str("    registry: ");
    bytes(&mut out, &PINNED.registry);
    out.push_str(",\n    members: &[\n");
    for node in &directory.nodes {
        let member = &node.member;
        out.push_str("        PinnedMember {\n            address: ");
        bytes(&mut out, &member.address);
        out.push_str(",\n            sphinx_key: ");
        bytes(&mut out, &member.sphinx_key);
        let _ = writeln!(out, ",\n            url: {:?},", member.url);
        let _ = writeln!(out, "            ingress_url: {:?},", member.ingress_url);
        let _ = writeln!(out, "            metadata_url: {:?},", member.metadata_url);
        let _ = writeln!(out, "            role: {},\n        }},", member.role);
    }
    out.push_str("    ],\n};\n");
    out
}

fn main() {
    let runtime = Runtime::start(RuntimeConfig {
        name: "anon-rpc-nox-pin".to_owned(),
    })
    .expect("the loop starts");
    let net: Arc<dyn Net> = Arc::new(runtime);
    let tls = TlsConfig::mozilla().expect("the Mozilla roots");
    let unpinned = Pinned {
        members: &[],
        ..PINNED
    };
    let directory = block_on(fetch::fetch(&net, &tls, &unpinned, None))
        .expect("both providers agree with the seed");
    print!("{}", source(&directory));
}
