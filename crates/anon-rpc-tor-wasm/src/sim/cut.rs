use std::format;
use std::string::{String, ToString};
use std::sync::Arc;
use std::vec::Vec;

use anon_rpc_tor::rng::Drbg;
use http1::BodyError;
use tls_client::roots::Roots;

use super::burst::{Peer, Server};
use super::{Draw, drbg};
use crate::http::{Exchange, FetchError, Offer, Request, Scheme, Step};
use crate::known::KnownChains;
use crate::provider;

pub const CUT_CONN: u32 = u32::MAX;
pub const CUT_BODY_BYTES_MAX: u64 = 20_000;
pub const CUT_PIECE_BYTES_MAX: u64 = 2_048;
const ROUNDS_MAX: usize = 64;
const CUT_PORT: u16 = 443;

struct Cut<'p> {
    peer: &'p mut dyn Peer,
    drbg: Drbg,
    exchange: Exchange,
    body: Vec<u8>,
    end: Option<Result<(), FetchError>>,
}

impl Cut<'_> {
    fn run(&mut self) -> Result<(), String> {
        let mut out = Vec::new();
        self.exchange.start(Offer::Http1, &mut out);
        self.exchange.connected(0);
        for _ in 0..ROUNDS_MAX {
            let mut reply = Vec::new();
            for step in core::mem::take(&mut out) {
                match step {
                    Step::Write(bytes) => reply.extend(self.peer.input(CUT_CONN, &bytes)?),
                    Step::Body(bytes) => self.body.extend_from_slice(&bytes),
                    Step::Done => self.end = Some(Ok(())),
                    Step::Failed(error) => self.end = Some(Err(error)),
                    Step::Secured { .. } | Step::Head { .. } => {}
                }
            }
            if reply.is_empty() {
                return Ok(());
            }
            let mut rest = reply.as_slice();
            for _ in 0..reply.len() {
                if rest.is_empty() {
                    break;
                }
                let len = usize::try_from(1 + self.drbg.draw(CUT_PIECE_BYTES_MAX)).unwrap_or(1);
                let (piece, tail) = rest.split_at(len.min(rest.len()));
                self.exchange.receive(piece, &mut out);
                rest = tail;
            }
        }
        Err(String::from("the exchange never ran out of steps"))
    }

    fn close(&mut self) {
        let mut out = Vec::new();
        self.exchange.closed(None, &mut out);
        for step in out {
            match step {
                Step::Done => self.end = Some(Ok(())),
                Step::Failed(error) => self.end = Some(Err(error)),
                _ => {}
            }
        }
    }
}

fn request(host: &str, body: Vec<u8>) -> Request {
    Request {
        method: "POST".to_string(),
        scheme: Scheme::Https,
        host: host.to_string(),
        port: CUT_PORT,
        authority: host.to_string(),
        target: "/".to_string(),
        headers: Vec::new(),
        body,
    }
}

fn judge(seed: u64, server: Server, peer: &mut dyn Peer) -> Result<(), String> {
    let mut drbg = drbg(seed, b'c');
    let mut roots = Roots::new();
    for der in peer.roots() {
        roots
            .add(der)
            .map_err(|error| format!("the peer's root: {error:?}"))?;
    }
    let (host, now_s) = (peer.host(), peer.now_s());
    let len = 1 + drbg.draw(CUT_BODY_BYTES_MAX);
    let sent: Vec<u8> = (0..len)
        .map(|_| u8::try_from(drbg.draw(256)).unwrap_or(0))
        .collect();
    peer.accept(CUT_CONN, server, false);
    let memo = KnownChains::unshared(0, &host, CUT_PORT);
    let request = request(&host, sent.clone());
    let trust = Some((&Arc::new(roots), memo));
    let exchange = Exchange::new(&request, &provider::SIM, trust, now_s)
        .map_err(|error| format!("a refused request: {error:?}"))?;
    let mut cut = Cut {
        peer,
        drbg,
        exchange,
        body: Vec::new(),
        end: None,
    };
    cut.run()?;
    if server != Server::LengthThenClose {
        cut.close();
    }
    let wanted = match server {
        Server::UntilCut => Err(FetchError::Body(BodyError::Truncated)),
        _ => Ok(()),
    };
    if cut.body != sent || cut.end != Some(wanted) {
        return Err(format!(
            "{} of {} body bytes, ended {:?}, not {wanted:?}",
            cut.body.len(),
            sent.len(),
            cut.end
        ));
    }
    let Cut { peer, exchange, .. } = cut;
    peer.close(CUT_CONN);
    if exchange.into_idle().is_some() {
        return Err(String::from("a connection its server closed was kept"));
    }
    Ok(())
}

pub fn judge_cut(seed: u64, peer: &mut dyn Peer) -> Result<(), String> {
    for server in [
        Server::UntilClose,
        Server::UntilCut,
        Server::LengthThenClose,
    ] {
        judge(seed, server, peer).map_err(|why| format!("cut seed {seed} {server:?}: {why}"))?;
    }
    Ok(())
}
