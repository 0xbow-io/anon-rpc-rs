use anon_rpc_nox::exit_rules::{check_hello, check_target};
use anon_rpc_nox::payload::{
    DecodedTunnelRequest, Fin, PART_DATA_MAX, RejectCode, TUNNEL_ID_LEN, TunnelReply,
    encode_service_response, encode_tunnel_reply,
};
use anon_rpc_nox::surb::Surb;

use crate::server::Server;

pub const SURBS_PER_EXCHANGE: usize = 32;
pub const HOLD_MIN_MS: u64 = 1_000;
pub const HOLD_MAX_MS: u64 = 30_000;
pub const WINDOW: u64 = 1 << 20;
pub const FLUSH_MS: u64 = 3;

#[derive(Clone, Copy, Debug, Default)]
pub struct Behavior {
    pub reject_opens: u32,
    pub reject_code: Option<RejectCode>,
    pub starve: bool,
}

pub struct Session {
    pub id: [u8; TUNNEL_ID_LEN],
    seq: u32,
    seq_from: u64,
    surbs: Vec<Surb>,
    cursor: u64,
    base: u64,
    sent_max: u64,
    hold_until: u64,
    pub server: Server,
    eof_sent: bool,
    sent_in_batch: bool,
}

pub struct Sealed {
    pub first_hop: Vec<u8>,
    pub packet: Vec<u8>,
}

fn seal(surb: &Surb, counter: &mut u64, reply: &TunnelReply<'_>) -> Option<Sealed> {
    let mut inner = Vec::new();
    encode_tunnel_reply(reply, &mut inner);
    let mut message = Vec::new();
    *counter += 1;
    encode_service_response(*counter, *counter, &inner, &mut message);
    let packet = surb.seal(&message).ok()?;
    Some(Sealed {
        first_hop: surb.first_hop.clone(),
        packet,
    })
}

fn reject(surbs: &[Surb], counter: &mut u64, seq: u32, code: RejectCode) -> Vec<Sealed> {
    let reply = TunnelReply::Rejected {
        seq,
        code,
        retryable: code.retryable(),
        detail: String::from(code.name()),
    };
    surbs
        .first()
        .and_then(|surb| seal(surb, counter, &reply))
        .into_iter()
        .collect()
}

pub struct Exit {
    pub sessions: Vec<Session>,
    pub behavior: Behavior,
    pub counter: u64,
    pub rejected: u32,
    pub wasted: u64,
    pub uploaded_again: u64,
}

impl Exit {
    pub fn new(behavior: Behavior) -> Exit {
        Exit {
            sessions: Vec::new(),
            behavior,
            counter: 0,
            rejected: 0,
            wasted: 0,
            uploaded_again: 0,
        }
    }

    pub fn request(
        &mut self,
        request: DecodedTunnelRequest,
        surbs: Vec<Surb>,
        now_ms: u64,
    ) -> Vec<Sealed> {
        let at = self
            .sessions
            .iter()
            .position(|session| session.id == request.tunnel_id);
        let Some(at) = at else {
            return self.open(request, surbs, now_ms);
        };
        let session = &mut self.sessions[at];
        if request.close && surbs.is_empty() {
            self.sessions.swap_remove(at);
            return Vec::new();
        }
        let hold = u64::from(request.hold_ms).clamp(HOLD_MIN_MS, HOLD_MAX_MS);
        if request.seq == session.seq {
            if request.ack_offset > session.sent_max {
                return reject(
                    &surbs,
                    &mut self.counter,
                    request.seq,
                    RejectCode::Malformed,
                );
            }
            self.wasted += request.data.len() as u64;
            if request.seq > 0 && request.ack_offset > session.seq_from {
                self.uploaded_again += request.data.len() as u64;
            }
            self.wasted += session.cursor.saturating_sub(request.ack_offset);
            session.cursor = request.ack_offset;
            session.base = request.ack_offset;
            session.eof_sent = false;
            session
                .surbs
                .extend(surbs.into_iter().take(SURBS_PER_EXCHANGE));
        } else if request.seq == session.seq.wrapping_add(1) {
            session.seq = request.seq;
            session.seq_from = session.sent_max;
            session.server.feed(&request.data, request.close);
            session.surbs = surbs.into_iter().take(SURBS_PER_EXCHANGE).collect();
            session.cursor = session.cursor.max(request.ack_offset);
            session.base = session.base.max(request.ack_offset);
        } else {
            return reject(
                &surbs,
                &mut self.counter,
                request.seq,
                RejectCode::OutOfOrder,
            );
        }
        session.hold_until = now_ms + hold;
        session.sent_in_batch = false;
        Vec::new()
    }

    fn open(
        &mut self,
        request: DecodedTunnelRequest,
        surbs: Vec<Surb>,
        now_ms: u64,
    ) -> Vec<Sealed> {
        let Some((host, port)) = request.open else {
            return reject(
                &surbs,
                &mut self.counter,
                request.seq,
                RejectCode::UnknownSession,
            );
        };
        if request.seq != 0 {
            return reject(
                &surbs,
                &mut self.counter,
                request.seq,
                RejectCode::Malformed,
            );
        }
        if check_target(&host, port).is_err() {
            return reject(&surbs, &mut self.counter, 0, RejectCode::HostNotAllowed);
        }
        if check_hello(&request.data, &host).is_err() {
            return reject(&surbs, &mut self.counter, 0, RejectCode::NotTls);
        }
        if self.rejected < self.behavior.reject_opens {
            self.rejected += 1;
            let code = self
                .behavior
                .reject_code
                .unwrap_or(RejectCode::ConnectFailed);
            return reject(&surbs, &mut self.counter, 0, code);
        }
        let mut server = Server::default();
        server.feed(&request.data, request.close);
        let hold = u64::from(request.hold_ms).clamp(HOLD_MIN_MS, HOLD_MAX_MS);
        self.sessions.push(Session {
            id: request.tunnel_id,
            seq: 0,
            seq_from: 0,
            surbs: surbs.into_iter().take(SURBS_PER_EXCHANGE).collect(),
            cursor: 0,
            base: 0,
            sent_max: 0,
            hold_until: now_ms + hold,
            server,
            eof_sent: false,
            sent_in_batch: false,
        });
        Vec::new()
    }

    pub fn flush(&mut self, now_ms: u64) -> Vec<Sealed> {
        let mut out = Vec::new();
        let behavior = self.behavior;
        for session in &mut self.sessions {
            flush_session(session, &mut self.counter, behavior, now_ms, &mut out);
        }
        out
    }

    pub fn next_hold(&self) -> Option<u64> {
        self.sessions
            .iter()
            .filter(|session| !session.surbs.is_empty())
            .map(|session| session.hold_until)
            .min()
    }
}

fn flush_session(
    session: &mut Session,
    counter: &mut u64,
    behavior: Behavior,
    now_ms: u64,
    out: &mut Vec<Sealed>,
) {
    let end = session.server.produced.len() as u64;
    // Bound: each turn spends one SURB from a list of at most `SURBS_PER_EXCHANGE`.
    while !session.surbs.is_empty() {
        let pending = end > session.cursor;
        let closing = session.server.closed && !pending && !session.eof_sent;
        if behavior.starve && pending {
            let surb = session.surbs.remove(0);
            let reply = TunnelReply::Data {
                seq: session.seq,
                offset: session.cursor,
                data: &[],
                fin: Some(Fin::NeedSurbs),
            };
            out.extend(seal(&surb, counter, &reply));
            continue;
        }
        if !pending && !closing {
            if now_ms >= session.hold_until {
                let surb = session.surbs.remove(0);
                session.surbs.clear();
                let reply = TunnelReply::Data {
                    seq: session.seq,
                    offset: session.cursor,
                    data: &[],
                    fin: Some(Fin::Expired),
                };
                out.extend(seal(&surb, counter, &reply));
            }
            return;
        }
        if session.cursor >= session.base + WINDOW && pending {
            return;
        }
        let surb = session.surbs.remove(0);
        let start = usize::try_from(session.cursor).unwrap_or(usize::MAX);
        let stop = session
            .server
            .produced
            .len()
            .min(start.saturating_add(PART_DATA_MAX));
        let data = session
            .server
            .produced
            .get(start..stop)
            .unwrap_or_default()
            .to_vec();
        let new_cursor = session.cursor + data.len() as u64;
        let fin = if session.server.closed && new_cursor == end {
            session.eof_sent = true;
            Some(Fin::Eof)
        } else if session.surbs.is_empty() && new_cursor < end {
            Some(Fin::NeedSurbs)
        } else {
            None
        };
        let reply = TunnelReply::Data {
            seq: session.seq,
            offset: session.cursor,
            data: &data,
            fin,
        };
        out.extend(seal(&surb, counter, &reply));
        session.cursor = new_cursor;
        session.sent_max = session.sent_max.max(new_cursor);
        session.sent_in_batch = true;
    }
}
