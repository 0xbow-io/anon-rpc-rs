use anon_rpc_nox::exit_rules::hello_message;
use anon_rpc_nox::primitives::sha256_public;

pub const FRAME_HEAD: usize = 8;
pub const RESPONSE_MAX: usize = 4 << 20;

pub fn expand(label: &[u8], len: usize) -> Vec<u8> {
    let digest = sha256_public(&[label]);
    let mut state = digest
        .first_chunk()
        .map_or(0, |head| u64::from_be_bytes(*head));
    let mut out = vec![0; len.next_multiple_of(8)];
    for chunk in out.as_chunks_mut().0 {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut word = state;
        word = (word ^ (word >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        word = (word ^ (word >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        word ^= word >> 31;
        *chunk = word.to_be_bytes();
    }
    out.truncate(len);
    out
}

pub fn hello_reply(hello: &[u8]) -> Vec<u8> {
    let digest = sha256_public(&[b"hello", hello]);
    expand(&digest, 1_000 + usize::from(digest[0]) * 20)
}

pub fn frame(response_len: u32, body: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&response_len.to_be_bytes());
    out.extend_from_slice(&u32::try_from(body.len()).unwrap_or(0).to_be_bytes());
    out.extend_from_slice(body);
    out
}

pub fn frame_reply(frame: &[u8]) -> Vec<u8> {
    let len = frame
        .get(..4)
        .and_then(|head| head.try_into().ok())
        .map_or(0, u32::from_be_bytes);
    let len = usize::try_from(len).unwrap_or(0).min(RESPONSE_MAX);
    expand(&sha256_public(&[b"frame", frame]), len)
}

#[derive(Default)]
pub struct Server {
    inbound: Vec<u8>,
    greeted: bool,
    pub produced: Vec<u8>,
    pub closed: bool,
}

impl Server {
    pub fn feed(&mut self, data: &[u8], close: bool) {
        self.inbound.extend_from_slice(data);
        if !self.greeted && hello_message(&self.inbound).is_ok() {
            let reply = hello_reply(&self.inbound);
            self.produced.extend_from_slice(&reply);
            self.inbound.clear();
            self.greeted = true;
        }
        while self.greeted && self.inbound.len() >= FRAME_HEAD {
            let body = u32::from_be_bytes([
                self.inbound[4],
                self.inbound[5],
                self.inbound[6],
                self.inbound[7],
            ]);
            let total = FRAME_HEAD + usize::try_from(body).unwrap_or(usize::MAX - FRAME_HEAD);
            if self.inbound.len() < total {
                break;
            }
            let frame: Vec<u8> = self.inbound.drain(..total).collect();
            let reply = frame_reply(&frame);
            self.produced.extend_from_slice(&reply);
        }
        if close {
            self.closed = true;
        }
    }
}

pub fn client_hello(host: &str, seed: &[u8]) -> Vec<u8> {
    let mut extensions = Vec::new();
    let name = host.as_bytes();
    let name_len = u16::try_from(name.len()).unwrap_or(0);
    let mut sni = Vec::new();
    sni.extend_from_slice(&(name_len + 3).to_be_bytes());
    sni.push(0);
    sni.extend_from_slice(&name_len.to_be_bytes());
    sni.extend_from_slice(name);
    push_extension(&mut extensions, 0, &sni);
    let alpn = [0, 9, 8, b'h', b't', b't', b'p', b'/', b'1', b'.', b'1'];
    push_extension(&mut extensions, 16, &alpn);
    push_extension(&mut extensions, 43, &[2, 3, 4]);
    let mut body = vec![3, 3];
    body.extend_from_slice(&expand(seed, 32));
    body.push(0);
    body.extend_from_slice(&[0, 2, 0x13, 0x01, 1, 0]);
    body.extend_from_slice(&u16::try_from(extensions.len()).unwrap_or(0).to_be_bytes());
    body.extend_from_slice(&extensions);
    let mut message = vec![1];
    let len = u32::try_from(body.len()).unwrap_or(0).to_be_bytes();
    message.extend_from_slice(&len[1..]);
    message.extend_from_slice(&body);
    let mut record = vec![22, 3, 1];
    record.extend_from_slice(&u16::try_from(message.len()).unwrap_or(0).to_be_bytes());
    record.extend_from_slice(&message);
    record
}

fn push_extension(out: &mut Vec<u8>, kind: u16, body: &[u8]) {
    out.extend_from_slice(&kind.to_be_bytes());
    out.extend_from_slice(&u16::try_from(body.len()).unwrap_or(0).to_be_bytes());
    out.extend_from_slice(body);
}
