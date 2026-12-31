use aes_gcm_siv::Aes256GcmSiv;
use anon_rpc_nym::rng::Drbg;

const GUID: &[u8] = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11";

enum Phase {
    Upgrade,
    Greet,
    Handshake,
    Proof { client: [u8; 32], signed: [u8; 64] },
    Claim,
    Open,
    Broken,
}

#[derive(Debug)]
pub enum Heard {
    Packet(Vec<u8>),
}

pub struct Gateway {
    key: ed25519::SigningKey,
    pub identity: [u8; 32],
    rng: Drbg,
    phase: Phase,
    input: Vec<u8>,
    pub output: Vec<u8>,
    cipher: Option<Aes256GcmSiv>,
    pub client: Option<[u8; 32]>,
    pub impostor: bool,
}

fn base64(bytes: &[u8]) -> String {
    const SYMBOLS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::new();
    for chunk in bytes.chunks(3) {
        let word = chunk
            .iter()
            .fold(0u32, |word, byte| word << 8 | u32::from(*byte))
            << (8 * (3 - chunk.len()));
        for place in 0..4 {
            let symbol = SYMBOLS[(word >> (18 - 6 * place) & 63) as usize];
            out.push(if place <= chunk.len() {
                char::from(symbol)
            } else {
                '='
            });
        }
    }
    out
}

fn numbers(text: &str) -> Vec<u8> {
    let list = text
        .split_once('[')
        .and_then(|(_, rest)| rest.split_once(']'));
    let list = list.map_or("", |(list, _)| list);
    list.split(',')
        .filter_map(|item| item.trim().parse().ok())
        .collect()
}

fn payload(data: &[u8]) -> String {
    let list: Vec<String> = data.iter().map(u8::to_string).collect();
    let list = list.join(",");
    format!(r#"{{"type":"handshakePayload","protocol_version":6,"data":[{list}]}}"#)
}

impl Gateway {
    pub fn new(seed: &[u8; 32], rng: &mut Drbg) -> Self {
        let key = ed25519::SigningKey::from_seed(seed);
        Self {
            identity: *key.public_key(),
            key,
            rng: Drbg::new(&rng.array()),
            phase: Phase::Upgrade,
            input: Vec::new(),
            output: Vec::new(),
            cipher: None,
            client: None,
            impostor: false,
        }
    }

    pub fn hang_up(&mut self) {
        self.phase = Phase::Upgrade;
        self.input.clear();
        self.output.clear();
        self.cipher = None;
        self.client = None;
    }

    pub fn is_open(&self) -> bool {
        matches!(self.phase, Phase::Open)
    }

    fn frame(&mut self, opcode: u8, body: &[u8]) {
        self.output.push(0x80 | opcode);
        match body.len() {
            len @ 0..=125 => self.output.extend(u8::try_from(len)),
            len => {
                self.output.push(126);
                self.output
                    .extend_from_slice(&u16::try_from(len).expect("a short frame").to_be_bytes());
            }
        }
        self.output.extend_from_slice(body);
    }

    pub fn push(&mut self, message: &[u8]) {
        let Some(cipher) = &self.cipher else {
            return;
        };
        let nonce = self.rng.array::<12>();
        let sealed = cipher.seal(&nonce, &[], message).expect("a short message");
        let mut body = vec![1, 1];
        body.extend_from_slice(&nonce);
        body.extend_from_slice(&sealed);
        self.frame(2, &body);
    }

    pub fn receive(&mut self, bytes: &[u8]) -> Vec<Heard> {
        self.input.extend_from_slice(bytes);
        let mut heard = Vec::new();
        if matches!(self.phase, Phase::Upgrade) && !self.upgrade() {
            return heard;
        }
        while let Some((opcode, body)) = self.take_frame() {
            match opcode {
                1 => self.on_text(&String::from_utf8(body).expect("text is UTF-8")),
                2 => heard.extend(self.on_binary(&body)),
                9 => self.frame(10, &body),
                _ => {}
            }
        }
        heard
    }

    fn upgrade(&mut self) -> bool {
        let Some(end) = self.input.windows(4).position(|four| four == b"\r\n\r\n") else {
            return false;
        };
        let head = String::from_utf8(self.input.drain(..end + 4).collect()).expect("ASCII");
        let header = |name: &str| {
            head.lines().find_map(|line| {
                let (found, value) = line.split_once(':')?;
                found
                    .eq_ignore_ascii_case(name)
                    .then(|| value.trim().to_owned())
            })
        };
        assert!(
            header("user-agent").is_none(),
            "the client names no browser"
        );
        let mut accept = header("sec-websocket-key").expect("a key").into_bytes();
        accept.extend_from_slice(GUID);
        let accept = base64(&sha1::sha1(&accept));
        self.output.extend_from_slice(
            format!(
                "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\n\
                 Connection: Upgrade\r\nSec-WebSocket-Accept: {accept}\r\n\r\n"
            )
            .as_bytes(),
        );
        self.phase = Phase::Greet;
        true
    }

    fn take_frame(&mut self) -> Option<(u8, Vec<u8>)> {
        let [first, second, ..] = *self.input.as_slice() else {
            return None;
        };
        assert!(second & 0x80 != 0, "a client masks its frames");
        let (len, at) = match second & 0x7f {
            126 => {
                let len = self.input.get(2..4)?;
                (usize::from(u16::from_be_bytes([len[0], len[1]])), 4)
            }
            127 => panic!("no client frame is that long"),
            len => (usize::from(len), 2),
        };
        if self.input.len() < at + 4 + len {
            return None;
        }
        let mask: Vec<u8> = self.input[at..at + 4].to_vec();
        let body = self.input[at + 4..at + 4 + len].iter().enumerate();
        let body = body.map(|(index, byte)| byte ^ mask[index % 4]).collect();
        self.input.drain(..at + 4 + len);
        Some((first & 0x0f, body))
    }

    fn on_text(&mut self, text: &str) {
        let phase = std::mem::replace(&mut self.phase, Phase::Broken);
        self.phase = match phase {
            Phase::Greet if text.contains("supportedProtocol") => {
                self.frame(1, br#"{"type":"supportedProtocol","version":7}"#);
                Phase::Handshake
            }
            Phase::Handshake => self.offer(&numbers(text)),
            Phase::Proof { client, signed } => self.check(&numbers(text), client, signed),
            Phase::Claim if text.contains("claimFreeTestnetBandwidth") => {
                let left = br#"{"type":"bandwidth","available_total":68719476736}"#;
                self.frame(1, left);
                Phase::Open
            }
            other => other,
        };
    }

    fn offer(&mut self, data: &[u8]) -> Phase {
        let client: [u8; 32] = data[..32].try_into().expect("an identity");
        let theirs: [u8; 32] = data[32..64].try_into().expect("an ephemeral key");
        let private = self.rng.array::<32>();
        let ours = x25519::x25519_base(&private);
        let mut key = [0u8; 32];
        let shared = x25519::x25519(&private, &theirs);
        blake3::hkdf(Some(&data[64..80]), &shared, &[], &mut key).expect("one output");
        let cipher = Aes256GcmSiv::new(&key);
        let signed = [ours, theirs].concat();
        let mut signature = self.key.sign(&signed).expect("a signature");
        if self.impostor {
            signature[7] ^= 1;
        }
        let nonce = self.rng.array::<12>();
        let sealed = cipher.seal(&nonce, &[], &signature).expect("short");
        let text = payload(&[&ours[..], &sealed, &nonce].concat());
        self.frame(1, text.as_bytes());
        self.cipher = Some(cipher);
        let signed = [theirs, ours].concat();
        Phase::Proof {
            client,
            signed: signed.try_into().expect("two keys"),
        }
    }

    fn check(&mut self, data: &[u8], client: [u8; 32], signed: [u8; 64]) -> Phase {
        let (sealed, nonce) = data.split_last_chunk::<12>().expect("a nonce");
        let cipher = self.cipher.as_ref().expect("a cipher");
        let signature = cipher.open(nonce, &[], sealed).expect("the shared key");
        let signature: &[u8; 64] = signature.as_slice().try_into().expect("a signature");
        ed25519::verify_strict(&client, &signed, signature).expect("the client's own");
        self.client = Some(client);
        self.frame(1, payload(&[1]).as_bytes());
        self.frame(
            1,
            br#"{"type":"register","protocol_version":6,"status":true}"#,
        );
        Phase::Claim
    }

    fn on_binary(&mut self, body: &[u8]) -> Option<Heard> {
        assert!(self.is_open(), "packets follow the handshake");
        assert_eq!(body[..2], [2, 1]);
        let nonce: &[u8; 12] = body[2..14].try_into().expect("a nonce");
        let cipher = self.cipher.as_ref()?;
        let packet = cipher
            .open(nonce, &[], &body[14..])
            .expect("the session key");
        Some(Heard::Packet(packet))
    }
}
