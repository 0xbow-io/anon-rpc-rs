use tls_client::codec::Reader;

pub mod ht {
    pub const CLIENT_HELLO: u8 = 1;
    pub const SERVER_HELLO: u8 = 2;
    pub const NEW_SESSION_TICKET: u8 = 4;
    pub const ENCRYPTED_EXTENSIONS: u8 = 8;
    pub const CERTIFICATE: u8 = 11;
    pub const CERTIFICATE_REQUEST: u8 = 13;
    pub const CERTIFICATE_VERIFY: u8 = 15;
    pub const FINISHED: u8 = 20;
    pub const KEY_UPDATE: u8 = 24;
}

pub mod ext {
    pub const SUPPORTED_GROUPS: u16 = 10;
    pub const SIGNATURE_ALGORITHMS: u16 = 13;
    pub const ALPN: u16 = 16;
    pub const SUPPORTED_VERSIONS: u16 = 43;
    pub const COOKIE: u16 = 44;
    pub const KEY_SHARE: u16 = 51;
    pub const UNKNOWN: u16 = 0xfe00;
}

pub mod ct {
    pub const CHANGE_CIPHER_SPEC: u8 = 20;
    pub const ALERT: u8 = 21;
    pub const HANDSHAKE: u8 = 22;
    pub const APPLICATION_DATA: u8 = 23;
}

pub fn vector(width: usize, body: &[u8]) -> Vec<u8> {
    let len = body.len().to_be_bytes();
    let mut out = len[len.len() - width..].to_vec();
    out.extend_from_slice(body);
    out
}

pub fn handshake(t: u8, body: &[u8]) -> Vec<u8> {
    let mut out = vec![t];
    out.extend(vector(3, body));
    out
}

pub fn extension(t: u16, data: &[u8]) -> Vec<u8> {
    let mut out = t.to_be_bytes().to_vec();
    out.extend(vector(2, data));
    out
}

pub fn plaintext_record(t: u8, body: &[u8]) -> Vec<u8> {
    let mut out = vec![t, 3, 3];
    out.extend(vector(2, body));
    out
}

const MAX_RECORDS: usize = 64;

pub fn records(out: &[u8]) -> Vec<(u8, Vec<u8>)> {
    let mut r = Reader::new(out);
    let mut list = Vec::new();
    while list.len() < MAX_RECORDS && out.len() - r.position() >= 5 {
        let t = r.u8().expect("a header");
        r.take(2).expect("a header");
        let Ok(body) = r.vector(2, 0, 0xffff) else {
            break;
        };
        list.push((t, body.to_vec()));
    }
    list
}

pub fn messages(data: &[u8]) -> Vec<Vec<u8>> {
    let mut r = Reader::new(data);
    let mut list = Vec::new();
    while list.len() < MAX_RECORDS && !r.is_empty() {
        let at = r.position();
        r.u8().expect("a type");
        let body = r.vector(3, 0, 0x00ff_ffff).expect("a whole message");
        list.push(data[at..at + 4 + body.len()].to_vec());
    }
    list
}

#[derive(Clone, Debug, Default)]
pub struct Hello {
    pub message: Vec<u8>,
    pub session_id: Vec<u8>,
    pub suites: Vec<u16>,
    pub groups: Vec<u16>,
    pub shares: Vec<(u16, Vec<u8>)>,
    pub schemes: Vec<u16>,
    pub alpn: Vec<Vec<u8>>,
    pub cookie: Option<Vec<u8>>,
}

fn u16s(b: &[u8]) -> Vec<u16> {
    b.chunks(2)
        .map(|c| u16::from_be_bytes([c[0], c[1]]))
        .collect()
}

pub fn hello(message: &[u8]) -> Hello {
    assert_eq!(
        message[0],
        ht::CLIENT_HELLO,
        "the client's first message is a ClientHello"
    );
    let mut hello = Hello {
        message: message.to_vec(),
        ..Hello::default()
    };
    let mut reader = Reader::new(&message[4..]);
    reader.take(34).expect("version and random");
    hello.session_id = reader.vector(1, 0, 32).expect("session id").to_vec();
    hello.suites = u16s(reader.vector(2, 2, 0xfffe).expect("suites"));
    reader.vector(1, 1, 255).expect("compression");
    let mut exts = Reader::new(reader.vector(2, 8, 0xffff).expect("extensions"));
    reader.finish().expect("nothing after the extensions");
    while !exts.is_empty() {
        let ty = exts.u16().expect("type");
        let mut data = Reader::new(exts.vector(2, 0, 0xffff).expect("data"));
        match ty {
            ext::SUPPORTED_GROUPS => {
                hello.groups = u16s(data.vector(2, 2, 0xffff).expect("groups"));
            }
            ext::SIGNATURE_ALGORITHMS => {
                hello.schemes = u16s(data.vector(2, 2, 0xfffe).expect("schemes"));
            }
            ext::KEY_SHARE => {
                let mut shares = Reader::new(data.vector(2, 0, 0xffff).expect("shares"));
                while !shares.is_empty() {
                    let group = shares.u16().expect("group");
                    hello
                        .shares
                        .push((group, shares.vector(2, 1, 0xffff).expect("share").to_vec()));
                }
            }
            ext::ALPN => {
                let mut protocols = Reader::new(data.vector(2, 2, 0xffff).expect("protocols"));
                while !protocols.is_empty() {
                    hello
                        .alpn
                        .push(protocols.vector(1, 1, 255).expect("protocol").to_vec());
                }
            }
            ext::COOKIE => hello.cookie = Some(data.vector(2, 1, 0xffff).expect("cookie").to_vec()),
            _ => {}
        }
    }
    hello
}
