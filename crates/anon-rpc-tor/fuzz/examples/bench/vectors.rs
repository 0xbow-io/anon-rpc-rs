use std::collections::BTreeMap;

pub fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).expect("hex"))
        .collect()
}

fn read(name: &str) -> String {
    let path = format!("{}/../tests/vectors/{name}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(path).expect("vector file")
}

pub struct Channel {
    pub now_s: u64,
    pub certs: Vec<(u8, Vec<u8>)>,
    pub tls_digest: [u8; 32],
    pub ed_id: [u8; 32],
    pub rsa_id: [u8; 20],
}

impl Channel {
    pub fn load() -> Self {
        let mut v = Self {
            now_s: 0,
            certs: Vec::new(),
            tls_digest: [0; 32],
            ed_id: [0; 32],
            rsa_id: [0; 20],
        };
        for line in read("channel.txt").lines().filter(|l| !l.starts_with('#')) {
            let (kind, rest) = line.split_once(' ').expect("kind");
            let (_, value) = rest.rsplit_once('=').expect("value");
            match kind {
                "now_s" => v.now_s = value.parse().expect("number"),
                "cert" => {
                    let cert_type = rest.split(['=', ' ']).nth(1).expect("type");
                    v.certs.push((cert_type.parse().expect("type"), hex(value)));
                }
                "tls_digest" => v.tls_digest = hex(value).try_into().expect("32"),
                "ed_id" => v.ed_id = hex(value).try_into().expect("32"),
                "rsa_id" => v.rsa_id = hex(value).try_into().expect("20"),
                _ => panic!("unknown kind {kind}"),
            }
        }
        v
    }

    pub fn cert(&self, cert_type: u8) -> &[u8] {
        &self
            .certs
            .iter()
            .find(|(t, _)| *t == cert_type)
            .expect("present")
            .1
    }
}

pub fn certs_body(certs: &[(u8, Vec<u8>)]) -> Vec<u8> {
    let mut body = vec![u8::try_from(certs.len()).expect("few")];
    for (cert_type, cert) in certs {
        body.push(*cert_type);
        body.extend_from_slice(&u16::try_from(cert.len()).expect("short").to_be_bytes());
        body.extend_from_slice(cert);
    }
    body
}

pub fn handshakes() -> Vec<(String, BTreeMap<String, Vec<u8>>)> {
    read("handshake.txt")
        .lines()
        .filter(|l| !l.starts_with('#') && !l.is_empty())
        .map(|line| {
            let mut words = line.split(' ');
            let kind = words.next().expect("kind").to_owned();
            let fields = words
                .filter_map(|w| w.split_once('='))
                .map(|(k, v)| (k.to_owned(), hex(v)))
                .collect();
            (kind, fields)
        })
        .collect()
}
