use anon_rpc_tor::crypt::{ClientCrypt, SendmeTag, TOR1_MATERIAL_LEN, Tor1Layer};

const RELAY: u8 = 3;

const BODY_LEN: usize = 509;

fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

fn to_hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    bytes
        .iter()
        .flat_map(|b| [DIGITS[usize::from(b >> 4)], DIGITS[usize::from(b & 15)]])
        .map(char::from)
        .collect()
}

fn field<'a>(fields: &[&'a str], key: &str) -> &'a str {
    fields
        .iter()
        .find_map(|f| f.strip_prefix(key)?.strip_prefix('='))
        .unwrap()
}

fn list(text: &str) -> Vec<Vec<u8>> {
    text.split(',').map(hex).collect()
}

fn body(octets: &[u8]) -> [u8; BODY_LEN] {
    octets.try_into().unwrap()
}

fn client(materials: &str, as_relay: bool) -> ClientCrypt {
    let mut crypt = ClientCrypt::new();
    for material in list(materials) {
        let mut material: [u8; TOR1_MATERIAL_LEN] = material.try_into().unwrap();
        if as_relay {
            let (digests, rest) = material.split_at_mut(40);
            let (df, db) = digests.split_at_mut(20);
            df.swap_with_slice(db);
            let (kf, rest) = rest.split_at_mut(16);
            kf.swap_with_slice(&mut rest[..16]);
        }
        crypt.push(Tor1Layer::new(&material).0).unwrap();
    }
    crypt
}

fn received(result: Option<(usize, SendmeTag)>, body: &[u8]) -> String {
    match result {
        Some((hop, tag)) => format!("{hop}:{}:{}", to_hex(tag.as_slice()), to_hex(body)),
        None => format!("none:{}", to_hex(body)),
    }
}

fn send(fields: &[&str]) -> String {
    let hop: usize = field(fields, "hop").parse().unwrap();
    let mut crypt = client(field(fields, "layers"), false);
    let mut out = Vec::new();
    for plain in list(field(fields, "bodies")) {
        let mut cell = body(&plain);
        let tag = crypt.encrypt(hop, RELAY, &mut cell).unwrap();
        out.push(format!("{}:{}", to_hex(&cell), to_hex(tag.as_slice())));
    }
    out.join(",")
}

fn reply(fields: &[&str]) -> String {
    let hop: usize = field(fields, "hop").parse().unwrap();
    let mut relays = client(field(fields, "relays"), true);
    let mut crypt = client(field(fields, "client"), false);
    let mut out = Vec::new();
    for plain in list(field(fields, "bodies")) {
        let mut cell = body(&plain);
        relays.encrypt(hop, RELAY, &mut cell).unwrap();
        let sent = to_hex(&cell);
        let result = crypt.decrypt(RELAY, &mut cell);
        out.push(format!("{sent}:{}", received(result, &cell)));
    }
    out.join(",")
}

fn recv(fields: &[&str]) -> String {
    let mut crypt = client(field(fields, "layers"), false);
    let mut out = Vec::new();
    for encrypted in list(field(fields, "cells")) {
        let mut cell = body(&encrypted);
        let result = crypt.decrypt(RELAY, &mut cell);
        out.push(received(result, &cell));
    }
    out.join(",")
}

pub(super) fn run(kind: &str, fields: &[&str]) -> Option<String> {
    let result = match kind {
        "tor1-send" => send(fields),
        "tor1-reply" => reply(fields),
        "tor1-recv" => recv(fields),
        _ => return None,
    };
    Some(format!("{kind} {result}"))
}
