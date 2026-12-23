use anon_rpc_tor::cgo::{
    CGO_MATERIAL_LEN, CGO_STATE_LEN, CgoLayer, CgoRelayLayer, CgoState, Decrypt, Encrypt, Et, Prf,
    Uiv,
};

fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

fn arr<const N: usize>(text: &str) -> [u8; N] {
    hex(text).try_into().unwrap()
}

fn cell(tag: &str, rest: &str) -> [u8; 509] {
    arr(&format!("{tag}{rest}"))
}

fn vectors(kind: &str) -> Vec<Vec<String>> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors/cgo.txt");
    let text = std::fs::read_to_string(path).unwrap();
    text.lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| line.split(' ').map(str::to_owned).collect::<Vec<_>>())
        .filter(|fields| fields[0] == kind)
        .map(|fields| fields[1..].to_vec())
        .collect()
}

struct Xorshift(u64);

impl Xorshift {
    fn fill(&mut self, out: &mut [u8]) {
        for octet in out {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            *octet = self.0.to_le_bytes()[0];
        }
    }
}

fn state<D: anon_rpc_tor::cgo::EtDirection>(k: &str, n: &str, tag: &str) -> CgoState<D> {
    let seed: [u8; CGO_STATE_LEN] = arr(&format!("{k}{n}"));
    CgoState::resume(&seed, &arr(tag))
}

fn idle<D: anon_rpc_tor::cgo::EtDirection>() -> CgoState<D> {
    CgoState::new(&[0; CGO_STATE_LEN])
}

fn probe(seed: u64) -> [u8; 509] {
    let mut body = [0u8; 509];
    Xorshift(seed | 1).fill(&mut body[16..]);
    body
}

fn relay_forward_is(actual: &mut CgoRelayLayer, k: &str, n: &str, tag: &str) {
    let mut client = CgoLayer::from_states(state(k, n, tag), idle());
    let sent = probe(7);
    let mut body = sent;
    let claimed = client.originate(3, &mut body);
    assert_eq!(actual.decrypt_outbound(3, &mut body), Some(claimed));
    assert_eq!(body[16..], sent[16..]);
}

fn relay_backward_is(actual: &mut CgoRelayLayer, k: &str, n: &str, tag: &str) {
    let mut client = CgoLayer::from_states(idle(), state(k, n, tag));
    let sent = probe(9);
    let mut body = sent;
    let claimed = actual.originate(3, &mut body);
    assert_eq!(client.decrypt_inbound(3, &mut body), Some(claimed));
    assert_eq!(body[16..], sent[16..]);
}

fn client_forward_is(actual: &mut CgoLayer, k: &str, n: &str, tag: &str) {
    let mut relay = CgoRelayLayer::from_states(state(k, n, tag), idle());
    let sent = probe(11);
    let mut body = sent;
    let claimed = actual.originate(9, &mut body);
    assert_eq!(relay.decrypt_outbound(9, &mut body), Some(claimed));
    assert_eq!(body[16..], sent[16..]);
}

#[test]
fn et_matches_the_reference() {
    let cases = vectors("et");
    assert_eq!(cases.len(), 20);
    for v in cases {
        let keys: [u8; 32] = arr(&v[1]);
        let tweak = hex(&v[2]);
        let tag: [u8; 16] = tweak[..16].try_into().unwrap();
        let payload: [u8; 493] = tweak[17..].try_into().unwrap();
        let mut block: [u8; 16] = arr(&v[3]);
        if v[0] == "1" {
            Et::<Encrypt>::new(&keys).apply(&tag, tweak[16], &payload, &mut block);
        } else {
            Et::<Decrypt>::new(&keys).apply(&tag, tweak[16], &payload, &mut block);
        }
        assert_eq!(block, arr::<16>(&v[4]));
    }
}

#[test]
fn prf_matches_the_reference() {
    let cases = vectors("prf");
    assert_eq!(cases.len(), 20);
    for v in cases {
        let mut prf = Prf::new(&arr(&v[0]));
        let tweak: [u8; 16] = arr(&v[2]);
        if v[1] == "0" {
            let mut payload = [0u8; 493];
            prf.xor_payload(&tweak, &mut payload);
            assert_eq!(payload, arr::<493>(&v[3]));
        } else {
            assert_eq!(prf.update_stream(&tweak), arr::<80>(&v[3]));
        }
    }
}

#[test]
fn uiv_matches_the_reference() {
    let cases = vectors("uiv");
    assert_eq!(cases.len(), 12);
    for v in cases {
        let keys: [u8; 64] = arr(&v[1]);
        let tweak = hex(&v[2]);
        let tag: [u8; 16] = tweak[..16].try_into().unwrap();
        let mut body = cell(&v[3], &v[4]);
        if v[0] == "1" {
            Uiv::<Encrypt>::new(&keys).encrypt(&tag, tweak[16], &mut body);
        } else {
            Uiv::<Decrypt>::new(&keys).decrypt(&tag, tweak[16], &mut body);
        }
        assert_eq!(body, cell(&v[5], &v[6]));
    }
}

#[test]
fn uiv_update_matches_the_reference() {
    let cases = vectors("update");
    assert_eq!(cases.len(), 10);
    for (i, v) in cases.iter().enumerate() {
        let mut uiv = Uiv::<Encrypt>::new(&arr(&v[0]));
        let mut nonce: [u8; 16] = arr(&v[1]);
        uiv.update(&mut nonce);
        assert_eq!(nonce, arr::<16>(&v[3]));
        let mut fresh = Uiv::<Encrypt>::new(&arr(&v[2]));
        let tag = [u8::try_from(i).unwrap(); 16];
        let (mut ours, mut theirs) = (probe(i as u64), probe(i as u64));
        uiv.encrypt(&tag, 3, &mut ours);
        fresh.encrypt(&tag, 3, &mut theirs);
        assert_eq!(ours, theirs);
    }
}

#[test]
fn relay_layers_match_the_reference() {
    let cases = vectors("relay");
    assert_eq!(cases.len(), 12);
    for v in cases {
        let ad = arr::<1>(&v[4])[0];
        let mut body = cell(&v[5], &v[6]);
        let here = state(&v[1], &v[2], &v[3]);
        let mut layer = if v[0] == "1" {
            let mut layer = CgoRelayLayer::from_states(idle(), here);
            layer.encrypt_inbound(ad, &mut body);
            layer
        } else {
            let mut layer = CgoRelayLayer::from_states(here, idle());
            let _ = layer.decrypt_outbound(ad, &mut body);
            layer
        };
        assert_eq!(body, cell(&v[10], &v[11]));
        if v[0] == "1" {
            relay_backward_is(&mut layer, &v[7], &v[8], &v[9]);
        } else {
            relay_forward_is(&mut layer, &v[7], &v[8], &v[9]);
        }
    }
}

#[test]
fn relay_originate_matches_the_reference() {
    let cases = vectors("relay-originate");
    assert_eq!(cases.len(), 6);
    for v in cases {
        let mut layer = CgoRelayLayer::from_states(idle(), state(&v[0], &v[1], &v[2]));
        let mut body = [0u8; 509];
        body[16..].copy_from_slice(&hex(&v[4]));
        layer.originate(arr::<1>(&v[3])[0], &mut body);
        assert_eq!(body, cell(&v[8], &v[9]));
        relay_backward_is(&mut layer, &v[5], &v[6], &v[7]);
    }
}

#[test]
fn client_originate_matches_the_reference() {
    let cases = vectors("client-originate");
    assert_eq!(cases.len(), 14);
    for v in cases {
        let mut layers: Vec<CgoLayer> = (0..3)
            .map(|i| CgoLayer::from_states(state(&v[3 * i], &v[3 * i + 1], &v[3 * i + 2]), idle()))
            .collect();
        let hop: usize = v[9].parse().unwrap();
        let ad = arr::<1>(&v[10])[0];
        let mut body = [0u8; 509];
        body[16..].copy_from_slice(&hex(&v[11]));
        layers[hop - 1].originate(ad, &mut body);
        for layer in layers[..hop - 1].iter_mut().rev() {
            layer.encrypt_outbound(ad, &mut body);
        }
        assert_eq!(body, cell(&v[21], &v[22]));
        for (i, layer) in layers.iter_mut().enumerate() {
            client_forward_is(layer, &v[12 + 3 * i], &v[13 + 3 * i], &v[14 + 3 * i]);
        }
    }
}

fn circuit(rng: &mut Xorshift, hops: usize) -> (Vec<CgoLayer>, Vec<CgoRelayLayer>) {
    let mut clients = Vec::new();
    let mut relays = Vec::new();
    for _ in 0..hops {
        let mut material = [0u8; CGO_MATERIAL_LEN];
        rng.fill(&mut material);
        let (client, bound) = CgoLayer::new(&material);
        let (relay, binding) = CgoRelayLayer::new(&material);
        assert_eq!(bound, binding);
        clients.push(client);
        relays.push(relay);
    }
    (clients, relays)
}

fn send_forward(
    clients: &mut [CgoLayer],
    relays: &mut [CgoRelayLayer],
    hop: usize,
    rng: &mut Xorshift,
) {
    let mut body = [0u8; 509];
    rng.fill(&mut body[16..]);
    let sent = body;
    let ad = if hop == 0 { 9 } else { 3 };
    let tag = clients[hop].originate(ad, &mut body);
    for layer in clients[..hop].iter_mut().rev() {
        layer.encrypt_outbound(ad, &mut body);
    }
    for (i, relay) in relays.iter_mut().enumerate().take(hop + 1) {
        let seen = relay.decrypt_outbound(ad, &mut body);
        assert_eq!(seen.is_some(), i == hop, "hop {i} of {hop}");
        if i == hop {
            assert_eq!(seen, Some(tag));
        }
    }
    assert_eq!(body[16..], sent[16..]);
}

fn send_backward(
    clients: &mut [CgoLayer],
    relays: &mut [CgoRelayLayer],
    hop: usize,
    rng: &mut Xorshift,
    flip: Option<usize>,
) {
    let mut body = [0u8; 509];
    rng.fill(&mut body[16..]);
    let sent = body;
    let tag = relays[hop].originate(3, &mut body);
    for relay in relays[..hop].iter_mut().rev() {
        relay.encrypt_inbound(3, &mut body);
    }
    if let Some(bit) = flip {
        body[bit / 8] ^= 1 << (bit % 8);
    }
    for (i, client) in clients.iter_mut().enumerate().take(hop + 1) {
        let seen = client.decrypt_inbound(3, &mut body);
        if flip.is_some() {
            assert_eq!(seen, None, "a flipped bit is recognized at hop {i}");
        } else if i == hop {
            assert_eq!(seen, Some(tag));
            assert_eq!(body[16..], sent[16..]);
        } else {
            assert_eq!(seen, None);
        }
    }
}

#[test]
fn layers_round_trip_by_seed() {
    for seed in 1..=64u64 {
        let mut rng = Xorshift(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let hops = 1 + usize::try_from(seed % 3).unwrap();
        let (mut clients, mut relays) = circuit(&mut rng, hops);
        for round in 0..24 {
            let mut pick = [0u8; 2];
            rng.fill(&mut pick);
            let hop = usize::from(pick[0]) % hops;
            if pick[1] % 2 == 0 {
                send_forward(&mut clients, &mut relays, hop, &mut rng);
            } else {
                send_backward(&mut clients, &mut relays, hop, &mut rng, None);
            }
            assert!(round < 24);
        }
    }
}

#[test]
fn a_flipped_bit_is_never_recognized() {
    let mut rng = Xorshift(0x5eed);
    for bit in (0..509 * 8).step_by(37) {
        let (mut clients, mut relays) = circuit(&mut rng, 3);
        send_backward(&mut clients, &mut relays, 2, &mut rng, Some(bit));
    }
}

#[test]
fn client_crypt_originates_the_reference_cells() {
    for v in vectors("client-originate") {
        let mut crypt = anon_rpc_tor::crypt::ClientCrypt::new();
        for i in 0..3 {
            let forward = state(&v[3 * i], &v[3 * i + 1], &v[3 * i + 2]);
            crypt
                .push_cgo(CgoLayer::from_states(forward, idle()))
                .unwrap();
        }
        let hop: usize = v[9].parse().unwrap();
        let mut body = [0u8; 509];
        body[16..].copy_from_slice(&hex(&v[11]));
        let tag = crypt
            .encrypt(hop - 1, arr::<1>(&v[10])[0], &mut body)
            .unwrap();
        assert_eq!(body, cell(&v[21], &v[22]));
        assert_eq!(tag.len(), 16);
        if hop == 1 {
            assert_eq!(tag.as_slice(), &body[..16]);
        }
    }
}
