use anon_rpc_tor::crypt::{ClientCrypt, TOR1_MATERIAL_LEN, Tor1Layer};

fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

#[test]
fn tor1_matches_tor() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors/cell_crypt.txt");
    let text = std::fs::read_to_string(path).unwrap();
    let mut crypt = ClientCrypt::new();
    let mut seed = Vec::new();
    let mut expected = Vec::new();
    for line in text.lines().filter(|l| !l.starts_with('#')) {
        let (kind, rest) = line.split_once(' ').unwrap();
        let (_, value) = rest.rsplit_once('=').unwrap();
        match kind {
            "layer" => {
                let material: [u8; TOR1_MATERIAL_LEN] = hex(value).try_into().unwrap();
                crypt.push(Tor1Layer::new(&material).0).unwrap();
            }
            "seed" => seed = hex(value),
            "cell" => {
                let index: usize = rest.split(['=', ' ']).nth(1).unwrap().parse().unwrap();
                expected.push((index, hex(value)));
            }
            _ => panic!("unknown kind {kind}"),
        }
    }
    let mut stream = keccak_kmac::Shake256::new();
    stream.update(&seed);
    let mut stream = stream.finalize();
    let mut checked = 0;
    for index in 0..=expected.last().unwrap().0 {
        let mut body = [0u8; 509];
        body[0] = 2;
        body[4] = 1;
        body[9] = 1;
        body[10] = 242;
        stream.squeeze(&mut body[11..]);
        crypt.encrypt(2, 3, &mut body).unwrap();
        if let Some((_, want)) = expected.iter().find(|(i, _)| *i == index) {
            assert_eq!(body.to_vec(), *want, "cell {index}");
            checked += 1;
        }
    }
    assert_eq!(checked, 8);
}
