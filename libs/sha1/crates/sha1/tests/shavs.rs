use sha1::{BLOCK_LEN, sha1};

fn hex(text: &str) -> Vec<u8> {
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

fn records(name: &str) -> Vec<(String, String)> {
    let path = format!("{}/tests/data/{name}", env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(path).unwrap();
    text.lines()
        .filter_map(|line| line.split_once(" = "))
        .map(|(key, value)| (key.trim().to_owned(), value.trim().to_owned()))
        .collect()
}

fn messages(name: &str) -> usize {
    let (mut checked, mut length, mut message) = (0, 0, Vec::new());
    for (key, value) in records(name) {
        match key.as_str() {
            "Len" => length = value.parse::<usize>().unwrap() / 8,
            "Msg" => message = hex(&value)[..length].to_vec(),
            "MD" => {
                assert_eq!(
                    sha1(&message).to_vec(),
                    hex(&value),
                    "{name} length {length}"
                );
                let mut split = sha1::Sha1::new();
                for piece in message.chunks(7) {
                    split.update(piece);
                }
                assert_eq!(split.finalize().to_vec(), hex(&value));
                checked += 1;
            }
            _ => {}
        }
    }
    checked
}

fn monte(name: &str) -> usize {
    let records = records(name);
    let seed = hex(&records.iter().find(|(key, _)| key == "Seed").unwrap().1);
    let mut chain = [seed.clone(), seed.clone(), seed];
    let mut checked = 0;
    for (_, expected) in records.iter().filter(|(key, _)| key == "MD") {
        for _ in 0..1000 {
            let next = sha1(&chain.concat()).to_vec();
            chain = [chain[1].clone(), chain[2].clone(), next];
        }
        assert_eq!(chain[2], hex(expected), "{name} checkpoint {checked}");
        let last = chain[2].clone();
        chain = [last.clone(), last.clone(), last];
        checked += 1;
    }
    checked
}

#[test]
fn sha1_matches_shavs() {
    assert_eq!(messages("SHA1ShortMsg.rsp"), BLOCK_LEN + 1);
    assert!(messages("SHA1LongMsg.rsp") >= 16);
    assert_eq!(monte("SHA1Monte.rsp"), 100);
}
