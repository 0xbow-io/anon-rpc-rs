//! Writes the WHATWG vectors in `../crates/http-url/tests/urltestdata.json` to `corpus/parse`
//! (each input and base) and `corpus/join` (each input after its `http:` or `https:` base).

use http_url_fuzz::BASE_SEPARATOR;

fn main() {
    let root = env!("CARGO_MANIFEST_DIR");
    let vectors =
        std::fs::read_to_string(format!("{root}/../crates/http-url/tests/urltestdata.json"))
            .expect("the WHATWG vectors");
    let cases: Vec<serde_json::Value> = serde_json::from_str(&vectors).expect("a JSON array");
    let mut parse = std::collections::BTreeSet::new();
    let mut join = std::collections::BTreeSet::new();
    for case in &cases {
        let Some(input) = case.get("input").and_then(serde_json::Value::as_str) else {
            continue;
        };
        parse.insert(input.as_bytes().to_vec());
        if let Some(base) = case.get("base").and_then(serde_json::Value::as_str) {
            parse.insert(base.as_bytes().to_vec());
            if base.starts_with("http:") || base.starts_with("https:") {
                let mut data = base.as_bytes().to_vec();
                data.push(BASE_SEPARATOR);
                data.extend_from_slice(input.as_bytes());
                join.insert(data);
            }
        }
    }
    for (target, inputs) in [("parse", &parse), ("join", &join)] {
        let dir = format!("{root}/corpus/{target}");
        std::fs::create_dir_all(&dir).expect("the corpus directory");
        for (index, data) in inputs.iter().enumerate() {
            std::fs::write(format!("{dir}/wpt-{index:04}"), data).expect("a corpus file");
        }
        println!("{target}: {} inputs", inputs.len());
    }
}
