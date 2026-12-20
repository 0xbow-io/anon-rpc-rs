use std::fmt::Write as _;

use anon_rpc_wire_fuzz::{KIND_NAMES, exempt, generate, oracle_outcome};

const PER_KIND: usize = 24;
const ATTEMPTS_MAX: usize = 20_000;

struct Xorshift(u64);

impl Xorshift {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

fn quoted(text: &str) -> String {
    serde_json::to_string(text).expect("a string encodes")
}

fn main() {
    let mut out = String::from("{\n  \"cases\": [\n");
    let mut first = true;
    for (kind, name) in KIND_NAMES.iter().enumerate() {
        let mut rng = Xorshift(0x51ed_270b_27d4_eb2d ^ (kind as u64 + 1) << 8);
        let (mut accepted, mut refused) = (0, 0);
        for _ in 0..ATTEMPTS_MAX {
            if accepted >= PER_KIND && refused >= PER_KIND / 2 {
                break;
            }
            let data: Vec<u8> = (0..rng.next() % 256)
                .map(|_| rng.next().to_le_bytes()[0])
                .collect();
            let document = generate(kind, &data);
            if exempt(kind, document.as_bytes()) {
                continue;
            }
            let outcome = oracle_outcome(kind, document.as_bytes());
            let field = match &outcome {
                Ok(rendered) if accepted < PER_KIND => {
                    accepted += 1;
                    format!("\"rendered\": {}", quoted(rendered))
                }
                Err(message) if refused < PER_KIND / 2 => {
                    refused += 1;
                    format!("\"error\": {}", quoted(message))
                }
                _ => continue,
            };
            if !first {
                out.push_str(",\n");
            }
            first = false;
            let _ = write!(
                out,
                "    {{\"type\": \"{}\", \"document\": {}, {field}}}",
                name,
                quoted(&document)
            );
        }
    }
    out.push_str("\n  ]\n}\n");
    print!("{out}");
}
