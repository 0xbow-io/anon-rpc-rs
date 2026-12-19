use std::io::{BufRead, Write};

use inflate_decoder::Wrapper;
use inflate_decoder_fuzz::oracle::one_shot;

fn unhex(text: &str) -> Vec<u8> {
    if text == "-" {
        return Vec::new();
    }
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).expect("a hex byte"))
        .collect()
}

fn main() {
    let stdout = std::io::stdout();
    let mut out = stdout.lock();
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("a line");
        if line.starts_with('#') {
            writeln!(out, "{line}").expect("written");
            continue;
        }
        let [wrapper, cap, stream] = line.split(' ').collect::<Vec<_>>()[..] else {
            panic!("malformed case {line}");
        };
        let wrapper_kind = match wrapper {
            "z" => Wrapper::Zlib,
            "g" => Wrapper::Gzip,
            _ => panic!("unknown wrapper {wrapper}"),
        };
        let cap_bytes = (cap != "-").then(|| cap.parse().expect("a cap"));
        let verdict = one_shot(wrapper_kind, &unhex(stream), cap_bytes);
        let line = verdict.line();
        assert!(
            !line.contains("unknown"),
            "zlib-rs gave a message the crate lacks: {line}"
        );
        writeln!(out, "{wrapper} {cap} {stream} {line}").expect("written");
    }
}
