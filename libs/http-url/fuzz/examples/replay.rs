//! Runs every file in `corpus/parse` and `corpus/join`, or in the directories given as
//! `parse=<dir>` and `join=<dir>`, through the differential checks and prints the counts.

use http_url_fuzz::{Counts, check_join, check_parse};

fn replay(target: &str, dir: &str) {
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .and_then(Iterator::collect::<Result<Vec<_>, _>>)
        .unwrap_or_else(|error| panic!("{dir}: {error}"))
        .iter()
        .map(std::fs::DirEntry::path)
        .collect();
    paths.sort();
    let mut counts = Counts::default();
    for path in &paths {
        let data = std::fs::read(path).expect("a corpus file");
        match target {
            "parse" => check_parse(&data, &mut counts),
            _ => check_join(&data, &mut counts),
        }
    }
    println!("{target}: {} inputs from {dir}: {counts:?}", paths.len());
}

fn main() {
    let root = env!("CARGO_MANIFEST_DIR");
    let mut dirs = vec![
        ("parse", format!("{root}/corpus/parse")),
        ("join", format!("{root}/corpus/join")),
    ];
    for argument in std::env::args().skip(1) {
        match argument.split_once('=') {
            Some(("parse", dir)) => dir.clone_into(&mut dirs[0].1),
            Some(("join", dir)) => dir.clone_into(&mut dirs[1].1),
            _ => panic!("expected parse=<dir> or join=<dir>, got {argument}"),
        }
    }
    for (target, dir) in &dirs {
        replay(target, dir);
    }
}
