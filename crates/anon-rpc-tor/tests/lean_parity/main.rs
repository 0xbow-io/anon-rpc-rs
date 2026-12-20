//! The crate against the Lean models on the parity vectors (`lean/parity/vectors.txt`): every line
//! runs through the crate and must give the line the Lean model printed
//! (`lean/parity/expected.txt`). `lean/check.sh` runs this test after the Lean side. Each kind's
//! driver is in its own module.

mod dir;
mod link;
mod path;
mod tor1;

const PARITY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/lean/parity/");

fn read(name: &str) -> String {
    std::fs::read_to_string(format!("{PARITY}{name}")).unwrap()
}

#[test]
fn crate_matches_lean_model() {
    let vectors = read("vectors.txt");
    let expected = read("expected.txt");
    let mut expected = expected.lines();
    for (number, line) in vectors.lines().enumerate() {
        let fields: Vec<&str> = line.split(' ').collect();
        let (kind, rest) = fields.split_first().unwrap();
        let got = dir::run(kind, rest)
            .or_else(|| link::run(kind, rest))
            .or_else(|| path::run(kind, rest))
            .or_else(|| tor1::run(kind, rest))
            .unwrap_or_else(|| panic!("unknown vector {line}"));
        assert_eq!(
            Some(got.as_str()),
            expected.next(),
            "vector {}: {}",
            number + 1,
            line.get(..80).unwrap_or(line)
        );
    }
    assert_eq!(
        expected.next(),
        None,
        "expected.txt has more lines than vectors.txt"
    );
}
