use inflate_decoder::{Error, Inflate, Status, Wrapper, decompress};

const VECTORS: &str = include_str!("../vectors/inflate.txt");
const VECTOR_COUNT: usize = 881;
const PIECE_BYTES: [usize; 4] = [1, 7, 64, 4096];

fn octets(text: &str) -> Vec<u8> {
    if text == "-" {
        return Vec::new();
    }
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).expect("a hex octet"))
        .collect()
}

fn fault(name: &str) -> Error {
    *Error::ALL
        .iter()
        .find(|fault| format!("{fault:?}") == name)
        .unwrap_or_else(|| panic!("{name} is not an error"))
}

fn streamed(wrapper: Wrapper, stream: &[u8], piece: usize) -> Result<(Vec<u8>, usize), Error> {
    let mut inflate = Inflate::new(wrapper);
    let (mut out, mut at) = (Vec::new(), 0);
    loop {
        let end = (at + piece).min(stream.len());
        let mut input = &stream[at..end];
        let before = out.len();
        let status = inflate.inflate(&mut input, &mut out, piece)?;
        at = end - input.len();
        if status == Status::StreamEnd {
            assert_eq!(inflate.produced_bytes(), out.len() as u64);
            return Ok((out, stream.len() - at));
        }
        if at == stream.len() && out.len() < before + piece {
            return Err(Error::Truncated);
        }
    }
}

#[test]
fn every_known_answer_holds() {
    let mut count = 0;
    for line in VECTORS.lines().filter(|line| !line.starts_with('#')) {
        let fields: Vec<&str> = line.split(' ').collect();
        let wrapper = match fields[0] {
            "z" => Wrapper::Zlib,
            "g" => Wrapper::Gzip,
            other => panic!("{other} is not a wrapper"),
        };
        let cap = match fields[1] {
            "-" => usize::MAX,
            cap => cap.parse().expect("a cap"),
        };
        let stream = octets(fields[2]);
        let want = match fields[3..] {
            ["ok", out, rest] => Ok((octets(out), rest.parse::<usize>().expect("a count"))),
            ["err", name] => Err(fault(name)),
            _ => panic!("malformed vector {line}"),
        };
        let got = decompress(wrapper, &stream, cap).map(|(out, rest)| (out, rest.len()));
        assert_eq!(got, want, "{line}");
        if fields[1] == "-" && want != Err(Error::OutputCap) {
            for piece in PIECE_BYTES {
                assert_eq!(
                    streamed(wrapper, &stream, piece),
                    want,
                    "pieces of {piece}: {line}"
                );
            }
        }
        count += 1;
    }
    assert_eq!(count, VECTOR_COUNT);
}

#[test]
fn errors_name_themselves() {
    for fault in Error::ALL {
        assert_eq!(fault.to_string(), fault.message());
    }
    assert_eq!(
        Error::DistanceTooFarBack.to_string(),
        "invalid distance too far back"
    );
}
