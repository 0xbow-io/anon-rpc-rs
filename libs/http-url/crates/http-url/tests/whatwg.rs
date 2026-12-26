use std::collections::BTreeMap;

use http_url::{ParseError, Url};

const VECTORS: &str = include_str!("urltestdata.json");

const URL_DIVERGENCE_BASE: &str = "http://example.org/";
const URL_DIVERGENCES: &[&str] = &[
    "///test",
    "///\\//\\//test",
    "///example.org/path",
    "///example.org/../path",
    "///example.org/../../",
    "///example.org/../path/../../",
    "///example.org/../path/../../path",
];

#[derive(Clone, Debug, PartialEq, Eq)]
enum Value {
    Text(String),
    Null,
    Bool(bool),
}

type Case = BTreeMap<String, Value>;

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn peek(&mut self) -> u8 {
        // Bound: each pass consumes one byte of the vectors file.
        while self.bytes[self.at].is_ascii_whitespace() {
            self.at += 1;
        }
        self.bytes[self.at]
    }

    fn take(&mut self, expected: u8) {
        assert_eq!(self.peek(), expected, "at byte {}", self.at);
        self.at += 1;
    }

    fn literal(&mut self, word: &str, value: Value) -> Value {
        assert!(self.bytes[self.at..].starts_with(word.as_bytes()));
        self.at += word.len();
        value
    }

    fn hex4(&mut self) -> u32 {
        let digits = std::str::from_utf8(&self.bytes[self.at..self.at + 4]).unwrap();
        self.at += 4;
        u32::from_str_radix(digits, 16).unwrap()
    }

    fn escape(&mut self, text: &mut String) {
        let byte = self.bytes[self.at];
        self.at += 1;
        match byte {
            b'"' | b'\\' | b'/' => text.push(char::from(byte)),
            b'b' => text.push('\u{8}'),
            b'f' => text.push('\u{c}'),
            b'n' => text.push('\n'),
            b'r' => text.push('\r'),
            b't' => text.push('\t'),
            b'u' => {
                let mut code = self.hex4();
                if (0xD800..0xDC00).contains(&code) {
                    assert_eq!(&self.bytes[self.at..self.at + 2], b"\\u");
                    self.at += 2;
                    code = 0x10000 + ((code - 0xD800) << 10) + (self.hex4() - 0xDC00);
                }
                text.push(char::from_u32(code).unwrap());
            }
            _ => panic!("escape {byte}"),
        }
    }

    fn string(&mut self) -> String {
        self.take(b'"');
        let mut text = String::new();
        let mut run = self.at;
        // Bound: each pass consumes at least one byte of the vectors file.
        loop {
            match self.bytes[self.at] {
                b'"' => break,
                b'\\' => {
                    text.push_str(std::str::from_utf8(&self.bytes[run..self.at]).unwrap());
                    self.at += 1;
                    self.escape(&mut text);
                    run = self.at;
                }
                _ => self.at += 1,
            }
        }
        text.push_str(std::str::from_utf8(&self.bytes[run..self.at]).unwrap());
        self.at += 1;
        text
    }

    fn value(&mut self) -> Value {
        match self.peek() {
            b'"' => Value::Text(self.string()),
            b'n' => self.literal("null", Value::Null),
            b't' => self.literal("true", Value::Bool(true)),
            b'f' => self.literal("false", Value::Bool(false)),
            other => panic!("unexpected byte {other} at {}", self.at),
        }
    }

    fn object(&mut self) -> Case {
        self.take(b'{');
        let mut case = Case::new();
        // Bound: each pass consumes a member of the vectors file.
        while self.peek() != b'}' {
            let key = self.string();
            self.take(b':');
            case.insert(key, self.value());
            if self.peek() == b',' {
                self.at += 1;
            }
        }
        self.at += 1;
        case
    }

    fn cases(&mut self) -> Vec<Case> {
        self.take(b'[');
        let mut cases = Vec::new();
        // Bound: each pass consumes an element of the vectors file.
        while self.peek() != b']' {
            if self.peek() == b'{' {
                cases.push(self.object());
            } else {
                self.string();
            }
            if self.peek() == b',' {
                self.at += 1;
            }
        }
        cases
    }
}

fn text<'a>(case: &'a Case, key: &str) -> Option<&'a str> {
    match case.get(key) {
        Some(Value::Text(text)) => Some(text),
        _ => None,
    }
}

fn scheme_of(input: &str) -> Option<String> {
    let clean: String = input
        .trim_matches(|c: char| c <= ' ')
        .chars()
        .filter(|c| !matches!(c, '\t' | '\n' | '\r'))
        .collect();
    let (scheme, _) = clean.split_once(':')?;
    let valid = scheme.starts_with(|c: char| c.is_ascii_alphabetic())
        && scheme
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "+-.".contains(c));
    valid.then(|| scheme.to_ascii_lowercase())
}

fn is_http(scheme: Option<&str>) -> bool {
    matches!(scheme, Some("http" | "https"))
}

fn needs_idna(input: &str) -> bool {
    !input.is_ascii() || input.contains('%')
}

fn has_a_label(url: &Url) -> bool {
    url.host_str()
        .split('.')
        .any(|label| label.starts_with("xn--"))
}

fn check_fields(url: &Url, case: &Case) {
    let field = |key| text(case, key).unwrap();
    assert_eq!(url.as_str(), field("href"));
    assert_eq!(url.is_https(), field("protocol") == "https:");
    assert_eq!(url.host_str(), field("hostname"));
    assert_eq!(url.authority(), field("host"));
    assert_eq!(
        url.port().map(|port| port.to_string()).unwrap_or_default(),
        field("port")
    );
    let before_fragment = field("href")
        .split_once('#')
        .map_or(field("href"), |(head, _)| head);
    let empty_query = field("search").is_empty() && before_fragment.ends_with('?');
    let query = if empty_query { "?" } else { field("search") };
    assert_eq!(
        url.path_and_query(),
        format!("{}{query}", field("pathname"))
    );
    let userinfo = !field("username").is_empty() || !field("password").is_empty();
    assert_eq!(url.has_userinfo(), userinfo);
    if let Some(origin) = text(case, "origin") {
        let scheme = if url.is_https() { "https" } else { "http" };
        assert_eq!(format!("{scheme}://{}", url.authority()), origin);
    }
    assert_eq!(Url::parse(url.as_str()).as_ref(), Ok(url));
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Counts {
    selected: u32,
    accepted: u32,
    refused: u32,
    other_scheme: u32,
    refused_by_design: u32,
    a_labels_by_standard: u32,
    url_divergences: u32,
}

fn run(case: &Case, counts: &mut Counts) {
    let input = text(case, "input").unwrap();
    let base = text(case, "base");
    let base_is_http = is_http(
        base.and_then(|base| base.split_once(':'))
            .map(|(scheme, _)| scheme),
    );
    if !base_is_http && !is_http(scheme_of(input).as_deref()) {
        return;
    }
    counts.selected += 1;
    let outcome = match base {
        Some(base) if base_is_http => Url::parse(base).unwrap().join(input),
        _ => Url::parse(input),
    };
    let label = format!("{input:?} against {base:?}: {outcome:?}");
    if base == Some(URL_DIVERGENCE_BASE) && URL_DIVERGENCES.contains(&input) {
        assert!(outcome.is_err(), "{label}");
        counts.url_divergences += 1;
    } else if case.get("failure") == Some(&Value::Bool(true)) {
        match &outcome {
            Ok(url) if input.is_ascii() && has_a_label(url) => {
                println!("an A-label the 2026-12-08 standard accepts: {label}");
                counts.a_labels_by_standard += 1;
            }
            _ => {
                assert!(outcome.is_err(), "{label}");
                counts.refused += 1;
            }
        }
    } else if !is_http(scheme_of(text(case, "href").unwrap()).as_deref()) {
        assert_eq!(outcome, Err(ParseError::Scheme), "{label}");
        counts.other_scheme += 1;
    } else if outcome == Err(ParseError::Unsupported) && needs_idna(input) {
        println!("refused by design: {label}");
        counts.refused_by_design += 1;
    } else {
        let url = outcome.as_ref().unwrap_or_else(|_| panic!("{label}"));
        check_fields(url, case);
        counts.accepted += 1;
    }
}

#[test]
fn whatwg_url_vectors() {
    let cases = Reader {
        bytes: VECTORS.as_bytes(),
        at: 0,
    }
    .cases();
    assert_eq!(cases.len(), 869);
    let mut counts = Counts::default();
    for case in &cases {
        run(case, &mut counts);
    }
    println!("{counts:?}");
    let expected = Counts {
        selected: 469,
        accepted: 212,
        refused: 197,
        other_scheme: 36,
        refused_by_design: 10,
        a_labels_by_standard: 7,
        url_divergences: 7,
    };
    assert_eq!(counts, expected);
}
