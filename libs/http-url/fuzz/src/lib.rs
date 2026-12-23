use http_url::{Host, ParseError};
use url::Position;

pub const BASES: &[&str] = &[
    "http://example.org/foo/bar",
    "https://user:pass@sub.example.com:8443/a/b/c?x=1#frag",
    "http://[::1]/dir/",
    "http://192.168.0.1:81/d/e?q",
    "https://example.com/c:/x/y",
    "http://h/a?b#c",
];

pub const BASE_SEPARATOR: u8 = 0xFF;

#[derive(Debug, Default)]
pub struct Counts {
    pub accepted: u64,
    pub refused_by_design: u64,
    pub a_labels_url_refuses: u64,
    pub both_refused: u64,
    pub other_scheme: u64,
    pub relative: u64,
    pub skipped_base: u64,
}

fn same_host(mine: Host<'_>, oracle: Option<url::Host<&str>>) -> bool {
    match (mine, oracle) {
        (Host::Domain(a), Some(url::Host::Domain(b))) => a == b,
        (Host::Ipv4(a), Some(url::Host::Ipv4(b))) => a == b,
        (Host::Ipv6(a), Some(url::Host::Ipv6(b))) => a == b,
        _ => false,
    }
}

fn compare(mine: &http_url::Url, oracle: &url::Url) -> Result<(), String> {
    let mut without_fragment = oracle.clone();
    without_fragment.set_fragment(None);
    let checks = [
        ("href", mine.as_str() == oracle.as_str()),
        ("scheme", mine.is_https() == (oracle.scheme() == "https")),
        ("host", same_host(mine.host(), oracle.host())),
        ("host_str", Some(mine.host_str()) == oracle.host_str()),
        ("port", mine.port() == oracle.port()),
        (
            "port_or_default",
            Some(mine.port_or_default()) == oracle.port_or_known_default(),
        ),
        (
            "path_and_query",
            mine.path_and_query() == &oracle[Position::BeforePath..Position::AfterQuery],
        ),
        (
            "authority",
            mine.authority() == &oracle[Position::BeforeHost..Position::AfterPort],
        ),
        (
            "userinfo",
            mine.has_userinfo() == (!oracle.username().is_empty() || oracle.password().is_some()),
        ),
        (
            "without_fragment",
            mine.without_fragment().as_str() == without_fragment.as_str(),
        ),
        (
            "without_fragment_str",
            mine.without_fragment_str() == without_fragment.as_str(),
        ),
        (
            "into_string_without_fragment",
            mine.clone().into_string_without_fragment() == without_fragment.as_str(),
        ),
    ];
    match checks.iter().find(|(_, agree)| !agree) {
        Some((field, _)) => Err(format!("{field}: http-url {mine:?}, url {oracle:?}")),
        None => Ok(()),
    }
}

fn needs_idna(input: &str) -> bool {
    let clean: String = input
        .chars()
        .filter(|c| !matches!(c, '\t' | '\n' | '\r'))
        .collect();
    !clean.is_ascii() || clean.contains('%')
}

fn a_label_url_refuses(input: &str, mine: &http_url::Url) -> bool {
    input.is_ascii()
        && mine
            .host_str()
            .split('.')
            .any(|label| label.starts_with("xn--"))
}

pub fn agree(
    input: &str,
    mine: &Result<http_url::Url, ParseError>,
    oracle: &Result<url::Url, url::ParseError>,
    counts: &mut Counts,
) {
    match (mine, oracle) {
        (Ok(mine), Ok(oracle)) => {
            if let Err(reason) = compare(mine, oracle) {
                panic!("{input:?}: {reason}");
            }
            counts.accepted += 1;
        }
        (Err(ParseError::Scheme), Ok(oracle)) if !matches!(oracle.scheme(), "http" | "https") => {
            counts.other_scheme += 1;
        }
        (Err(ParseError::Unsupported), Ok(oracle))
            if matches!(oracle.scheme(), "http" | "https") =>
        {
            assert!(
                needs_idna(input),
                "{input:?}: refused as needing IDNA, url gives {oracle}"
            );
            counts.refused_by_design += 1;
        }
        (Ok(mine), Err(url::ParseError::IdnaError)) if a_label_url_refuses(input, mine) => {
            counts.a_labels_url_refuses += 1;
        }
        (Err(ParseError::Relative), Err(url::ParseError::RelativeUrlWithoutBase)) => {
            counts.relative += 1;
        }
        (Err(_), Err(url::ParseError::RelativeUrlWithoutBase)) => {
            panic!("{input:?}: http-url {mine:?}, url reports a relative URL without a base");
        }
        (Err(_), Err(_)) => counts.both_refused += 1,
        (mine, oracle) => panic!("{input:?}: http-url {mine:?}, url {oracle:?}"),
    }
}

pub fn check_parse(data: &[u8], counts: &mut Counts) {
    let input = String::from_utf8_lossy(data);
    let mine = http_url::Url::parse(&input);
    let oracle = url::Url::parse(&input);
    agree(&input, &mine, &oracle, counts);
    if let (Ok(mine), Ok(oracle)) = (&mine, &oracle) {
        for base in BASES {
            let (Ok(other), Ok(other_oracle)) = (http_url::Url::parse(base), url::Url::parse(base))
            else {
                panic!("{base} is a base both crates read");
            };
            let same = mine.same_origin(&other);
            assert_eq!(
                same,
                oracle.origin() == other_oracle.origin(),
                "{input:?} and {base}"
            );
        }
    }
}

pub fn check_join(data: &[u8], counts: &mut Counts) {
    let (base, input) = match data.iter().position(|&byte| byte == BASE_SEPARATOR) {
        Some(at) => (
            String::from_utf8_lossy(&data[..at]),
            String::from_utf8_lossy(&data[at + 1..]),
        ),
        None => match data.split_first() {
            Some((&first, rest)) => (
                BASES[usize::from(first) % BASES.len()].into(),
                String::from_utf8_lossy(rest),
            ),
            None => return,
        },
    };
    let mine_base = http_url::Url::parse(&base);
    let oracle_base = url::Url::parse(&base);
    agree(&base, &mine_base, &oracle_base, counts);
    let (Ok(mine_base), Ok(oracle_base)) = (mine_base, oracle_base) else {
        counts.skipped_base += 1;
        return;
    };
    let mine = mine_base.join(&input);
    let oracle = oracle_base.join(&input);
    agree(&input, &mine, &oracle, counts);
    if let (Ok(mine), Ok(oracle)) = (&mine, &oracle) {
        let same = mine.same_origin(&mine_base);
        assert_eq!(
            same,
            oracle.origin() == oracle_base.origin(),
            "{base:?} joined with {input:?}"
        );
    }
}
