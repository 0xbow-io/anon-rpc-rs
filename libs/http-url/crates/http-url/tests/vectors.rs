use core::net::{Ipv4Addr, Ipv6Addr};

use http_url::{Host, MAX_INPUT_BYTES, ParseError, Url};

const RFC_BASE: &str = "http://a/b/c/d;p?q";

const JOINS: &[(&str, &str, Result<&str, ParseError>)] = &[
    (RFC_BASE, "g", Ok("http://a/b/c/g")),
    (RFC_BASE, "./g", Ok("http://a/b/c/g")),
    (RFC_BASE, "g/", Ok("http://a/b/c/g/")),
    (RFC_BASE, "/g", Ok("http://a/g")),
    (RFC_BASE, "//g", Ok("http://g/")),
    (RFC_BASE, "?y", Ok("http://a/b/c/d;p?y")),
    (RFC_BASE, "g?y", Ok("http://a/b/c/g?y")),
    (RFC_BASE, "#s", Ok("http://a/b/c/d;p?q#s")),
    (RFC_BASE, "g#s", Ok("http://a/b/c/g#s")),
    (RFC_BASE, "..", Ok("http://a/b/")),
    (RFC_BASE, "../..", Ok("http://a/")),
    (RFC_BASE, "../../../g", Ok("http://a/g")),
    (RFC_BASE, "", Ok("http://a/b/c/d;p?q")),
    (
        RFC_BASE,
        "http://xn--nxasmq6b.com/",
        Ok("http://xn--nxasmq6b.com/"),
    ),
    (RFC_BASE, "http://a.XN--p1ai/", Ok("http://a.xn--p1ai/")),
    (
        RFC_BASE,
        "http://a.b.c.xn--pokxncvks",
        Ok("http://a.b.c.xn--pokxncvks/"),
    ),
    (
        "https://api.example.com/v1/x",
        "https://cdn.example.com/y",
        Ok("https://cdn.example.com/y"),
    ),
    ("http://h/a", "ftp://h/", Err(ParseError::Scheme)),
    ("http://h/", "javascript:alert(1)", Err(ParseError::Scheme)),
    ("https://h/a#frag", "?q", Ok("https://h/a?q")),
    ("http://h/a", "//[::1]:8080/p", Ok("http://[::1]:8080/p")),
    ("http://h/a", "https:x", Ok("https://x/")),
    ("https://h/a/b", "https:x", Ok("https://h/a/x")),
    ("http://h/", "\\\\other\\p", Ok("http://other/p")),
    ("http://h/", "///x", Err(ParseError::Host)),
    ("http://h/a", "/\\x", Ok("http://x/")),
    ("http://h/a", "//\\x", Err(ParseError::Host)),
    ("http://h/c:/a/", "../..", Ok("http://h/c:/")),
    ("http://h/c:/a/", "../../x", Ok("http://h/c:/x")),
    ("http://h/a?q#f", "", Ok("http://h/a?q")),
    ("http://h/a?q#f", "#g", Ok("http://h/a?q#g")),
    ("http://h/a/b", "%2e%2E/c", Ok("http://h/c")),
    ("http://h//", "..", Ok("http://h/")),
    ("https://h/", "HTTP://X:80/", Ok("http://x/")),
    ("http://h/", "http:/x", Ok("http://h/x")),
    ("http://h/", " \t//x/ y ", Ok("http://x/%20y")),
];

const ORIGINS: &[(&str, &str, bool)] = &[
    ("http://a/", "http://a:80/x", true),
    ("http://a/", "https://a/", false),
    ("https://a/", "https://a:443/", true),
    ("http://a:8080/", "http://a/", false),
    ("http://A/", "http://a/", true),
    ("http://u:p@a/", "http://a/", true),
    ("http://[0:0::1]/", "http://[::1]/", true),
    ("http://127.0.0.1/", "http://0x7f.1/", true),
    ("http://a/", "http://a./", false),
];

const REFUSALS: &[(&str, ParseError)] = &[
    ("/relative", ParseError::Relative),
    ("mailto:a@b", ParseError::Scheme),
    ("http:///", ParseError::Host),
    ("http://a b/", ParseError::Host),
    ("http://h:65536/", ParseError::Port),
    ("http://h:8o/", ParseError::Port),
    ("http://1.2.3.256/", ParseError::Ipv4),
    ("http://[::1/", ParseError::Ipv6),
    ("http://[1:2:3:4:5:6:7:8:9]/", ParseError::Ipv6),
    ("http://b\u{fc}cher.de/", ParseError::Unsupported),
    ("http://%41/", ParseError::Unsupported),
];

#[test]
fn join_vectors() {
    for &(base, input, expected) in JOINS {
        let joined = Url::parse(base).unwrap().join(input);
        assert_eq!(
            joined.as_ref().map(Url::as_str),
            expected.as_ref().copied(),
            "{base} + {input:?}"
        );
    }
}

#[test]
fn origin_vectors() {
    for &(left, right, same) in ORIGINS {
        let (left, right) = (Url::parse(left).unwrap(), Url::parse(right).unwrap());
        assert_eq!(left.same_origin(&right), same, "{left:?} and {right:?}");
        assert_eq!(right.same_origin(&left), same, "{right:?} and {left:?}");
    }
}

#[test]
fn refusal_vectors() {
    for &(input, error) in REFUSALS {
        assert_eq!(Url::parse(input), Err(error), "{input:?}");
    }
    let long = format!("http://h/{}", "a".repeat(MAX_INPUT_BYTES));
    assert_eq!(Url::parse(&long), Err(ParseError::TooLong));
    let base = Url::parse("http://h/").unwrap();
    assert_eq!(base.join(&long), Err(ParseError::TooLong));
}

#[test]
fn component_vectors() {
    let url = Url::parse("HTTPS://user:pw@Example.COM:8443/p/../q?x=1#f").unwrap();
    assert_eq!(url.as_str(), "https://user:pw@example.com:8443/q?x=1#f");
    assert!(url.is_https() && url.has_userinfo());
    assert_eq!(url.host(), Host::Domain("example.com"));
    assert_eq!((url.port(), url.port_or_default()), (Some(8443), 8443));
    assert_eq!(url.authority(), "example.com:8443");
    assert_eq!(url.path_and_query(), "/q?x=1");
    assert_eq!(
        url.without_fragment().as_str(),
        "https://user:pw@example.com:8443/q?x=1"
    );
    assert_eq!(
        url.without_fragment_str(),
        "https://user:pw@example.com:8443/q?x=1"
    );
    assert_eq!(
        url.clone().into_string_without_fragment(),
        "https://user:pw@example.com:8443/q?x=1"
    );
    let plain = Url::parse("http://h/a?b").unwrap();
    assert_eq!(plain.without_fragment_str(), plain.as_str());
    assert_eq!(plain.clone().into_string_without_fragment(), "http://h/a?b");

    let url = Url::parse("http://[2001:db8::1]:80/").unwrap();
    assert_eq!(url.as_str(), "http://[2001:db8::1]/");
    assert_eq!(
        url.host(),
        Host::Ipv6(Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1))
    );
    assert_eq!(url.host_str(), "[2001:db8::1]");
    assert_eq!((url.port(), url.port_or_default()), (None, 80));
    assert_eq!(url.authority(), "[2001:db8::1]");

    let url = Url::parse("http://0x7f.1/").unwrap();
    assert_eq!(url.as_str(), "http://127.0.0.1/");
    assert_eq!(url.host(), Host::Ipv4(Ipv4Addr::LOCALHOST));
    assert!(!url.has_userinfo());

    let url = Url::parse("http://h/c:/..").unwrap();
    assert_eq!(url.as_str(), "http://h/c:/");
}
