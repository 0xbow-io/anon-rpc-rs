use core::fmt;

/// Why an input is not an `http:` or `https:` URL this crate reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ParseError {
    /// The input is longer than [`crate::MAX_INPUT_BYTES`].
    TooLong,
    /// The input has no scheme, and there is no base URL.
    Relative,
    /// The input has a scheme other than `http` or `https`.
    Scheme,
    /// The host is empty or holds a forbidden code point.
    Host,
    /// The host ends in a number but is not an IPv4 address.
    Ipv4,
    /// The host is in brackets but is not an IPv6 address.
    Ipv6,
    /// The port is not a number up to 65535.
    Port,
    /// The host needs IDNA processing, which this crate refuses: it holds a non-ASCII code
    /// point, a `%`, or a label that starts with `xn--`.
    Unsupported,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::TooLong => "URL longer than the maximum input",
            Self::Relative => "relative URL without a base",
            Self::Scheme => "URL scheme is neither http nor https",
            Self::Host => "empty host or forbidden host code point",
            Self::Ipv4 => "invalid IPv4 address",
            Self::Ipv6 => "invalid IPv6 address",
            Self::Port => "invalid port number",
            Self::Unsupported => "host needs IDNA processing, which is not supported",
        })
    }
}

impl core::error::Error for ParseError {}
