use core::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ParseError {
    TooLong,
    Relative,
    Scheme,
    Host,
    Ipv4,
    Ipv6,
    Port,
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
