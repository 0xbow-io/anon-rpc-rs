//! A parser for absolute `http:` and `https:` URLs that gives the serialization and components
//! of the WHATWG URL Standard, as the `url` crate 2.5.9 gives them, with no dependencies.
//!
//! Hosts that need IDNA processing are refused with [`ParseError::Unsupported`]: a host with a
//! non-ASCII code point, a label that starts with `xn--`, or a `%`.
#![no_std]
#![cfg_attr(
    not(test),
    deny(
        clippy::expect_used,
        clippy::get_unwrap,
        clippy::indexing_slicing,
        clippy::panic,
        clippy::todo,
        clippy::unimplemented,
        clippy::unreachable,
        clippy::unwrap_used
    )
)]

extern crate alloc;

mod encode;
mod error;
mod host;
mod parser;
mod path;

use alloc::string::String;
use core::net::{Ipv4Addr, Ipv6Addr};

pub use error::ParseError;

/// The longest input, in bytes, that [`Url::parse`] and [`Url::join`] read. A longer input
/// returns [`ParseError::TooLong`].
pub const MAX_INPUT_BYTES: usize = 65_536;

const HTTP_PORT: u16 = 80;
const HTTPS_PORT: u16 = 443;

/// An absolute `http:` or `https:` URL, held as its WHATWG serialization.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Url {
    serialization: String,
    https: bool,
    host_start: usize,
    host_end: usize,
    host: HostKind,
    port: Option<u16>,
    path_start: usize,
    query_start: Option<usize>,
    fragment_start: Option<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum HostKind {
    Domain,
    Ipv4(Ipv4Addr),
    Ipv6(Ipv6Addr),
}

/// The host of a [`Url`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Host<'a> {
    /// An ASCII domain, lowercased.
    Domain(&'a str),
    /// An IPv4 address.
    Ipv4(Ipv4Addr),
    /// An IPv6 address.
    Ipv6(Ipv6Addr),
}

impl Url {
    /// Parses an absolute `http:` or `https:` URL.
    pub fn parse(input: &str) -> Result<Self, ParseError> {
        parser::parse(input, None)
    }

    /// Parses `input` with `self` as the base URL, as a browser resolves a link or a redirect's
    /// `Location`. An absolute URL whose scheme is neither `http` nor `https` returns
    /// [`ParseError::Scheme`].
    pub fn join(&self, input: &str) -> Result<Self, ParseError> {
        parser::parse(input, Some(self))
    }

    /// The URL's serialization, its `href`.
    pub fn as_str(&self) -> &str {
        &self.serialization
    }

    /// Whether the scheme is `https`.
    pub fn is_https(&self) -> bool {
        self.https
    }

    /// Whether the URL has a username or a password.
    pub fn has_userinfo(&self) -> bool {
        self.host_start > self.scheme_end() + "://".len()
    }

    /// The host.
    pub fn host(&self) -> Host<'_> {
        match self.host {
            HostKind::Domain => Host::Domain(self.host_str()),
            HostKind::Ipv4(address) => Host::Ipv4(address),
            HostKind::Ipv6(address) => Host::Ipv6(address),
        }
    }

    /// The host as serialized: an IPv6 address is in brackets.
    pub fn host_str(&self) -> &str {
        self.slice(self.host_start, self.host_end)
    }

    /// The port, when the URL gives one other than its scheme's default.
    pub fn port(&self) -> Option<u16> {
        self.port
    }

    /// The port, or the scheme's default: 80 for `http`, 443 for `https`.
    pub fn port_or_default(&self) -> u16 {
        self.port
            .unwrap_or(if self.https { HTTPS_PORT } else { HTTP_PORT })
    }

    /// The host and any port, as `host[:port]`, without the userinfo.
    pub fn authority(&self) -> &str {
        self.slice(self.host_start, self.path_start)
    }

    /// The path and any query, the request target of an HTTP request.
    pub fn path_and_query(&self) -> &str {
        let end = self.fragment_start.unwrap_or(self.serialization.len());
        self.slice(self.path_start, end)
    }

    /// The URL without its fragment.
    #[must_use]
    pub fn without_fragment(&self) -> Self {
        let mut url = self.clone();
        if let Some(start) = url.fragment_start.take() {
            url.serialization.truncate(start);
        }
        url
    }

    /// Whether both URLs have the same origin: scheme, host and port.
    pub fn same_origin(&self, other: &Self) -> bool {
        self.https == other.https
            && self.host_str() == other.host_str()
            && self.port_or_default() == other.port_or_default()
    }

    fn scheme_end(&self) -> usize {
        if self.https {
            "https".len()
        } else {
            "http".len()
        }
    }

    fn slice(&self, start: usize, end: usize) -> &str {
        self.serialization.get(start..end).unwrap_or_default()
    }

    fn assert_invariants(&self) {
        let len = self.serialization.len();
        let fragment_or_end = self.fragment_start.unwrap_or(len);
        let path_end = self.query_start.unwrap_or(fragment_or_end);
        let scheme = if self.https { "https://" } else { "http://" };
        assert!(self.serialization.is_ascii() && self.serialization.starts_with(scheme));
        assert!(scheme.len() <= self.host_start);
        assert!(self.host_start < self.host_end && self.host_end <= self.path_start);
        assert!(
            self.path_start < path_end && path_end <= fragment_or_end && fragment_or_end <= len
        );
        assert_eq!(
            self.serialization.as_bytes().get(self.path_start),
            Some(&b'/')
        );
    }
}
