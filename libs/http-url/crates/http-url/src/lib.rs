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
use core::num::NonZeroU32;

pub use error::ParseError;

pub const MAX_INPUT_BYTES: usize = 65_536;

pub(crate) const MAX_GROWTH_BYTES: usize = 3 * MAX_INPUT_BYTES + 64;
pub(crate) const MAX_SERIALIZATION_BYTES: usize = u32::MAX as usize;

const _: () = assert!(MAX_GROWTH_BYTES < MAX_SERIALIZATION_BYTES);

const HTTP_PORT: u16 = 80;
const HTTPS_PORT: u16 = 443;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Url {
    serialization: String,
    host_start: u32,
    host_end: u32,
    path_start: u32,
    query_start: Option<NonZeroU32>,
    fragment_start: Option<NonZeroU32>,
    port: Option<u16>,
    https: bool,
    host: HostKind,
}

pub(crate) fn index(offset: u32) -> usize {
    usize::try_from(offset).unwrap_or(usize::MAX)
}

pub(crate) fn offset(index: usize) -> u32 {
    let offset = u32::try_from(index);
    assert!(offset.is_ok());
    offset.unwrap_or(u32::MAX)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum HostKind {
    Domain,
    Ipv4(Ipv4Addr),
    Ipv6(Ipv6Addr),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Host<'a> {
    Domain(&'a str),
    Ipv4(Ipv4Addr),
    Ipv6(Ipv6Addr),
}

impl Url {
    pub fn parse(input: &str) -> Result<Self, ParseError> {
        parser::parse(input, None)
    }

    pub fn join(&self, input: &str) -> Result<Self, ParseError> {
        parser::parse(input, Some(self))
    }

    pub fn as_str(&self) -> &str {
        &self.serialization
    }

    pub fn is_https(&self) -> bool {
        self.https
    }

    pub fn has_userinfo(&self) -> bool {
        index(self.host_start) > self.scheme_end() + "://".len()
    }

    pub fn host(&self) -> Host<'_> {
        match self.host {
            HostKind::Domain => Host::Domain(self.host_str()),
            HostKind::Ipv4(address) => Host::Ipv4(address),
            HostKind::Ipv6(address) => Host::Ipv6(address),
        }
    }

    pub fn host_str(&self) -> &str {
        self.slice(self.host_start, self.host_end)
    }

    pub fn port(&self) -> Option<u16> {
        self.port
    }

    pub fn port_or_default(&self) -> u16 {
        self.port
            .unwrap_or(if self.https { HTTPS_PORT } else { HTTP_PORT })
    }

    pub fn authority(&self) -> &str {
        self.slice(self.host_start, self.path_start)
    }

    pub fn path_and_query(&self) -> &str {
        let start = index(self.path_start);
        let end = self.fragment_end();
        self.serialization.get(start..end).unwrap_or_default()
    }

    #[must_use]
    pub fn without_fragment(&self) -> Self {
        Self {
            serialization: String::from(self.before_fragment()),
            fragment_start: None,
            ..*self
        }
    }

    pub fn without_fragment_str(&self) -> &str {
        self.before_fragment()
    }

    pub fn into_string_without_fragment(self) -> String {
        let end = self.fragment_end();
        let mut serialization = self.serialization;
        serialization.truncate(end);
        serialization
    }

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

    fn slice(&self, start: u32, end: u32) -> &str {
        self.serialization
            .get(index(start)..index(end))
            .unwrap_or_default()
    }

    pub(crate) fn fragment_end(&self) -> usize {
        self.fragment_start
            .map_or(self.serialization.len(), |start| index(start.get()))
    }

    pub(crate) fn query_end(&self) -> usize {
        self.query_start
            .map_or_else(|| self.fragment_end(), |start| index(start.get()))
    }

    pub(crate) fn before_fragment(&self) -> &str {
        self.serialization
            .get(..self.fragment_end())
            .unwrap_or_default()
    }

    fn assert_invariants(&self) {
        let len = self.serialization.len();
        let fragment_or_end = self.fragment_end();
        let path_end = self.query_end();
        let (host_start, host_end) = (index(self.host_start), index(self.host_end));
        let path_start = index(self.path_start);
        let scheme = if self.https { "https://" } else { "http://" };
        assert!(self.serialization.is_ascii());
        assert!(self.serialization.starts_with(scheme));
        assert!(len <= MAX_SERIALIZATION_BYTES);
        assert!(scheme.len() <= host_start);
        assert!(host_start < host_end);
        assert!(host_end <= path_start);
        assert!(path_start < path_end);
        assert!(path_end <= fragment_or_end);
        assert!(fragment_or_end <= len);
        assert_eq!(self.serialization.as_bytes().get(path_start), Some(&b'/'));
    }
}
