use crate::cert::{Attribute, Name, checked_attribute};
use crate::der::{self, Class};
use crate::error::Error;
use crate::reader::{Element, Elements};
use crate::scan::{ElementTest, any_element};

pub const ID_DOMAIN_COMPONENT: &[u8] =
    &[0x09, 0x92, 0x26, 0x89, 0x93, 0xf2, 0x2c, 0x64, 0x01, 0x19];

pub const MAX_DNS_NAME_OCTETS: usize = 253;
pub const MAX_LABEL_OCTETS: usize = 63;

fn map_ascii(cp: u32) -> Option<u32> {
    match cp {
        0..=8 | 14..=31 | 127 => None,
        9..=13 => Some(0x20),
        0x41..=0x5a => Some(cp + 0x20),
        _ => Some(cp),
    }
}

struct Prepared<'a> {
    number: u32,
    contents: &'a [u8],
    pos: usize,
    started: bool,
    space_pending: bool,
    held: Option<u32>,
}

impl<'a> Prepared<'a> {
    const fn new(number: u32, contents: &'a [u8]) -> Self {
        Self {
            number,
            contents,
            pos: 0,
            started: false,
            space_pending: false,
            held: None,
        }
    }

    fn mapped(&mut self) -> Option<u32> {
        // Bound: each step consumes at least one octet.
        while self.pos < self.contents.len() {
            let next = der::code_point_at(self.number, self.contents, self.pos);
            assert!(
                next.is_some(),
                "an attribute's string is read only after it decoded"
            );
            let (cp, len) = next?;
            self.pos += len;
            if let Some(m) = map_ascii(cp) {
                return Some(m);
            }
        }
        None
    }

    fn next(&mut self) -> Option<u32> {
        if let Some(cp) = self.held {
            self.held = None;
            return Some(cp);
        }
        // Bound: each step consumes at least one octet through `mapped`.
        while let Some(cp) = self.mapped() {
            if cp == 0x20 {
                self.space_pending = self.started;
                continue;
            }
            self.started = true;
            if self.space_pending {
                self.space_pending = false;
                self.held = Some(cp);
                return Some(0x20);
            }
            return Some(cp);
        }
        None
    }
}

fn prepared_equal(mut a: Prepared<'_>, mut b: Prepared<'_>) -> bool {
    // Bound: each step takes a code point of each, and each has at most one per octet.
    loop {
        match (a.next(), b.next()) {
            (None, None) => return true,
            (Some(x), Some(y)) if x == y => {}
            _ => return false,
        }
    }
}

fn string_type(a: &Attribute<'_>) -> Option<u32> {
    let t = a.value.tag;
    if t.class == Class::Universal && !t.constructed && der::is_string_type(t.number) {
        Some(t.number)
    } else {
        None
    }
}

const fn is_prepared_type(number: u32) -> bool {
    number == 12 || number == 19
}

pub fn attributes_match(a: &Attribute<'_>, b: &Attribute<'_>) -> bool {
    if a.kind != b.kind {
        return false;
    }
    if let (Some(na), Some(nb)) = (string_type(a), string_type(b)) {
        if is_prepared_type(na) && is_prepared_type(nb) {
            return prepared_equal(
                Prepared::new(na, a.value.contents),
                Prepared::new(nb, b.value.contents),
            );
        }
        if a.kind == ID_DOMAIN_COMPONENT && na == 22 && nb == 22 {
            return same(a.value.contents, b.value.contents);
        }
    }
    a.value.encoding == b.value.encoding
}

fn count(list: &[u8]) -> usize {
    let mut elements = Elements::of(list);
    let mut n = 0;
    // Bound: the list holds at most MAX_ELEMENTS elements.
    while elements.read().is_some() {
        n += 1;
    }
    n
}

struct MatchesAttribute<'a>(Attribute<'a>);

impl ElementTest for MatchesAttribute<'_> {
    fn holds(&self, e: &Element<'_>) -> Result<bool, Error> {
        Ok(attributes_match(&self.0, &checked_attribute(e)?))
    }
}

struct Unmatched<'a>(&'a [u8]);

impl ElementTest for Unmatched<'_> {
    fn holds(&self, e: &Element<'_>) -> Result<bool, Error> {
        let matched = any_element(self.0, &MatchesAttribute(checked_attribute(e)?))?;
        Ok(!matched)
    }
}

pub const MAX_MATCHED_RDN_ATTRIBUTES: usize = 16;

fn rdns_match(a: &[u8], b: &[u8]) -> bool {
    if a == b {
        return true;
    }
    let size = count(a);
    if size > MAX_MATCHED_RDN_ATTRIBUTES || size != count(b) {
        return false;
    }
    match any_element(a, &Unmatched(b)) {
        Ok(unmatched) => !unmatched,
        Err(_) => false,
    }
}

impl Name<'_> {
    pub fn matches(&self, other: &Name<'_>) -> bool {
        if self.rdns == other.rdns {
            return true;
        }
        count(self.rdns) == count(other.rdns) && self.within(other)
    }

    pub fn within(&self, base: &Name<'_>) -> bool {
        rdns_within(self.rdns, base.rdns)
    }
}

fn rdns_within(rdns: &[u8], base: &[u8]) -> bool {
    let mut a = Elements::of(rdns);
    let mut b = Elements::of(base);
    // Bound: the base holds at most MAX_ELEMENTS RDNs.
    while let Some(y) = b.read() {
        let Some(x) = a.read() else {
            return false;
        };
        if !rdns_match(x.contents, y.contents) {
            return false;
        }
    }
    true
}

const fn lower(b: u8) -> u8 {
    if b >= b'A' && b <= b'Z' { b + 0x20 } else { b }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `same_spec` proves every index in range"
)]
fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    // Bound: one step per octet.
    while i < a.len() {
        if lower(a[i]) != lower(b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `dot_from_spec` proves every index in range"
)]
fn dot_from(s: &[u8], from: usize) -> Option<usize> {
    let mut i = from;
    // Bound: one step per octet.
    while i < s.len() {
        if s[i] == b'.' {
            return Some(i);
        }
        i += 1;
    }
    None
}

const fn is_label_octet(b: u8) -> bool {
    matches!(b, b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'-' | b'_')
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `is_label_spec` proves every index in range"
)]
fn is_label(s: &[u8], start: usize, end: usize) -> bool {
    start < end && end - start <= MAX_LABEL_OCTETS && s[start] != b'-' && s[end - 1] != b'-'
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `valid_dns_name_spec` proves every index in range"
)]
pub fn valid_dns_name(s: &[u8]) -> bool {
    if s.len() > MAX_DNS_NAME_OCTETS {
        return false;
    }
    let mut start = 0;
    let mut numeric = true;
    let mut i = 0;
    // Bound: one step per octet.
    while i < s.len() {
        let b = s[i];
        if b == b'.' {
            if !is_label(s, start, i) {
                return false;
            }
            start = i + 1;
            numeric = true;
        } else {
            if !is_label_octet(b) {
                return false;
            }
            numeric &= b.is_ascii_digit();
        }
        i += 1;
    }
    is_label(s, start, s.len()) && !numeric
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `is_wildcard_spec` proves every index in range"
)]
fn is_wildcard(s: &[u8]) -> bool {
    s.len() >= 2 && s[0] == b'*' && s[1] == b'.'
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `valid_presented_spec` proves every index in range"
)]
pub fn valid_presented_dns(s: &[u8]) -> bool {
    if is_wildcard(s) {
        return valid_dns_name(&s[2..]) && dot_from(s, 2).is_some();
    }
    valid_dns_name(s)
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `reference_spec` proves every index in range"
)]
pub fn reference_dns_name(s: &[u8]) -> Option<&[u8]> {
    let end = if !s.is_empty() && s[s.len() - 1] == b'.' {
        s.len() - 1
    } else {
        s.len()
    };
    let name = &s[..end];
    if valid_dns_name(name) {
        Some(name)
    } else {
        None
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `dns_matches_spec` proves every index in range"
)]
pub fn dns_matches(presented: &[u8], reference: &[u8]) -> bool {
    if !valid_presented_dns(presented) {
        return false;
    }
    if !is_wildcard(presented) {
        return same(presented, reference);
    }
    match dot_from(reference, 0) {
        Some(dot) => same(&presented[1..], &reference[dot..]),
        None => false,
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `dns_within_spec` proves every index in range"
)]
pub fn dns_within(permitted_role: bool, n: &[u8], base: &[u8]) -> bool {
    if n.len() > base.len() {
        if base.is_empty() {
            return true;
        }
        if base[0] == b'.' {
            return same(&n[n.len() - base.len()..], base);
        }
        let k = n.len() - base.len() - 1;
        return n[k] == b'.' && same(&n[k + 1..], base);
    }
    if n.is_empty() || n[0] != b'*' {
        return same(n, base);
    }
    if permitted_role {
        return false;
    }
    if base[0] == b'.' {
        return false;
    }
    match dot_from(base, 1) {
        Some(dot) => same(&n[1..], &base[dot..]),
        None => false,
    }
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `valid_constraint_spec` proves every index in range"
)]
pub fn valid_dns_constraint(base: &[u8]) -> bool {
    base.is_empty() || valid_dns_name(base) || (base[0] == b'.' && valid_dns_name(&base[1..]))
}

#[expect(
    clippy::indexing_slicing,
    reason = "Lean: `ip_within_spec` proves every index in range"
)]
pub fn ip_within(addr: &[u8], base: &[u8]) -> bool {
    if 2 * addr.len() != base.len() {
        return false;
    }
    let mut i = 0;
    // Bound: one step per address octet.
    while i < addr.len() {
        let mask = base[addr.len() + i];
        if addr[i] & mask != base[i] & mask {
            return false;
        }
        i += 1;
    }
    true
}
