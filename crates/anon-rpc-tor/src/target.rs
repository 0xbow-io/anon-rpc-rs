use core::net::{IpAddr, Ipv4Addr};

use crate::kind::Kind;

pub const HOSTNAME_LEN_MAX: usize = 253;
pub const LABEL_LEN_MAX: usize = 63;

pub fn refusal(host: &str, port: u16) -> Option<Kind> {
    if port == 0 {
        return Some(Kind::InvalidStreamTarget);
    }
    if let Ok(address) = host.parse::<IpAddr>() {
        return (!globally_reachable_unicast(address)).then_some(Kind::ForbiddenStreamTarget);
    }
    if host.eq_ignore_ascii_case("localhost") {
        return Some(Kind::ForbiddenStreamTarget);
    }
    (!is_hostname(host)).then_some(Kind::InvalidStreamTarget)
}

pub fn globally_reachable_unicast(address: IpAddr) -> bool {
    !match address.to_canonical() {
        IpAddr::V4(v4) => {
            v4.is_loopback()
                || v4.is_private()
                || v4.is_unspecified()
                || v4.is_link_local()
                || is_shared(v4)
                || v4.is_broadcast()
                || v4.is_multicast()
        }
        IpAddr::V6(v6) => {
            v6.is_loopback()
                || v6.is_unspecified()
                || v6.is_unique_local()
                || v6.is_unicast_link_local()
                || v6.is_multicast()
        }
    }
}

fn is_shared(address: Ipv4Addr) -> bool {
    let [first, second, ..] = address.octets();
    first == 100 && second & 0b1100_0000 == 0b0100_0000
}

pub fn is_hostname(host: &str) -> bool {
    !host.is_empty()
        && host.len() <= HOSTNAME_LEN_MAX
        && host
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'.')
        && host.split('.').all(|label| {
            !label.is_empty()
                && label.len() <= LABEL_LEN_MAX
                && !label.starts_with('-')
                && !label.ends_with('-')
        })
}
