//! Which addresses a worker's `fetch` may reach: everything globally
//! routable, and nothing on the host's own networks, unless the integrator
//! allows private networks. The ranges are node-harness's
//! (`impl/node-harness/src/host/address-policy.ts`).

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

/// IPv4 ranges that are not globally routable or that name the host itself.
const V4: [([u8; 4], u8); 11] = [
    ([0, 0, 0, 0], 8),      // "this host"
    ([10, 0, 0, 0], 8),     // RFC 1918
    ([100, 64, 0, 0], 10),  // CGNAT
    ([127, 0, 0, 0], 8),    // loopback
    ([169, 254, 0, 0], 16), // link-local, including cloud instance metadata
    ([172, 16, 0, 0], 12),  // RFC 1918
    ([192, 0, 0, 0], 24),   // IETF protocol assignments
    ([192, 168, 0, 0], 16), // RFC 1918
    ([198, 18, 0, 0], 15),  // benchmarking
    ([224, 0, 0, 0], 4),    // multicast
    ([240, 0, 0, 0], 4),    // reserved, including broadcast
];

/// IPv6 ranges likewise. IPv4-mapped addresses are refused outright, so a
/// mapped form cannot reach what the IPv4 rules refuse.
const V6: [(u128, u8); 6] = [
    (1, 128),            // loopback
    (0, 128),            // unspecified
    (0xfc00 << 112, 7),  // unique local
    (0xfe80 << 112, 10), // link-local
    (0xff00 << 112, 8),  // multicast
    (0xffff << 32, 96),  // IPv4-mapped
];

/// Whether `ip` is globally routable under the policy.
pub(crate) fn is_global(ip: IpAddr) -> bool {
    match ip {
        IpAddr::V4(ip) => !V4.iter().any(|&(net, bits)| in_v4(ip, net, bits)),
        IpAddr::V6(ip) => !V6.iter().any(|&(net, bits)| in_v6(ip, net, bits)),
    }
}

fn in_v4(ip: Ipv4Addr, net: [u8; 4], bits: u8) -> bool {
    let mask = u32::MAX << (32 - u32::from(bits));
    u32::from(ip) & mask == u32::from_be_bytes(net) & mask
}

fn in_v6(ip: Ipv6Addr, net: u128, bits: u8) -> bool {
    let mask = u128::MAX << (128 - u32::from(bits));
    u128::from(ip) & mask == net & mask
}

#[cfg(test)]
mod tests {
    use super::is_global;

    #[test]
    fn refuses_the_hosts_own_networks() {
        for ip in [
            "127.0.0.1",
            "10.1.2.3",
            "172.31.0.1",
            "192.168.1.1",
            "169.254.169.254",
            "100.64.0.1",
            "0.0.0.0",
            "::1",
            "::",
            "fd00::1",
            "fe80::1",
            "::ffff:127.0.0.1",
            "::ffff:8.8.8.8",
        ] {
            assert!(!is_global(ip.parse().unwrap()), "{ip}");
        }
        for ip in ["8.8.8.8", "172.32.0.1", "2001:4860:4860::8888"] {
            assert!(is_global(ip.parse().unwrap()), "{ip}");
        }
    }
}
