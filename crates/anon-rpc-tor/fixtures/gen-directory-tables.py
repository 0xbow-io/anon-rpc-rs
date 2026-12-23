#!/usr/bin/env python3
"""Writes src/dir/fallback.rs from Arti's built-in authority and fallback lists.

Usage (run isolated, from the crate directory):

    python3 -I fixtures/gen-directory-tables.py <tor-dircommon source dir> > src/dir/fallback.rs

The source is the tor-dircommon 0.49.0 crate: src/authority.rs for the nine v3 identities and
their directory addresses, and data/fallback_dirs.rs for the fallback directories. The file
records the crate and the list's "Generated on" line as FALLBACK_DIRS_SOURCE and
FALLBACK_DIRS_GENERATED.
"""

import base64
import ipaddress
import os
import re
import sys


def rust_bytes(data):
    return "[" + ", ".join(f"0x{b:02x}" for b in data) + "]"


def rust_addr(text):
    host, port = text.rsplit(":", 1)
    host = host.strip("[]")
    address = ipaddress.ip_address(host)
    if address.version == 4:
        octets = ", ".join(str(b) for b in address.packed)
        return f"SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::new({octets}), {port}))"
    segments = ", ".join(
        f"0x{int.from_bytes(address.packed[i:i + 2], 'big'):x}" for i in range(0, 16, 2)
    )
    return f"SocketAddr::V6(SocketAddrV6::new(Ipv6Addr::new({segments}), {port}, 0, 0))"


def authorities(source):
    text = open(f"{source}/src/authority.rs").read()
    idents = re.findall(r'rsa\("([0-9A-F]{40})"\), // (\w+)', text)
    uploads = text[text.index("fn default_uploads"):text.index("fn default_downloads")]
    parts = re.split(r"^\s*// (\w+)\n", uploads, flags=re.M)
    addresses = {
        name: re.findall(r'sa\("([^"]+)"\)', body) for name, body in zip(parts[1::2], parts[2::2])
    }
    return [(name, bytes.fromhex(ident), addresses[name]) for ident, name in idents]


def fallbacks(source):
    text = open(f"{source}/data/fallback_dirs.rs").read()
    entries = re.findall(r'fallback\(\s*"([0-9A-F]{40})",\s*"([^"]+)",\s*&\[(.*?)\],\s*\)', text, re.S)
    out = []
    for rsa, ed, ports in entries:
        ed_bytes = base64.b64decode(ed + "=" * (-len(ed) % 4), validate=True)
        assert len(ed_bytes) == 32
        out.append((bytes.fromhex(rsa), ed_bytes, re.findall(r'"([^"]+)"', ports)))
    return out


def provenance(source):
    text = open(f"{source}/data/fallback_dirs.rs").read()
    generated = re.search(r"^// Generated on: (.+)$", text, re.M).group(1).strip()
    crate = re.fullmatch(r"(tor-dircommon)-(\d+\.\d+\.\d+)", os.path.basename(os.path.normpath(source)))
    return f"{crate.group(1)} {crate.group(2)} data/fallback_dirs.rs", generated


def main():
    source = sys.argv[1]
    auths = authorities(source)
    falls = fallbacks(source)
    assert len(auths) == 9 and len(falls) == 200
    origin, generated = provenance(source)
    print("use core::net::{Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};")
    print()
    print("use super::authority::{Authority, FallbackDir};")
    print()
    print(f'pub const FALLBACK_DIRS_SOURCE: &str = "{origin}";')
    print(f'pub const FALLBACK_DIRS_GENERATED: &str = "{generated}";')
    print()
    print(f"pub const AUTHORITIES: [Authority; {len(auths)}] = [")
    for name, ident, addrs in auths:
        print("    Authority {")
        print(f'        nickname: "{name}",')
        print(f"        v3ident: {rust_bytes(ident)},")
        print("        dir_ports: &[")
        for addr in addrs:
            print(f"            {rust_addr(addr)},")
        print("        ],")
        print("    },")
    print("];")
    print()
    print(f"pub const FALLBACK_DIRS: [FallbackDir; {len(falls)}] = [")
    for rsa, ed, ports in falls:
        print("    FallbackDir {")
        print(f"        rsa_identity: {rust_bytes(rsa)},")
        print(f"        ed25519_identity: {rust_bytes(ed)},")
        print("        or_ports: &[")
        for port in ports:
            print(f"            {rust_addr(port)},")
        print("        ],")
        print("    },")
    print("];")


main()
