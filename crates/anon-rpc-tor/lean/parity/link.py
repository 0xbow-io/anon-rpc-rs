"""Writes the link-* lines of parity/vectors.txt to standard output.

Run from the package directory: python3 -I parity/link.py > link.txt

The vectors are the link fuzz corpus's VERSIONS, CERTS and NETINFO inputs, the cases in this file,
and bodies built from SHAKE-256 of a label, which need no source to reproduce. The fuzz target
reads the first octet modulo 6 as the message: 0, 1 and 3 are these three.
AnonRpcTor/Parity/Link.lean documents the kinds.
"""

import hashlib
import pathlib

CRATE = pathlib.Path(__file__).resolve().parents[2]
CORPUS = CRATE / "fuzz" / "corpus" / "link"
KINDS = {0: "link-versions", 1: "link-certs", 3: "link-netinfo"}
BUILT = 200

VERSIONS = [
    "", "00", "0004", "0005", "0003", "0006", "000400", "00040005", "00050004", "00050005",
    "000300040005", "ffff0004", "0001000200030004000500060007", "00040004", "0000",
]

CERTS = [
    "", "00", "01", "0101", "010100", "01010000", "0101000141", "010100024141",
    "02010001410100014201", "0201000141010001420000", "0201000141020001420000",
    "0301000141020001420700014300", "ff01000141", "0101ffff41", "000102",
    "0500000000010000020000030000040000", "08000000010000020000030000040000050000060000070000",
]

NETINFO = [
    "", "000000", "00000000", "0000000000", "000000000000", "00000000000000",
    "000000000404c0a8000100", "000000000404c0a80001", "000000000404c0a800",
    "5f5f5f5f0610" + "20010db8000000000000000000000001" + "00",
    "ffffffff0410" + "00" * 16 + "00", "000000000604c0a8000100", "0000000007030102030000",
    "00000001040401020304020404050607080610" + "11" * 16,
    "00000001040401020304020404050607080610" + "11" * 15,
    "000000000404c0a8000101", "000000000000" + "00" * 503,
]


def shake(label, n):
    return hashlib.shake_256(label.encode()).digest(n)


def built_certs(index):
    seed = shake(f"link-certs {index}", 64)
    count = seed[0] % 6
    body = bytearray([count])
    for entry in range(count):
        cert_type = seed[1 + entry] % 9
        length = seed[8 + entry] % 24
        body += bytes([cert_type]) + length.to_bytes(2, "big")
        body += shake(f"link-certs {index} {entry}", length)
    if seed[20] % 4 == 0 and body:
        body = body[: seed[21] % len(body)]
    elif seed[20] % 4 == 1:
        body += seed[22:26]
    return bytes(body)


def address(seed, at):
    kind = [4, 6, 0, 7][seed[at] % 4]
    length = {4: 4, 6: 16}.get(kind, seed[at + 1] % 6)
    if seed[at + 2] % 5 == 0:
        length = seed[at + 3] % 20
    return bytes([kind, length]) + seed[at + 4 : at + 4 + length].ljust(length, b"\0")


def built_netinfo(index):
    seed = shake(f"link-netinfo {index}", 128)
    count = seed[4] % 4
    body = bytearray(seed[:4]) + address(seed, 8) + bytes([count])
    for entry in range(count):
        body += address(seed, 32 + 24 * entry)
    if seed[5] % 4 == 0 and body:
        body = body[: seed[6] % len(body)]
    elif seed[5] % 4 == 1:
        body += bytes(seed[7] % 16)
    return bytes(body)


def built_versions(index):
    seed = shake(f"link-versions {index}", 32)
    count = seed[0] % 6
    body = b"".join((seed[1 + i] % 8).to_bytes(2, "big") for i in range(count))
    return body + (seed[20:21] if seed[21] % 5 == 0 else b"")


def corpus():
    for path in sorted(CORPUS.iterdir()):
        data = path.read_bytes()
        if data and data[0] % 6 in KINDS:
            yield KINDS[data[0] % 6], data[1:]


def main():
    vectors = ["link-versions-body -"]
    vectors += ["link-versions " + v for v in VERSIONS]
    vectors += ["link-certs " + v for v in CERTS]
    vectors += ["link-netinfo " + v for v in NETINFO]
    for index in range(BUILT):
        vectors.append("link-versions " + built_versions(index).hex())
        vectors.append("link-certs " + built_certs(index).hex())
        vectors.append("link-netinfo " + built_netinfo(index).hex())
    vectors += [f"{kind} {data.hex()}" for kind, data in corpus()]
    print("\n".join(dict.fromkeys(vectors)))


main()
