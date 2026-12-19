#!/usr/bin/env python3
"""Writes tor-unprefixed.txt: RSASSA-PKCS1-v1_5 signatures whose encoded data has no DigestInfo.

Usage (run isolated, sources passed by path):

    TOR_SOURCES=<dir> OPENSSL=<openssl 3 or later> python3 -I tor.py

TOR_SOURCES holds verbatim copies of a directory authority's
  consensus-microdesc   /tor/status-vote/current/consensus-microdesc
  authority-certs       /tor/keys/all

Tor signs its directory documents this way (dir-spec netdoc.md, "Signing documents"). The real
cases are every signature in those two documents: each authority's consensus signature, each
key certificate's signature by the identity key, and each cross-certificate by the signing key.
Each real case is also written with its data changed. The crafted cases use two keys this script
derives from fixed seeds and break one step of the encoding each. `openssl pkeyutl
-verifyrecover` must recover the data of every valid case and must not recover it from any other
case it can reach.
"""

import base64
import hashlib
import os
import re
import subprocess
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.environ["TOR_SOURCES"]
OPENSSL = os.environ.get("OPENSSL", "/opt/homebrew/bin/openssl")
TMP = tempfile.mkdtemp(prefix="tor-vectors-")
SHA1_DIGEST_INFO = bytes.fromhex("3021300906052b0e03021a05000414")
SIGNATURE = re.compile(rb"-----BEGIN (?:ID )?SIGNATURE-----\n(.*?)-----END (?:ID )?SIGNATURE-----\n",
                       re.S)
KEY = re.compile(rb"-----BEGIN RSA PUBLIC KEY-----\n(.*?)-----END RSA PUBLIC KEY-----\n", re.S)


def hx(b):
    return b.hex() if b else "-"


def ib(x):
    return x.to_bytes((x.bit_length() + 7) // 8 or 1, "big")


def kbytes(n):
    return (n.bit_length() + 7) // 8


def der_length(data, i):
    first = data[i]
    if first < 0x80:
        return first, i + 1
    count = first & 0x7F
    return int.from_bytes(data[i + 1:i + 1 + count], "big"), i + 1 + count


def der_integer(data, i):
    assert data[i] == 0x02
    length, start = der_length(data, i + 1)
    return int.from_bytes(data[start:start + length], "big"), start + length


def rsa_public_key(der):
    """(n, e) from a PKCS#1 RSAPublicKey."""
    assert der[0] == 0x30
    _, i = der_length(der, 1)
    n, i = der_integer(der, i)
    e, i = der_integer(der, i)
    assert i == len(der)
    return n, e


def der_uint(x):
    body = ib(x)
    if body[0] & 0x80:
        body = b"\x00" + body
    return b"\x02" + der_len(len(body)) + body


def der_len(n):
    if n < 0x80:
        return bytes([n])
    body = ib(n)
    return bytes([0x80 | len(body)]) + body


def pem(der):
    body = base64.encodebytes(der).replace(b"\n", b"")
    lines = [body[i:i + 64] for i in range(0, len(body), 64)]
    return b"-----BEGIN RSA PUBLIC KEY-----\n" + b"\n".join(lines) + b"\n-----END RSA PUBLIC KEY-----\n"


def key_der(n, e):
    body = der_uint(n) + der_uint(e)
    return b"\x30" + der_len(len(body)) + body


ORACLE_CALLS = [0]


def recovered(n, e, sig):
    """The data OpenSSL recovers from a type-1 padded signature, or None."""
    ORACLE_CALLS[0] += 1
    key = os.path.join(TMP, "key.pem")
    sig_path = os.path.join(TMP, "sig")
    with open(key, "wb") as f:
        f.write(pem(key_der(n, e)))
    with open(sig_path, "wb") as f:
        f.write(sig)
    run = subprocess.run([OPENSSL, "pkeyutl", "-verifyrecover", "-pubin", "-inkey", key,
                          "-pkeyopt", "rsa_padding_mode:pkcs1", "-in", sig_path],
                         capture_output=True)
    return run.stdout if run.returncode == 0 else None


def line(n, e, msg, sig, result):
    if len(sig) == kbytes(n) and int.from_bytes(sig, "big") < n:
        got = recovered(n, e, sig)
        assert (got == msg) == (result == "valid"), (n.bit_length(), result, got)
    return f"unprefixed n={hx(ib(n))} e={hx(ib(e))} msg={hx(msg)} sig={hx(sig)} result={result}"


def changed(msg):
    return msg[:-1] + bytes([msg[-1] ^ 0x01])


def real_cases():
    certs = open(os.path.join(SRC, "authority-certs"), "rb").read()
    consensus = open(os.path.join(SRC, "consensus-microdesc"), "rb").read()
    signing_keys = {}
    cases = []
    for start in [m.start() for m in re.finditer(rb"^dir-key-certificate-version ", certs, re.M)]:
        cert = certs[start:]
        keys = KEY.findall(cert.split(b"dir-key-certification\n")[0])
        identity_der = base64.b64decode(keys[0])
        signing_der = base64.b64decode(keys[1])
        identity, signing = rsa_public_key(identity_der), rsa_public_key(signing_der)
        signing_keys[hashlib.sha1(signing_der).hexdigest().upper()] = signing
        cross = SIGNATURE.search(cert.split(b"dir-key-crosscert\n", 1)[1]).group(1)
        cases.append((signing, hashlib.sha1(identity_der).digest(), base64.b64decode(cross)))
        signed_end = cert.index(b"dir-key-certification\n") + len(b"dir-key-certification\n")
        own = SIGNATURE.match(cert, signed_end).group(1)
        cases.append((identity, hashlib.sha1(cert[:signed_end]).digest(), base64.b64decode(own)))
    item = re.compile(rb"^directory-signature (?:(sha1|sha256) )?([0-9A-F]{40}) ([0-9A-F]{40})\n",
                      re.M)
    first = item.search(consensus)
    signed = consensus[:first.start() + len(b"directory-signature ")]
    for m in item.finditer(consensus):
        algorithm = (m.group(1) or b"sha1").decode()
        sig = SIGNATURE.match(consensus, m.end()).group(1)
        key = signing_keys[m.group(3).decode()]
        cases.append((key, hashlib.new(algorithm, signed).digest(), base64.b64decode(sig)))
    lines = []
    for (n, e), msg, sig in cases:
        lines.append(line(n, e, msg, sig, "valid"))
        lines.append(line(n, e, changed(msg), sig, "mismatch"))
    return lines


def probable_prime(x):
    if x % 2 == 0:
        return False
    d, s = x - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]:
        y = pow(a, d, x)
        if y in (1, x - 1):
            continue
        for _ in range(s - 1):
            y = pow(y, 2, x)
            if y == x - 1:
                break
        else:
            return False
    return True


def seeded_prime(label, bits):
    counter = 0
    while True:
        out = b""
        while len(out) * 8 < bits:
            out += hashlib.sha256(f"{label}/{counter}/{len(out)}".encode()).digest()
        x = int.from_bytes(out, "big") >> (len(out) * 8 - bits)
        x |= (3 << (bits - 2)) | 1
        if probable_prime(x) and (x - 1) % 65537 != 0:
            return x
        counter += 1


def seeded_key(bits):
    p = seeded_prime(f"tor unprefixed {bits} p", bits // 2)
    q = seeded_prime(f"tor unprefixed {bits} q", bits // 2)
    n, e = p * q, 65537
    assert n.bit_length() == bits
    return n, e, pow(e, -1, (p - 1) * (q - 1))


def raw_sign(key, em):
    n, e, d = key
    return pow(int.from_bytes(em, "big"), d, n).to_bytes(kbytes(n), "big")


def encode(data, k, fault=None):
    ps = b"\xff" * (k - len(data) - 3)
    if fault == "ps-fe":
        ps = ps[:4] + b"\xfe" + ps[5:]
    block_type = b"\x02" if fault == "block-type" else b"\x01"
    separator = b"\x01" if fault == "separator" else b"\x00"
    return b"\x00" + block_type + ps + separator + data


def crafted_cases():
    lines = []
    for bits in (1024, 2048):
        key = seeded_key(bits)
        n, e, _ = key
        k = kbytes(n)
        for data in [hashlib.sha1(b"tor").digest(), hashlib.sha256(b"tor").digest()]:
            sig = raw_sign(key, encode(data, k))
            lines.append(line(n, e, data, sig, "valid"))
            lines.append(line(n, e, changed(data), sig, "mismatch"))
            lines.append(line(n, e, data, raw_sign(key, encode(SHA1_DIGEST_INFO + data, k)),
                              "mismatch"))
            for fault in ["ps-fe", "block-type", "separator"]:
                lines.append(line(n, e, data, raw_sign(key, encode(data, k, fault)), "mismatch"))
            lines.append(line(n, e, data[:-1], sig, "mismatch"))
            lines.append(line(n, e, data, n.to_bytes(k, "big"), "out-of-range"))
            lines.append(line(n, e, data, sig[1:], "signature-length"))
            lines.append(line(n, e, data, b"\x00" + sig, "signature-length"))
        longest = bytes(range(k - 11))
        lines.append(line(n, e, longest, raw_sign(key, encode(longest, k)), "valid"))
        lines.append(line(n, e, b"", raw_sign(key, encode(b"", k)), "valid"))
        too_long = bytes(range(k - 10))
        short_ps = b"\x00\x01" + b"\xff" * 7 + b"\x00" + too_long
        lines.append(line(n, e, too_long, raw_sign(key, short_ps), "modulus-too-short"))
    return lines


def main():
    lines = real_cases()
    real = len(lines)
    lines += crafted_cases()
    header = [
        "RSASSA-PKCS1-v1_5 with the data in place of the DigestInfo, as Tor signs directory",
        f"documents. {real} cases are every signature in a consensus-microdesc and the key",
        "certificates fetched from a directory authority on 2026-12-19, valid and with changed",
        "data; the rest are built by tor.py on two seeded keys. OpenSSL agrees with every verdict",
        "it can reach.",
    ]
    with open(os.path.join(HERE, "tor-unprefixed.txt"), "w") as f:
        for h in header:
            f.write(f"# {h}\n")
        for l in lines:
            f.write(l + "\n")
    print(f"tor-unprefixed.txt: {len(lines)} cases, {real} real, oracle calls {ORACLE_CALLS[0]}")


if __name__ == "__main__":
    main()
