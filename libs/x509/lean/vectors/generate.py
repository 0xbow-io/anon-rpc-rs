#!/usr/bin/env python3
"""Writes the X.509 vector files the `x509-vectors` runner reads.

    OPENSSL=<openssl 3.5 or later> TMPDIR=<scratch> python3 -I generate.py [suite]...

Sources, each recorded with its SHA-256 in the header of the file it feeds:

* `CARGO_REGISTRY_SRC` (default: the crates.io checkout under ~/.cargo/registry/src): webpki
  0.22.0 (Chromium's verify_signed_data files and its integration certificates),
  rustls-platform-verifier 0.7.1 (mock and real-world chains), webpki-root-certs 1.0.12 (the
  anchors of the real-world chains) and rustls-webpki 0.103.17 (its name-matching tables).
* `GO_PKITS` (default: Go 1.27.4's crypto/x509/testdata/nist-pkits): the NIST PKITS
  certificates and Go's machine-readable verdicts.
* `sources/` in this directory: excerpts of primary texts, each with its origin and digest.
* `sources/fuzz-differential.txt`: the chains the x509 differential fuzz target generates for
  its minimized findings, written from the target's own certificate builder.

The generated suites (`generated-*.txt`) come from keys and certificates this script makes with
the OpenSSL command line, so a rerun writes different bytes with the same cases and verdicts.
Every generated chain is also verified with `openssl verify`, and the script stops when OpenSSL
disagrees with the expected verdict unless the case records why the profile differs.
"""

import base64
import calendar
import hashlib
import ipaddress
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REGISTRY = Path(os.environ.get(
    "CARGO_REGISTRY_SRC",
    Path.home() / ".cargo/registry/src/index.crates.io-1949cf8c6b5b557f"))
GO_PKITS = Path(os.environ.get(
    "GO_PKITS", "/opt/homebrew/Cellar/go/1.27.4/libexec/src/crypto/x509/testdata/nist-pkits"))
OPENSSL = os.environ.get("OPENSSL", "/opt/homebrew/bin/openssl")
SOURCES = HERE / "sources"
WEBPKI = REGISTRY / "webpki-0.22.0"
CHROMIUM = WEBPKI / "third-party/chromium/data/verify_signed_data"
PLATFORM = REGISTRY / "rustls-platform-verifier-0.7.1/src/tests"
ROOT_CERTS = REGISTRY / "webpki-root-certs-1.0.12/src/lib.rs"
RUSTLS_NAMES = REGISTRY / "rustls-webpki-0.103.17/src/subject_name"

# The validation time of the generated suites: 2026-12-08T12:00:00Z.
TIME = "20261208120000"


def sha256_hex(b):
    return hashlib.sha256(b).hexdigest()


def file_source(path):
    data = Path(path).read_bytes()
    try:
        shown = Path(path).relative_to(REGISTRY)
        shown = f"crates.io {shown}"
    except ValueError:
        shown = str(path)
    return f"{shown} sha256={sha256_hex(data)}"


def write_suite(name, title, sources, lines, expected):
    cases = [l for l in lines if l and not l.startswith("#")]
    assert len(cases) == expected, f"{name}: {len(cases)} cases, expected {expected}"
    head = [f"# {title}"] + [f"# source: {s}" for s in sources] + [f"# cases: {expected}"]
    (HERE / name).write_text("\n".join(head + lines) + "\n")
    print(f"{name}: {expected} cases")


def hx(b):
    return b.hex() if b else "-"


def hxl(items):
    return ",".join(i.hex() for i in items) if items else "-"


# ---------------------------------------------------------------------------------------------
# DER

def enc_len(n):
    if n < 128:
        return bytes([n])
    o = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(o)]) + o


def tlv(tag, content):
    tag = bytes([tag]) if isinstance(tag, int) else tag
    return tag + enc_len(len(content)) + content


def seq(*items):
    return tlv(0x30, b"".join(items))


def set_of(*items):
    return tlv(0x31, b"".join(sorted(items)))


def integer(i):
    n = max(1, (i.bit_length() + 8) // 8) if i >= 0 else max(1, ((-i - 1).bit_length() + 8) // 8)
    return tlv(0x02, i.to_bytes(n, "big", signed=True))


def subid(v):
    out = [v & 0x7F]
    v >>= 7
    while v:
        out.append(0x80 | (v & 0x7F))
        v >>= 7
    return bytes(reversed(out))


def oid_contents(dotted):
    arcs = [int(a) for a in dotted.split(".")]
    return b"".join(subid(a) for a in [40 * arcs[0] + arcs[1]] + arcs[2:])


def oid(dotted):
    return tlv(0x06, oid_contents(dotted))


def bit_string(b, unused=0):
    return tlv(0x03, bytes([unused]) + b)


def octet_string(b):
    return tlv(0x04, b)


NULL = b"\x05\x00"
TRUE = b"\x01\x01\xff"


def utf8(s):
    return tlv(0x0C, s.encode())


def printable(s):
    return tlv(0x13, s.encode())


def utc_time(s):
    return tlv(0x17, s.encode())


def gen_time(s):
    return tlv(0x18, s.encode())


def ctx(n, content, constructed=False):
    return tlv((0xA0 if constructed else 0x80) | n, content)


def read_tlv(b, i=0):
    """The element at `i`: (identifier octet, contents, end). Single-octet tags only."""
    tag = b[i]
    n = b[i + 1]
    if n < 128:
        start, length = i + 2, n
    else:
        k = n & 0x7F
        start, length = i + 2 + k, int.from_bytes(b[i + 2:i + 2 + k], "big")
    return tag, b[start:start + length], start + length


def children(b):
    out, i = [], 0
    while i < len(b):
        _, _, end = read_tlv(b, i)
        out.append(b[i:end])
        i = end
    return out


def pem_blocks(text):
    out = {}
    for m in re.finditer(r"-----BEGIN ([A-Z ]+)-----\n(.*?)-----END \1-----", text, re.S):
        out[m.group(1)] = base64.b64decode("".join(m.group(2).split()))
    return out


# ---------------------------------------------------------------------------------------------
# OpenSSL

SCRATCH = Path(tempfile.mkdtemp(prefix="x509-vectors-"))
_counter = [0]


def scratch(suffix):
    _counter[0] += 1
    return SCRATCH / f"f{_counter[0]}{suffix}"


def openssl(*args, data=None):
    r = subprocess.run([OPENSSL, *args], input=data, capture_output=True)
    if r.returncode != 0:
        raise RuntimeError(f"openssl {' '.join(map(str, args))}: {r.stderr.decode()[:400]}")
    return r.stdout


GENPKEY = {
    "p256": ["-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-256"],
    "p384": ["-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-384"],
    "p521": ["-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-521"],
    "ed25519": ["-algorithm", "ED25519"],
    "x25519": ["-algorithm", "X25519"],
    "rsa1024": ["-algorithm", "RSA", "-pkeyopt", "rsa_keygen_bits:1024"],
    "rsa2048": ["-algorithm", "RSA", "-pkeyopt", "rsa_keygen_bits:2048"],
    "rsa3072": ["-algorithm", "RSA", "-pkeyopt", "rsa_keygen_bits:3072"],
    "rsapss2048": ["-algorithm", "RSA-PSS", "-pkeyopt", "rsa_keygen_bits:2048"],
    "mldsa44": ["-algorithm", "ML-DSA-44"],
    "mldsa65": ["-algorithm", "ML-DSA-65"],
    "mldsa87": ["-algorithm", "ML-DSA-87"],
}


class Key:
    def __init__(self, kind):
        self.kind = kind
        self.path = scratch(".key")
        openssl("genpkey", *GENPKEY[kind], "-out", self.path)
        self.spki = openssl("pkey", "-in", self.path, "-pubout", "-outform", "DER")
        _, contents, _ = read_tlv(self.spki)
        bits = children(contents)[1]
        self.key_bits = read_tlv(bits)[1][1:]

    def sign(self, alg, data):
        d = scratch(".bin")
        d.write_bytes(data)
        out = scratch(".sig")
        a = ALGS[alg]
        if a["mode"] == "raw":
            openssl("pkeyutl", "-sign", "-inkey", self.path, "-rawin", "-in", d, "-out", out)
        else:
            extra = []
            if a["mode"] == "pss":
                extra = ["-sigopt", "rsa_padding_mode:pss", "-sigopt", f"rsa_pss_saltlen:{a['salt']}",
                         "-sigopt", f"rsa_mgf1_md:{a['hash']}"]
            openssl("dgst", f"-{a['hash']}", "-sign", self.path, *extra, "-out", out, d)
        return out.read_bytes()


_keys = {}


def key(name, kind=None):
    """The key called `name`, made on first use with `kind` (default: the name)."""
    if name not in _keys:
        _keys[name] = Key(kind or name)
    return _keys[name]


def hash_alg(name, params=NULL):
    o = {"sha1": "1.3.14.3.2.26", "sha256": "2.16.840.1.101.3.4.2.1",
         "sha384": "2.16.840.1.101.3.4.2.2", "sha512": "2.16.840.1.101.3.4.2.3"}[name]
    return seq(oid(o), params) if params is not None else seq(oid(o))


def pss_alg(h, mgf, salt, hash_params=NULL, explicit_salt=False):
    fields = [ctx(0, hash_alg(h, hash_params), True),
              ctx(1, seq(oid("1.2.840.113549.1.1.8"), hash_alg(mgf, hash_params)), True)]
    if salt != 20 or explicit_salt:
        fields.append(ctx(2, integer(salt), True))
    return seq(oid("1.2.840.113549.1.1.10"), seq(*fields))


ALGS = {
    "ecdsa-sha256": {"der": seq(oid("1.2.840.10045.4.3.2")), "mode": "dgst", "hash": "sha256"},
    "ecdsa-sha384": {"der": seq(oid("1.2.840.10045.4.3.3")), "mode": "dgst", "hash": "sha384"},
    "ecdsa-sha512": {"der": seq(oid("1.2.840.10045.4.3.4")), "mode": "dgst", "hash": "sha512"},
    "ed25519": {"der": seq(oid("1.3.101.112")), "mode": "raw"},
    "rsa-sha1": {"der": seq(oid("1.2.840.113549.1.1.5"), NULL), "mode": "dgst", "hash": "sha1"},
    "rsa-sha256": {"der": seq(oid("1.2.840.113549.1.1.11"), NULL), "mode": "dgst", "hash": "sha256"},
    "rsa-sha384": {"der": seq(oid("1.2.840.113549.1.1.12"), NULL), "mode": "dgst", "hash": "sha384"},
    "rsa-sha512": {"der": seq(oid("1.2.840.113549.1.1.13"), NULL), "mode": "dgst", "hash": "sha512"},
    "rsa-sha256-absent": {"der": seq(oid("1.2.840.113549.1.1.11")), "mode": "dgst", "hash": "sha256"},
    "pss-sha256": {"der": pss_alg("sha256", "sha256", 32), "mode": "pss", "hash": "sha256", "salt": 32},
    "pss-sha384": {"der": pss_alg("sha384", "sha384", 48), "mode": "pss", "hash": "sha384", "salt": 48},
    "pss-sha512": {"der": pss_alg("sha512", "sha512", 64), "mode": "pss", "hash": "sha512", "salt": 64},
    "pss-sha256-absent": {"der": pss_alg("sha256", "sha256", 32, None), "mode": "pss",
                          "hash": "sha256", "salt": 32},
    "pss-sha256-salt20": {"der": pss_alg("sha256", "sha256", 20, explicit_salt=True), "mode": "pss", "hash": "sha256",
                          "salt": 20},
    "mldsa44": {"der": seq(oid("2.16.840.1.101.3.4.3.17")), "mode": "raw"},
    "mldsa65": {"der": seq(oid("2.16.840.1.101.3.4.3.18")), "mode": "raw"},
    "mldsa87": {"der": seq(oid("2.16.840.1.101.3.4.3.19")), "mode": "raw"},
}


# ---------------------------------------------------------------------------------------------
# Certificates

ATTR = {"CN": "2.5.4.3", "O": "2.5.4.10", "OU": "2.5.4.11", "C": "2.5.4.6", "DC":
        "0.9.2342.19200300.100.1.25"}


def dn(*rdns):
    """A Name: each RDN a list of (type, value element), or a (type, str) pair in UTF8String
    (PrintableString for C)."""
    out = []
    for r in rdns:
        if isinstance(r, tuple):
            r = [r]
        atvs = []
        for t, v in r:
            if isinstance(v, str):
                v = printable(v) if t == "C" else utf8(v)
            atvs.append(seq(oid(ATTR.get(t, t)), v))
        out.append(set_of(*atvs))
    return seq(*out)


def ext(o, value, critical=False):
    return seq(oid(o), *([TRUE] if critical else []), octet_string(value))


def named_bits(bits):
    n = max(bits) + 1
    nbytes = (n + 7) // 8
    v = 0
    for b in bits:
        v |= 1 << (8 * nbytes - 1 - b)
    return bit_string(v.to_bytes(nbytes, "big"), 8 * nbytes - n)


def bc(ca=True, path_len=None, critical=True):
    fields = ([TRUE] if ca else []) + ([integer(path_len)] if path_len is not None else [])
    return ext("2.5.29.19", seq(*fields), critical)


KU_DS, KU_KE, KU_CERT, KU_CRL = 0, 2, 5, 6


def ku(*bits, critical=True):
    return ext("2.5.29.15", named_bits(bits), critical)


SERVER_AUTH, CLIENT_AUTH = "1.3.6.1.5.5.7.3.1", "1.3.6.1.5.5.7.3.2"


def eku(*oids):
    return ext("2.5.29.37", seq(*(oid(o) for o in oids)))


def gn_dns(s):
    return ctx(2, s.encode() if isinstance(s, str) else s)


def gn_ip(s):
    return ctx(7, ipaddress.ip_address(s).packed)


def gn_uri(s):
    return ctx(6, s.encode())


def gn_email(s):
    return ctx(1, s.encode())


def gn_dir(name):
    return ctx(4, name, True)


def san(*names, critical=False):
    return ext("2.5.29.17", seq(*names), critical)


def ip_subtree(net):
    n = ipaddress.ip_network(net)
    return ctx(7, n.network_address.packed + n.netmask.packed)


def nc_value(permitted=(), excluded=()):
    fields = []
    if permitted:
        fields.append(ctx(0, b"".join(seq(g) for g in permitted), True))
    if excluded:
        fields.append(ctx(1, b"".join(seq(g) for g in excluded), True))
    return seq(*fields)


def nc(permitted=(), excluded=()):
    return ext("2.5.29.30", nc_value(permitted, excluded), True)


def ski(k):
    return ext("2.5.29.14", octet_string(hashlib.sha1(k.key_bits).digest()))


def aki(k):
    return ext("2.5.29.35", seq(ctx(0, hashlib.sha1(k.key_bits).digest())))


NB, NA = utc_time("260101000000Z"), utc_time("271231235959Z")


def tbs_cert(*, serial, alg, issuer, subject, spki, exts=(), version=2, nb=NB, na=NA,
             after_spki=None):
    fields = []
    if version is not None:
        fields.append(ctx(0, integer(version), True))
    fields += [integer(serial), alg, issuer, seq(nb, na), subject, spki]
    if after_spki is not None:
        fields.append(after_spki)
    elif exts:
        fields.append(ctx(3, seq(*exts), True))
    return seq(*fields)


def certificate(tbs, alg, signature, unused=0):
    return seq(tbs, alg, bit_string(signature, unused))


_serial = [1000]


def issue(subject, subject_key, issuer, issuer_key, alg="ecdsa-sha256", exts=(), **kw):
    _serial[0] += 1
    kw.setdefault("serial", _serial[0])
    a = ALGS[alg]["der"]
    tbs = tbs_cert(alg=a, issuer=issuer, subject=subject, spki=subject_key.spki, exts=exts, **kw)
    return certificate(tbs, a, issuer_key.sign(alg, tbs))


def ca_exts(k, issuer_key=None, path_len=None, extra=()):
    out = [bc(True, path_len), ku(KU_CERT, KU_CRL), ski(k)]
    if issuer_key is not None:
        out.append(aki(issuer_key))
    return out + list(extra)


def leaf_exts(k, issuer_key, names, extra=(), key_usage=(KU_DS,), ekus=(SERVER_AUTH,)):
    out = []
    if key_usage is not None:
        out.append(ku(*key_usage))
    if ekus is not None:
        out.append(eku(*ekus))
    if names is not None:
        out.append(san(*names))
    return out + [ski(k), aki(issuer_key)] + list(extra)


def root(name, k, alg, extra=(), path_len=None):
    n = dn(("CN", name))
    return n, issue(n, k, n, k, alg, ca_exts(k, None, path_len, extra))


def epoch(t):
    return calendar.timegm((int(t[0:4]), int(t[4:6]), int(t[6:8]), int(t[8:10]), int(t[10:12]),
                            int(t[12:14])))


def pem(der, label="CERTIFICATE"):
    b = base64.encodebytes(der).decode().replace("\n", "")
    body = "\n".join(b[i:i + 64] for i in range(0, len(b), 64))
    return f"-----BEGIN {label}-----\n{body}\n-----END {label}-----\n"


def openssl_verify(anchors, ee, inter, ref, time=TIME):
    ca = scratch(".pem")
    ca.write_text("".join(pem(a) for a in anchors))
    leaf = scratch(".pem")
    leaf.write_text(pem(ee))
    args = ["verify", "-no-CApath", "-no-CAstore", "-x509_strict", "-purpose", "sslserver",
            "-attime", str(epoch(time)), "-CAfile", ca]
    if inter:
        u = scratch(".pem")
        u.write_text("".join(pem(i) for i in inter))
        args += ["-untrusted", u]
    kind, value = ref
    args += ["-verify_ip", value] if kind == "ip" else ["-verify_hostname", value]
    r = subprocess.run([OPENSSL, *args, leaf], capture_output=True)
    return r.returncode == 0, (r.stdout + r.stderr).decode(errors="replace").strip()


def ref_field(ref):
    kind, value = ref
    if kind == "ip":
        return f"ip={ipaddress.ip_address(value).packed.hex()}"
    return f"dns={value.encode().hex()}"


# ---------------------------------------------------------------------------------------------
# Rust literal tables (rustls-webpki) and byte strings (webpki-root-certs)

def rust_bytes(lit):
    out, i = bytearray(), 0
    while i < len(lit):
        c = lit[i]
        if c != "\\":
            out += c.encode()
            i += 1
            continue
        e = lit[i + 1]
        if e == "x":
            out.append(int(lit[i + 2:i + 4], 16))
            i += 4
        else:
            out.append({"n": 10, "t": 9, "r": 13, "0": 0, "\\": 92, '"': 34, "'": 39}[e])
            i += 2
    return bytes(out)


def rust_table(text, name):
    start = text.index(f"const {name}:")
    body = text[text.index("= &[", start):text.index("\n    ];", start)]
    body = re.sub(r"//[^\n]*", "", body)
    pat = re.compile(r'\(\s*((?:b?"(?:[^"\\]|\\.)*",\s*)+)(Ok\((?:true|false)\)|Err\(Error::\w+\)),?\s*\)')
    rows = []
    for m in pat.finditer(body):
        strs = re.findall(r'b?"((?:[^"\\]|\\.)*)"', m.group(1))
        rows.append(([rust_bytes(s) for s in strs], m.group(2)))
    return rows


# ---------------------------------------------------------------------------------------------
# Suites

def der_suite():
    """Hand-written DER cases for each X.690 rule the decoder enforces, with the error the
    first violated rule names (decoding runs identifier, length, then contents octets)."""
    big = bytes(range(128))
    def nest(n):
        b = b"\x30\x00"
        for _ in range(n - 1):
            b = seq(b)
        return b
    arc_max = (1 << 128) - 1
    arc_ok = oid_contents("2.25." + str(arc_max))
    arc_over = b"\x2a" + subid(1 << 128)
    cases = [
        # (hex, result, why)
        ("0101ff", "ok", "BOOLEAN TRUE (§11.1)"),
        ("010100", "ok", "BOOLEAN FALSE"),
        ("010101", "der.booleanValue", "§11.1: TRUE is 0xff"),
        ("0100", "der.booleanLength", "§8.2.1: one octet"),
        ("01020000", "der.booleanLength", "§8.2.1: one octet"),
        ("020100", "ok", "INTEGER 0"),
        ("02017f", "ok", "INTEGER 127"),
        ("02020080", "ok", "INTEGER 128 needs the leading zero"),
        ("0201ff", "ok", "INTEGER -1"),
        ("020280ff", "ok", "INTEGER -32513"),
        ("0202ff7f", "ok", "INTEGER -129"),
        ("0200", "der.integerEmpty", "§8.3.1"),
        ("02020000", "der.integerNotMinimal", "§8.3.2: nine zero bits"),
        ("0202007f", "der.integerNotMinimal", "§8.3.2"),
        ("0202ff80", "der.integerNotMinimal", "§8.3.2: nine one bits"),
        ("0a0101", "ok", "ENUMERATED 1"),
        ("0a020001", "der.integerNotMinimal", "§8.4 encodes ENUMERATED as INTEGER"),
        ("030100", "ok", "empty BIT STRING"),
        ("03020780", "ok", "one bit set, seven unused"),
        ("0303000102", "ok", "whole octets"),
        ("0300", "der.bitStringEmpty", "§8.6.2: the initial octet"),
        ("030108", "der.unusedBitsRange", "§8.6.2.2: 0 to 7"),
        ("030101", "der.unusedBitsRange", "§8.6.2.3: no octets, so 0"),
        ("030208ff", "der.unusedBitsRange", "§8.6.2.2"),
        ("03020181", "der.unusedBitsNonzero", "§11.2.1: unused bits are zero"),
        ("0400", "ok", "empty OCTET STRING"),
        ("04020102", "ok", "OCTET STRING"),
        ("2400", "der.constructedForm", "§10.2: OCTET STRING primitive"),
        ("0500", "ok", "NULL"),
        ("050100", "der.nullNotEmpty", "§8.8.2"),
        ("06032a8648", "ok", "OID 1.2.840"),
        ("060100", "ok", "OID 0.0"),
        ("060150", "ok", "OID 2.0"),
        ("06014f", "ok", "OID 1.39"),
        ("0603883701", "ok", "OID 2.999.1"),
        (tlv(0x06, arc_ok).hex(), "ok", "an arc of 128 bits"),
        (tlv(0x06, arc_over).hex(), "der.oidArcOverflow", "an arc of 129 bits, beyond maxArcBits"),
        ("0600", "der.oidEmpty", "§8.19.2"),
        ("060280 01".replace(" ", ""), "der.oidNotMinimal", "§8.19.2: no leading 0x80"),
        ("06032a8001", "der.oidNotMinimal", "§8.19.2: no leading 0x80"),
        ("060181", "der.oidTruncated", "§8.19.2: the last subidentifier never ends"),
        ("0d0381fd59", "ok", "RELATIVE-OID 32473"),
        ("0d00", "der.oidEmpty", "§8.20.2"),
        ("170d3439313233313233353935395a", "ok", "UTCTime 2049-12-31T23:59:59Z"),
        ("170d3530303130313030303030305a", "ok", "UTCTime 1950-01-01"),
        ("170b343931323331323335395a", "der.timeFormat", "RFC 5280 §4.1.2.5.1: seconds"),
        ("17113439313233313233353935392b30303030", "der.timeFormat", "§11.8: Z"),
        ("170d3439313233313233353936305a", "der.timeRange", "second 60"),
        ("170d3439313333313233353935395a", "der.timeRange", "month 13"),
        ("170d3439313233313234303030305a", "der.timeRange", "hour 24"),
        ("170d3439303233303030303030305a", "der.timeRange", "February 30"),
        ("170d34393132333132333539355a5a", "der.timeFormat", "a letter for a digit"),
        ("180f32303530303130313030303030305a", "ok", "GeneralizedTime 2050-01-01"),
        ("180f32303234303232393030303030305a", "ok", "a leap day"),
        ("180f32303233303232393030303030305a", "der.timeRange", "2023 isn't a leap year"),
        ("180f31393030303232393030303030305a", "der.timeRange", "1900 isn't a leap year"),
        ("180f32303030303232393030303030305a", "ok", "2000 is a leap year"),
        ("18113230343931323331323335393539 2e355a".replace(" ", ""), "der.timeFormat",
         "RFC 5280 §4.1.2.5.2: no fractional seconds"),
        ("180e3230343931323331323335393539", "der.timeFormat", "§11.7: Z"),
        ("3700", "der.constructedForm", "§10.2"),
        ("130f416231202728292b2c2d2e2f3a3d3f", "ok", "PrintableString's characters"),
        ("130140", "der.stringCharacter", "'@' isn't printable"),
        ("1603616263", "ok", "IA5String"),
        ("160180", "der.stringCharacter", "IA5String is 7-bit"),
        ("1204313220 33".replace(" ", ""), "ok", "NumericString"),
        ("12023161", "der.stringCharacter", "NumericString digit and space only"),
        ("1a017f", "der.stringCharacter", "VisibleString excludes DEL"),
        ("1403ff0080", "ok", "TeletexString read as Latin-1"),
        ("0c02c3a9", "ok", "UTF8String é"),
        ("0c04f09f9880", "ok", "UTF8String U+1F600"),
        ("0c02c080", "der.utf8Invalid", "RFC 3629: overlong"),
        ("0c03eda080", "der.utf8Invalid", "RFC 3629: surrogate"),
        ("0c04f4908080", "der.utf8Invalid", "RFC 3629: above U+10FFFF"),
        ("0c01c3", "der.utf8Invalid", "a truncated sequence"),
        ("1e0400e900e9", "ok", "BMPString"),
        ("1e0300e900", "der.stringCharacter", "BMPString is two-octet units"),
        ("1e02d800", "der.stringCharacter", "a surrogate unit"),
        ("1c040001f600", "ok", "UniversalString"),
        ("1c0400110000", "der.stringCharacter", "above U+10FFFF"),
        ("3000", "ok", "empty SEQUENCE"),
        ("3003020101", "ok", "SEQUENCE"),
        ("1000", "der.primitiveForm", "§8.9.1"),
        ("1100", "der.primitiveForm", "§8.11.1"),
        ("3106020101020102", "ok", "SET OF in order"),
        ("3106020102020101", "der.setOfUnsorted", "§11.6"),
        ("3106020101020101", "ok", "equal components are in order"),
        ("31070401000402 0000".replace(" ", ""), "ok", "§11.6 compares octets"),
        ("3107040200000401 00".replace(" ", ""), "der.setOfUnsorted", "§11.6"),
        ("a003020101", "ok", "[0] constructed"),
        ("8001ff", "ok", "[0] primitive"),
        ("9f1f00", "ok", "[31], the first high tag number"),
        ("9f1e00", "der.tagNotMinimal", "§8.1.2.2: below 31 takes one octet"),
        ("9f801f00", "der.tagNotMinimal", "§8.1.2.4.2 c: no leading 0x80"),
        ("9f8180800000", "ok", "[2^21], four subsequent octets, maxTagNumberOctets"),
        ("9f818080808000", "der.tagNumberOverflow", "five subsequent octets"),
        ("5f2000", "ok", "[APPLICATION 32]"),
        ("df2000", "ok", "[PRIVATE 32]"),
        ("0000", "der.unexpectedTag", "UNIVERSAL 0 is the encoding rules'"),
        ("", "der.truncated", "no identifier octets"),
        ("02", "der.truncated", "no length octets"),
        ("0281", "der.truncated", "the long form's octets are missing"),
        ("1f", "der.truncated", "the high tag number is missing"),
        ("3080020100 0000".replace(" ", ""), "der.indefiniteLength", "§10.1"),
        ("02ff", "der.reservedLength", "§8.1.3.5 c"),
        ("0281 0100".replace(" ", ""), "der.lengthNotMinimal", "§10.1: short form below 128"),
        ("04820080" + big.hex(), "der.lengthNotMinimal", "§10.1: a leading zero octet"),
        ("048180" + big.hex(), "ok", "the long form for 128"),
        ("020201", "der.lengthBeyondInput", "the contents end early"),
        ("02010000", "der.trailingData", "an octet after the element"),
        ("3003020100 00".replace(" ", ""), "der.trailingData", "an octet after the SEQUENCE"),
        (nest(32).hex(), "ok", "32 nested SEQUENCEs, maxDepth"),
        (nest(33).hex(), "der.depthExceeded", "33 nested SEQUENCEs"),
        (seq(*([NULL] * 4096)).hex(), "ok", "4096 components, maxElements"),
        (seq(*([NULL] * 4097)).hex(), "der.tooManyElements", "4097 components"),
        ("3003 0201".replace(" ", ""), "der.lengthBeyondInput", "an inner element runs over"),
        ("30030202ff", "der.lengthBeyondInput", "an inner element runs over"),
        ("3004020100 00".replace(" ", ""), "der.truncated", "a lone octet after the inner element"),
        ("30020100", "der.booleanLength", "an inner element is checked"),
    ]
    lines = []
    for h, result, why in cases:
        lines.append(f"# {why}")
        lines.append(f"der in={h or '-'} result={result}")
    write_suite("der.txt", "DER (X.690 2021 §8, §10, §11) decoding, round trip by re-encoding",
                ["hand-written in generate.py from X.690 (02/2021) and RFC 5280 §4.1.2.5"],
                lines, len(cases))


CHROMIUM_VERDICTS = {
    # file: (expected, why); webpki 0.22.0's verdict is in the header of the generated file.
    "ecdsa-prime256v1-sha512-spki-params-null.pem": ("algorithmParameters", "RFC 5480 §2.1.1: namedCurve"),
    "ecdsa-prime256v1-sha512-unused-bits-signature.pem": ("unsupportedAlgorithm", "ecdsa-with-SHA512 is outside the profile"),
    "ecdsa-prime256v1-sha512-using-ecdh-key.pem": ("unsupportedAlgorithm", "id-ecDH keys are outside the profile"),
    "ecdsa-prime256v1-sha512-using-ecmqv-key.pem": ("unsupportedAlgorithm", "id-ecMQV keys are outside the profile"),
    "ecdsa-prime256v1-sha512-using-rsa-algorithm.pem": ("algorithmMismatch", "an EC key with an RSA algorithm"),
    "ecdsa-prime256v1-sha512-wrong-signature-format.pem": ("unsupportedAlgorithm", "ecdsa-with-SHA512 is outside the profile"),
    "ecdsa-prime256v1-sha512.pem": ("unsupportedAlgorithm", "ecdsa-with-SHA512 is outside the profile"),
    "ecdsa-secp384r1-sha256-corrupted-data.pem": ("badSignature", "the data was changed"),
    "ecdsa-secp384r1-sha256.pem": ("ok", "P-384 with SHA-256"),
    "ecdsa-using-rsa-key.pem": ("rsaKeyPolicy", "the RSA key has 1024 bits"),
    "rsa-pkcs1-sha1-bad-key-der-length.pem": ("der.lengthBeyondInput", "the SPKI's length runs over"),
    "rsa-pkcs1-sha1-bad-key-der-null.pem": ("der.trailingData", "a NULL follows the SPKI"),
    "rsa-pkcs1-sha1-key-params-absent.pem": ("rsaAlgorithm.parameters", "RFC 4055 §1.2: rsaEncryption has NULL"),
    "rsa-pkcs1-sha1-using-pss-key-no-params.pem": ("rsaKeyPolicy", "the RSA key has 1024 bits"),
    "rsa-pkcs1-sha1-wrong-algorithm.pem": ("rsaKeyPolicy", "the RSA key has 1024 bits"),
    "rsa-pkcs1-sha1.pem": ("rsaKeyPolicy", "the RSA key has 1024 bits"),
    "rsa-pkcs1-sha256-key-encoded-ber.pem": ("der.lengthNotMinimal", "X.690 §10.1"),
    "rsa-pkcs1-sha256-spki-non-null-params.pem": ("der.integerEmpty", "the parameters are an empty INTEGER"),
    "rsa-pkcs1-sha256-using-ecdsa-algorithm.pem": ("rsaKeyPolicy", "the RSA key has 1024 bits"),
    "rsa-pkcs1-sha256-using-id-ea-rsa.pem": ("unsupportedAlgorithm", "id-ea-rsa keys are outside the profile"),
    "rsa-pkcs1-sha256.pem": ("rsaKeyPolicy", "the RSA key has 1024 bits"),
    "rsa-pss-sha1-salt20-using-pss-key-no-params.pem": ("rsaKeyPolicy", "the RSA key has 1024 bits"),
    "rsa-pss-sha1-salt20-using-pss-key-with-null-params.pem": ("rsaAlgorithm.parameters", "RFC 4055 §1.2: PSS key parameters are absent or RSASSA-PSS-params"),
    "rsa-pss-sha1-salt20.pem": ("rsaKeyPolicy", "the RSA key has 1024 bits"),
    "rsa-pss-sha1-wrong-salt.pem": ("rsaKeyPolicy", "the RSA key has 1024 bits"),
    "rsa-pss-sha256-mgf1-sha512-salt33.pem": ("rsaKeyPolicy", "the RSA key has 1024 bits"),
    "rsa-pss-sha256-salt10-using-pss-key-with-params.pem": ("rsaKeyPolicy", "the RSA key has 1024 bits"),
    "rsa-pss-sha256-salt10-using-pss-key-with-wrong-params.pem": ("rsaKeyPolicy", "the RSA key has 1024 bits"),
    "rsa-pss-sha256-salt10.pem": ("rsaKeyPolicy", "the RSA key has 1024 bits"),
    "rsa-using-ec-key.pem": ("algorithmMismatch", "an RSA algorithm with an EC key"),
    "rsa2048-pkcs1-sha512.pem": ("ok", "PKCS #1 v1.5 with SHA-512"),
    "ours/rsa-pss-sha256-salt32.pem": ("ok", "PSS with SHA-256"),
    "ours/rsa-pss-sha256-salt32-corrupted-data.pem": ("badSignature", "the data was changed"),
    "ours/rsa-pss-sha384-salt48.pem": ("ok", "PSS with SHA-384"),
    "ours/rsa-pss-sha384-salt48-corrupted-data.pem": ("badSignature", "the data was changed"),
    "ours/rsa-pss-sha512-salt64.pem": ("ok", "PSS with SHA-512"),
    "ours/rsa-pss-sha512-salt64-corrupted-data.pem": ("badSignature", "the data was changed"),
}


def chromium_suite():
    files = sorted(p for p in CHROMIUM.rglob("*.pem") if p.name not in ("pub.pem", "priv.pem"))
    names = [str(p.relative_to(CHROMIUM)) for p in files]
    assert sorted(names) == sorted(CHROMIUM_VERDICTS), set(names) ^ set(CHROMIUM_VERDICTS)
    lines, sources = [], []
    for p, n in zip(files, names):
        b = pem_blocks(p.read_text())
        expected, why = CHROMIUM_VERDICTS[n]
        sources.append(file_source(p))
        lines.append(f"# {n}: {why}")
        lines.append(f"sig spki={hx(b['PUBLIC KEY'])} alg={hx(b['ALGORITHM'])} "
                     f"data={hx(b['DATA'])} sig={hx(b['SIGNATURE'])} result={expected}")
    write_suite("chromium-signed-data.txt",
                "Chromium's verify_signed_data files as webpki 0.22.0 ships them; verdicts are "
                "the profile's (generate.py CHROMIUM_VERDICTS gives each reason)",
                sources, lines, len(files))


def webpki_suite():
    t = WEBPKI / "tests"
    rd = lambda p: (t / p).read_bytes()
    lines = [
        "# netflix: webpki 0.22.0 tests/integration.rs, at 1492441716 (2017-04-17T15:08:36Z)",
        f"server ee={hx(rd('netflix/ee.der'))} inter={hx(rd('netflix/inter.der'))} "
        f"anchors={hx(rd('netflix/ca.der'))} dns={b'www.netflix.com'.hex()} "
        f"time=20170417150836 result=ok",
        "# the same chain for a name the end entity doesn't carry",
        f"server ee={hx(rd('netflix/ee.der'))} inter={hx(rd('netflix/inter.der'))} "
        f"anchors={hx(rd('netflix/ca.der'))} dns={b'www.netflix.org'.hex()} "
        f"time=20170417150836 result=hostnameMismatch",
        "# the same chain after the end entity's notAfter (2018-11-02T23:59:59Z)",
        f"server ee={hx(rd('netflix/ee.der'))} inter={hx(rd('netflix/inter.der'))} "
        f"anchors={hx(rd('netflix/ca.der'))} dns={b'www.netflix.com'.hex()} "
        f"time=20181103000000 result=expired",
        "# ed25519: webpki 0.22.0 tests/integration.rs, at 1547363522; the end entity has no "
        "subjectAltName, so this is RFC 5280 §6.1 alone",
        f"path anchor={hx(rd('ed25519/ca.der'))} certs={hx(rd('ed25519/ee.der'))} "
        f"time=20190113071202 result=ok",
        "# serial number zero and a negative serial number parse as trust anchors",
        f"anchor in={hx(rd('misc/serial_zero.der'))} result=ok",
        f"anchor in={hx(rd('misc/serial_neg.der'))} result=ok",
    ]
    files = ["netflix/ee.der", "netflix/inter.der", "netflix/ca.der", "ed25519/ca.der",
             "ed25519/ee.der", "misc/serial_zero.der", "misc/serial_neg.der"]
    write_suite("webpki.txt", "webpki 0.22.0's integration certificates",
                [file_source(t / f) for f in files], lines, 6)


def root_certs():
    text = ROOT_CERTS.read_text()
    return [rust_bytes(m) for m in re.findall(r'CertificateDer::from_slice\(b"((?:[^"\\]|\\.)*)"\)', text)]


def subject_of(cert):
    tbs = children(read_tlv(cert)[1])[0]
    fields = children(read_tlv(tbs)[1])
    i = 1 if fields[0][0] == 0xA0 else 0
    return fields[i + 4]


def issuer_of(cert):
    tbs = children(read_tlv(cert)[1])[0]
    fields = children(read_tlv(tbs)[1])
    i = 1 if fields[0][0] == 0xA0 else 0
    return fields[i + 2]


def platform_suite():
    mock = PLATFORM / "verification_mock"
    real = PLATFORM / "verification_real_world"
    rd = lambda p: p.read_bytes()
    root1 = rd(mock / "root1.crt")
    int1 = rd(mock / "root1-int1.crt")
    ee = {n: rd(mock / f"root1-int1-ee_{n}.crt") for n in
          ["example.com-good", "127.0.0.1-good", "1-good", "example.com-wrong_eku",
           "127.0.0.1-wrong_eku", "1-wrong_eku", "example.com-revoked", "127.0.0.1-revoked",
           "1-revoked"]}
    mock_time = "20260909115210"  # 1_788_954_730, verification_mock/mod.rs
    v4, v6 = ipaddress.ip_address("127.0.0.1").packed, ipaddress.ip_address("::1").packed
    cases = [
        ("valid_no_stapling_dns", "example.com-good", [int1], f"dns={b'example.com'.hex()}", "ok"),
        ("valid_no_stapling_dns_trailing_label", "example.com-good", [int1],
         f"dns={b'example.com.'.hex()}", "ok"),
        ("valid_no_stapling_ipv4", "127.0.0.1-good", [int1], f"ip={v4.hex()}", "ok"),
        ("valid_no_stapling_ipv6", "1-good", [int1], f"ip={v6.hex()}", "ok"),
        ("revoked_dns (no OCSP: revocation is the caller's)", "example.com-revoked", [int1],
         f"dns={b'example.com'.hex()}", "ok"),
        ("revoked_ipv4 (no OCSP)", "127.0.0.1-revoked", [int1], f"ip={v4.hex()}", "ok"),
        ("revoked_ipv6 (no OCSP)", "1-revoked", [int1], f"ip={v6.hex()}", "ok"),
        ("ee_only_dns", "example.com-good", [], f"dns={b'example.com'.hex()}", "unknownIssuer"),
        ("ee_only_ipv4", "127.0.0.1-good", [], f"ip={v4.hex()}", "unknownIssuer"),
        ("ee_only_ipv6", "1-good", [], f"ip={v6.hex()}", "unknownIssuer"),
        ("domain_mismatch_dns", "example.com-good", [int1], f"dns={b'example.org'.hex()}",
         "hostnameMismatch"),
        ("domain_mismatch_ipv4", "127.0.0.1-good", [int1],
         f"ip={ipaddress.ip_address('198.168.0.1').packed.hex()}", "hostnameMismatch"),
        ("domain_mismatch_ipv6", "1-good", [int1],
         f"ip={ipaddress.ip_address('::ffff:c6a8:1').packed.hex()}", "hostnameMismatch"),
        ("wrong_eku_dns", "example.com-wrong_eku", [int1], f"dns={b'example.com'.hex()}",
         "serverAuthMissing"),
        ("wrong_eku_ipv4", "127.0.0.1-wrong_eku", [int1], f"ip={v4.hex()}", "serverAuthMissing"),
        ("wrong_eku_ipv6", "1-wrong_eku", [int1], f"ip={v6.hex()}", "serverAuthMissing"),
    ]
    lines = []
    for name, e, inter, ref, result in cases:
        lines.append(f"# verification_mock {name}")
        lines.append(f"server ee={hx(ee[e])} inter={hxl(inter)} anchors={hx(root1)} {ref} "
                     f"time={mock_time} result={result}")
    sources = [file_source(mock / "root1.crt"), file_source(mock / "root1-int1.crt")] + \
        [file_source(mock / f"root1-int1-ee_{n}.crt") for n in ee]
    # verification_real_world: the anchors are the webpki-root-certs roots each chain names.
    roots = root_certs()
    real_time = "20260812104253"  # 1_786_530_173, verification_real_world/mod.rs
    chains = {
        "aws": [rd(real / f"aws_amazon_com_valid_{i}.crt") for i in range(1, 5)],
        "letsencrypt": [rd(real / f"letsencrypt_org_valid_{i}.crt") for i in range(1, 5)],
    }
    for name, chain in chains.items():
        issuers = {issuer_of(c) for c in chain}
        anchors = [r for r in roots if subject_of(r) in issuers]
        assert anchors, name
        chains[name] = (chain, anchors)
    real_cases = [
        ("aws_amazon_com_valid", "aws", "aws.amazon.com", "ok"),
        ("_aws_amazon_com_valid", "aws", "www.aws.amazon.com", "ok"),
        ("unrelated_domain_invalid", "aws", "www.amazon.com", "hostnameMismatch"),
        ("unrelated_chain_not_valid_for_my_1password_com", "aws", "my.1password.com",
         "hostnameMismatch"),
        ("letsencrypt", "letsencrypt", "letsencrypt.org", "ok"),
    ]
    for name, c, host, result in real_cases:
        chain, anchors = chains[c]
        lines.append(f"# verification_real_world {name}")
        lines.append(f"server ee={hx(chain[0])} inter={hxl(chain[1:])} anchors={hxl(anchors)} "
                     f"dns={host.encode().hex()} time={real_time} result={result}")
    # Constraints the relying party applies to every anchor of the line (`applied=`), as Mozilla
    # limits the TUBITAK Kamu SM root to .tr; they hold beside any in the anchor certificate.
    applied = lambda **k: nc_value(**k).hex()
    tr = applied(permitted=[gn_dns(".tr")])
    applied_cases = [
        ("a .tr limit refuses example.com", ee["example.com-good"], [int1], [root1],
         f"dns={b'example.com'.hex()}", mock_time, tr, "nameNotPermitted"),
        ("a limit to example.com takes it", ee["example.com-good"], [int1], [root1],
         f"dns={b'example.com'.hex()}", mock_time, applied(permitted=[gn_dns("example.com")]),
         "ok"),
        ("an excluded example.com refuses it", ee["example.com-good"], [int1], [root1],
         f"dns={b'example.com'.hex()}", mock_time, applied(excluded=[gn_dns("example.com")]),
         "nameExcluded"),
        ("a DNS limit leaves an IP address name alone", ee["127.0.0.1-good"], [int1], [root1],
         f"ip={v4.hex()}", mock_time, tr, "ok"),
        ("a .tr limit refuses letsencrypt.org", chains["letsencrypt"][0][0],
         chains["letsencrypt"][0][1:], chains["letsencrypt"][1],
         f"dns={b'letsencrypt.org'.hex()}", real_time, tr, "nameNotPermitted"),
    ]
    for name, e, inter, anchors, ref, time, constraints, result in applied_cases:
        lines.append(f"# applied constraints: {name}")
        lines.append(f"server ee={hx(e)} inter={hxl(inter)} anchors={hxl(anchors)} {ref} "
                     f"applied={constraints} time={time} result={result}")
    sources += [file_source(p) for p in sorted(real.glob("*_valid_*.crt"))] + \
        [file_source(ROOT_CERTS)]
    write_suite("platform-verifier.txt",
                "rustls-platform-verifier 0.7.1's mock and real-world chains (anchors of the "
                "real-world chains from webpki-root-certs 1.0.12)", sources, lines,
                len(cases) + len(real_cases) + len(applied_cases))


# Where the profile and rustls-webpki 0.103.17 differ on a name, and why.
NAME_DIVERGENCES = {}


def names_suite():
    dns = (RUSTLS_NAMES / "dns_name.rs").read_text()
    ip = (RUSTLS_NAMES / "ip_address.rs").read_text()
    verdict = lambda r: {"Ok(true)": "true", "Ok(false)": "false"}.get(r, "malformed")
    lines = []
    tables = [("PRESENTED_MATCHES_REFERENCE", None), ("PRESENTED_MATCHES_CONSTRAINT", "permitted"),
              ("WILDCARD_CONSTRAINT_CONTAINMENT", "permitted"),
              ("WILDCARD_EXCLUDED_INTERSECTION", "excluded")]
    count = 0
    for table, role in tables:
        rows = rust_table(dns, table)
        assert rows, table
        lines.append(f"# dns_name.rs {table}")
        for (a, b), r in rows:
            expected = verdict(r)
            key = (table, a, b)
            if key in NAME_DIVERGENCES:
                expected, why = NAME_DIVERGENCES[key]
                lines.append(f"# rustls-webpki: {r}; the profile: {why}")
            if role is None:
                lines.append(f"dnsref presented={hx(a)} reference={hx(b)} result={expected}")
            else:
                lines.append(f"dnsconstraint role={role} name={hx(a)} base={hx(b)} result={expected}")
            count += 1
    rows = rust_table(ip, "PRESENTED_MATCHES_CONSTRAINT")
    lines.append("# ip_address.rs PRESENTED_MATCHES_CONSTRAINT")
    for (p, a, m), r in rows:
        p, a, m = (ipaddress.ip_address(x.decode()).packed for x in (p, a, m))
        lines.append(f"ipconstraint addr={hx(p)} base={hx(a + m)} result={verdict(r)}")
        count += 1
    write_suite("rustls-names.txt", "rustls-webpki 0.103.17's DNS and IP name tables",
                [file_source(RUSTLS_NAMES / "dns_name.rs"),
                 file_source(RUSTLS_NAMES / "ip_address.rs")], lines, count)


def rfc9881_suite():
    src = SOURCES / "rfc9881-appendix-c.txt"
    text = src.read_text()
    blocks = re.findall(r"-----BEGIN (PUBLIC KEY|CERTIFICATE)-----\n(.*?)-----END \1-----",
                        text, re.S)
    keys = [base64.b64decode("".join(b.split())) for k, b in blocks if k == "PUBLIC KEY"]
    certs = [base64.b64decode("".join(b.split())) for k, b in blocks if k == "CERTIFICATE"]
    assert len(keys) == 3 and len(certs) == 3
    lines = ["# RFC 9881 C.2 example public keys: ML-DSA-44, ML-DSA-65, ML-DSA-87"]
    lines += [f"spki in={hx(k)} result=ok" for k in keys]
    lines.append("# the same keys with NULL parameters (§2: the parameters MUST be absent)")
    for k in keys:
        alg, bits = children(read_tlv(k)[1])
        o = children(read_tlv(alg)[1])[0]
        lines.append(f"spki in={hx(seq(seq(o, NULL), bits))} result=algorithmParameters")
    lines.append("# the same keys one octet short")
    for k in keys:
        alg, bits = children(read_tlv(k)[1])
        lines.append(f"spki in={hx(seq(alg, bit_string(read_tlv(bits)[1][1:-1])))} "
                     f"result=publicKeyEncoding")
    lines.append("# RFC 9881 C.3 example certificates, self-signed")
    lines += [f"selfsigned in={hx(c)} result=ok" for c in certs]
    lines.append("# the same certificates with one signature octet changed")
    for c in certs:
        tbs, alg, sig = children(read_tlv(c)[1])
        s = bytearray(read_tlv(sig)[1][1:])
        s[10] ^= 1
        lines.append(f"selfsigned in={hx(seq(tbs, alg, bit_string(bytes(s))))} result=badSignature")
    ml = REGISTRY / "ml-dsa-0.1.2/tests/examples"
    lines.append("# ml-dsa 0.1.2's copies of the C.2 keys")
    for n in ("ML-DSA-44.pub", "ML-DSA-65.pub", "ML-DSA-87.pub"):
        lines.append(f"spki in={hx(pem_blocks((ml / n).read_text())['PUBLIC KEY'])} result=ok")
    write_suite("rfc9881.txt", "RFC 9881 Appendix C's ML-DSA keys and certificates",
                [f"sources/rfc9881-appendix-c.txt sha256={sha256_hex(src.read_bytes())}"] +
                [file_source(ml / n) for n in ("ML-DSA-44.pub", "ML-DSA-65.pub", "ML-DSA-87.pub")],
                lines, 18)


PKITS_SECTIONS = ("4.1.", "4.2.", "4.3.", "4.5.", "4.6.", "4.7.", "4.13.", "4.16.")
PKITS_DOC = ("https://csrc.nist.gov/CSRC/media/Projects/PKI-Testing/documents/PKITS.pdf "
             "sha256=506913f4b727704ee1b52b17aa472dc6fbcf01e41e7ad88ba505f29c1a74d9ea")
# Tests of the chosen sections that the profile can't run, with the reason.
PKITS_EXCLUDED = {
    "4.1.4 Valid DSA Signatures Test4": "DSA is outside the profile's algorithms",
    "4.1.5 Valid DSA Parameter Inheritance Test5": "DSA is outside the profile's algorithms",
    "4.1.6 Invalid DSA Signature Test6": "DSA is outside the profile's algorithms",
    "4.5.2 Invalid Basic Self-Issued Old With New Test2": "tests CRL processing: PKITS's only "
        "reason is the end entity's revocation",
    "4.5.5 Invalid Basic Self-Issued New With Old Test5": "tests CRL processing: PKITS's only "
        "reason is the end entity's revocation",
    "4.5.6 Valid Basic Self-Issued CRL Signing Key Test6": "tests CRL processing",
    "4.5.7 Invalid Basic Self-Issued CRL Signing Key Test7": "tests CRL processing",
    "4.5.8 Invalid Basic Self-Issued CRL Signing Key Test8": "tests CRL processing",
    "4.7.4 Invalid keyUsage Critical cRLSign False Test4": "tests CRL processing",
    "4.7.5 Invalid keyUsage Not Critical cRLSign False Test5": "tests CRL processing",
}
for _n in (21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36, 37):
    PKITS_EXCLUDED[_n] = "rfc822Name and URI constraints are outside the profile, which refuses " \
        "a name of a form it doesn't process under a constraint of that form"


# Go's CertPath lists every object a test uses, CRL signers included. PKITS 4.5.4 says its end
# entity is signed with the CA's old key, so its certification path skips the self-issued
# certificate, which only validates the CRL.
PKITS_PATHS = {
    "4.5.4 Valid Basic Self-Issued New With Old Test4": [
        "TrustAnchorRootCertificate.crt", "BasicSelfIssuedOldKeyCACert.crt",
        "ValidBasicSelfIssuedNewWithOldTest4EE.crt"],
}
# The refusal each invalid test's PKITS "Expected Result" names. The 4.13 tests give no reason,
# so they expect any refusal.
PKITS_REFUSALS = {
    "4.1.2": "badSignature", "4.1.3": "badSignature",
    "4.2.1": "notYetValid", "4.2.2": "notYetValid",
    "4.2.5": "expired", "4.2.6": "expired", "4.2.7": "expired",
    "4.3.1": "issuerMismatch", "4.3.2": "issuerMismatch",
    "4.6.1": "notCa", "4.6.2": "notCa", "4.6.3": "notCa",
    "4.6.5": "pathLenExceeded", "4.6.6": "pathLenExceeded", "4.6.9": "pathLenExceeded",
    "4.6.10": "pathLenExceeded", "4.6.11": "pathLenExceeded", "4.6.12": "pathLenExceeded",
    "4.6.16": "pathLenExceeded",
    "4.7.1": "keyCertSignMissing", "4.7.2": "keyCertSignMissing",
    "4.16.2": "unknownCriticalExtension",
}


def pkits_suite():
    vectors = json.loads((GO_PKITS / "vectors.json").read_text())
    lines, sources = [], [file_source(GO_PKITS / "vectors.json"), PKITS_DOC]
    count = 0
    for v in vectors:
        n = v["Name"]
        if not n.startswith(PKITS_SECTIONS):
            continue
        num = n.split()[0]
        reason = PKITS_EXCLUDED.get(n)
        if num.startswith("4.13."):
            reason = reason or PKITS_EXCLUDED.get(int(num.split(".")[2]))
        if reason:
            lines.append(f"# excluded {n}: {reason}")
            continue
        assert v["InitialPolicySet"] == ["anyPolicy"] and not v["InitialExplicitPolicy"]
        path = PKITS_PATHS.get(n, v["CertPath"])
        certs = [(GO_PKITS / "certs" / c).read_bytes() for c in path]
        assert v["ShouldValidate"] or num in PKITS_REFUSALS or num.startswith("4.13."), n
        result = "ok" if v["ShouldValidate"] else PKITS_REFUSALS.get(num, "refuse")
        lines.append(f"# {n}" + (" (PKITS's certification path)" if n in PKITS_PATHS else ""))
        lines.append(f"path anchor={hx(certs[0])} certs={hxl(certs[1:])} time={TIME} "
                     f"result={result}")
        count += 1
    write_suite("pkits.txt", "NIST PKITS (Go 1.27.4's copy and verdicts, reasons and paths from "
                "the PKITS document), sections "
                + ", ".join(s.rstrip(".") for s in PKITS_SECTIONS), sources, lines, count)


# ---------------------------------------------------------------------------------------------
# Merkle Tree Certificates: trees, proofs and certificates (draft-ietf-plants-merkle-tree-certs-09)

def bit_ceil(n):
    return 1 if n <= 1 else 1 << (n - 1).bit_length()


def valid_subtree(start, end):
    return start <= end and start % bit_ceil(end - start) == 0


def mth(leaves, a, b, memo):
    """RFC 9162 §2.1.1 over the leaf hashes `leaves`."""
    if (a, b) not in memo:
        if b == a:
            memo[(a, b)] = hashlib.sha256(b"").digest()
        elif b == a + 1:
            memo[(a, b)] = leaves[a]
        else:
            k = 1 << ((b - a - 1).bit_length() - 1)
            memo[(a, b)] = hashlib.sha256(b"\x01" + mth(leaves, a, a + k, memo) +
                                          mth(leaves, a + k, b, memo)).digest()
    return memo[(a, b)]


def inclusion_path(leaves, m, a, b, memo):
    """RFC 9162 §2.1.3.1 PATH(m, D[a:b])."""
    if b - a <= 1:
        return []
    k = 1 << ((b - a - 1).bit_length() - 1)
    if m < a + k:
        return inclusion_path(leaves, m, a, a + k, memo) + [mth(leaves, a + k, b, memo)]
    return inclusion_path(leaves, m, a + k, b, memo) + [mth(leaves, a, a + k, memo)]


def covering_subtrees(start, end):
    """§4.5.1's find_subtrees."""
    if end - start <= 1:
        return (start, end), (end, end)
    last = end - 1
    split = (start ^ last).bit_length() - 1
    mask = (1 << split) - 1
    mid = last & ~mask
    left_split = (~start & mask).bit_length()
    left_start = start & ~((1 << left_split) - 1)
    return (left_start, mid), (mid, end)


C1_DIGESTS = {
    "hashes": "b82806ad4265bb151c1119c0f4db437bb4d1a1f887b3a7fba1cd4ebf552e3e81",
    "inclusion": "ac2a8f989e44d99e399db448050ff5f19757df53cfb716aa81015d3955d8163f",
    "consistency": "10fa99b37bf9bf9ffa26b412fbd98bd75363256d0b75d61bc4538b9c9c5a0a74",
    "covering": "7fd9c8b926e9d2b5cf831560e8ce295a5ef97ad5c5ede4ea0dea28a8c8fc8bb0",
}


def check_python_merkle():
    """The generator's own tree code against Appendix C.1.1, C.1.2 and C.1.4, so the MTC
    certificates it builds rest on checked proofs."""
    leaves = [hashlib.sha256(b"\x00" + bytes([i])).digest() for i in range(131)]
    memo = {}
    h1, h2, h4 = hashlib.sha256(), hashlib.sha256(), hashlib.sha256()
    for end in range(131):
        for start in range(end + 1):
            (ls, le), (rs, re_) = covering_subtrees(start, end)
            h4.update(f"[{ls}, {le}) [{rs}, {re_})\n".encode())
            if valid_subtree(start, end):
                h1.update(f"[{start}, {end}) {mth(leaves, start, end, memo).hex()}\n".encode())
                for index in range(start, end):
                    line = f"{index} [{start}, {end})"
                    for p in inclusion_path(leaves, index, start, end, memo):
                        line += f" {p.hex()}"
                    h2.update(f"{line}\n".encode())
    assert h1.hexdigest() == C1_DIGESTS["hashes"]
    assert h2.hexdigest() == C1_DIGESTS["inclusion"]
    assert h4.hexdigest() == C1_DIGESTS["covering"]


def merkle_suite():
    check_python_merkle()
    lines = ["# Appendix C.1: accumulated vectors over trees of up to 130 entries"]
    for which in ("hashes", "inclusion", "consistency", "covering"):
        lines.append(f"mtcaccumulated which={which} max=130 digest={C1_DIGESTS[which]}")
    lines.append("# Appendix C.2.1: subtree validity at large sizes")
    valid = [(0, 2**47 + 1), (0, 2**48 - 1), (0, 2**62 + 1), (0, 2**63 - 1), (0, 2**63 + 1),
             (0, 2**64 - 1)]
    invalid = [(2**46, 2**47 + 1), (2**46, 2**48 - 1), (2**61, 2**62 + 1), (2**61, 2**63 - 1),
               (2**62, 2**63 + 1), (2**62, 2**64 - 1)]
    lines += [f"mtcvalid start={s} end={e} result=true" for s, e in valid]
    lines += [f"mtcvalid start={s} end={e} result=false" for s, e in invalid]
    lines.append("# Appendix C.2.4: covering subtrees at large sizes")
    for (s, e), (l, r) in [((0x0, 0x800000000000), ((0x0, 0x400000000000),
                                                    (0x400000000000, 0x800000000000))),
                           ((0x500000000000, 0xd00000000000), ((0x400000000000, 0x800000000000),
                                                               (0x800000000000, 0xd00000000000))),
                           ((0x7fffffffffff, 0x800000000001), ((0x7fffffffffff, 0x800000000000),
                                                               (0x800000000000, 0x800000000001)))]:
        assert covering_subtrees(s, e) == (l, r)
        lines.append(f"mtccover start={s} end={e} left={l[0]}:{l[1]} right={r[0]}:{r[1]}")
    write_suite("mtc-merkle.txt", "draft-ietf-plants-merkle-tree-certs-09 Appendix C",
                ["draft-ietf-plants-merkle-tree-certs-09 Appendix C (digests and C.2 values "
                 "transcribed into generate.py)"], lines, 4 + 12 + 3)


# ---------------------------------------------------------------------------------------------
# Generated certificates: decoding rejections

def generated_certs_suite():
    k = key("p256")
    issuer = dn(("CN", "Gen Issuer"))
    subject = dn(("O", "Example"), ("CN", "www.example.com"))
    alg = ALGS["ecdsa-sha256"]["der"]
    good_exts = leaf_exts(k, k, [gn_dns("www.example.com")])

    def build(exts=None, version=2, after_spki=None, subject_name=subject, issuer_name=issuer,
              serial=None, nb=NB, na=NA, outer_alg=None, spki=None, sig_alg=alg):
        serial_el = serial if serial is not None else integer(4242)
        fields = []
        if version is not None:
            fields.append(ctx(0, integer(version), True))
        fields += [serial_el, sig_alg, issuer_name, seq(nb, na), subject_name, spki or k.spki]
        if after_spki is not None:
            fields.append(after_spki)
        elif exts:
            fields.append(ctx(3, seq(*exts), True))
        tbs = seq(*fields)
        return certificate(tbs, outer_alg or sig_alg, k.sign("ecdsa-sha256", tbs))

    def with_ext(e):
        return build(good_exts + [e])

    cases = [
        ("a well-formed end-entity certificate", build(good_exts), "ok"),
        ("version 2 with a subjectUniqueID", build(version=1, after_spki=ctx(2, b"\x00\x01")), "ok"),
        ("version 1 without extensions", build(version=None), "ok"),
        ("an explicit version 1 (X.690 §11.5)", build(version=0), "der.explicitDefault"),
        ("version 4", build(good_exts, version=3), "version"),
        ("extensions in a version 1 certificate", build(good_exts, version=None), "version"),
        ("extensions in a version 2 certificate", build(good_exts, version=1), "version"),
        ("a uniqueID in a version 1 certificate", build(version=None, after_spki=ctx(1, b"\x00\x01")),
         "version"),
        ("signatureAlgorithm differs from signature (RFC 5280 §4.1.1.2)",
         build(good_exts, outer_alg=ALGS["ecdsa-sha384"]["der"]), "signatureAlgorithmMismatch"),
        ("critical FALSE written out", with_ext(seq(oid("1.2.3.4"), b"\x01\x01\x00", octet_string(NULL))),
         "der.explicitDefault"),
        ("a duplicate extension", with_ext(eku(SERVER_AUTH)), "duplicateExtension"),
        ("an empty extension list", build(after_spki=ctx(3, seq(), True)), "emptyList"),
        ("an unknown critical extension decodes",
         with_ext(ext("1.2.3.4", NULL, critical=True)), "ok"),
        ("an unknown non-critical extension's value isn't read",
         with_ext(ext("1.2.3.4", b"\xff\xff")), "ok"),
        ("basicConstraints cA FALSE written out",
         build(good_exts + [ext("2.5.29.19", seq(b"\x01\x01\x00"))]), "der.explicitDefault"),
        ("basicConstraints with a negative pathLenConstraint",
         build(good_exts + [ext("2.5.29.19", seq(TRUE, integer(-1)))]), "pathLenNegative"),
        ("keyUsage with no bits", build([ext("2.5.29.15", bit_string(b""))] + good_exts[1:]),
         "keyUsageEmpty"),
        ("keyUsage with a trailing zero bit (X.690 §11.2.2)",
         build([ext("2.5.29.15", bit_string(b"\x80"))] + good_exts[1:]), "der.namedBitsTrailingZero"),
        ("keyUsage of all zero bits", build([ext("2.5.29.15", bit_string(b"\x00", 7))] + good_exts[1:]),
         "der.namedBitsTrailingZero"),
        ("an empty extKeyUsage", build([good_exts[0], ext("2.5.29.37", seq())] + good_exts[2:]),
         "emptyList"),
        ("an empty subjectAltName", build(good_exts[:2] + [ext("2.5.29.17", seq())] + good_exts[3:]),
         "emptyList"),
        ("an iPAddress of 5 octets", build(good_exts[:2] + [san(ctx(7, b"\x01" * 5))] + good_exts[3:]),
         "ipAddressLength"),
        ("a dNSName outside IA5String", build(good_exts[:2] + [san(ctx(2, b"\xff.example"))] + good_exts[3:]),
         "ia5String"),
        ("a GeneralName tag [9]", build(good_exts[:2] + [san(ctx(9, b"x"))] + good_exts[3:]),
         "der.unexpectedTag"),
        ("a SAN of every form", build(good_exts[:2] + [san(
            ctx(0, oid("1.2.3") + ctx(0, utf8("x"), True), True), gn_email("a@example.com"),
            gn_dns("example.com"), ctx(4, dn(("CN", "x")), True), gn_uri("https://example.com/"),
            gn_ip("192.0.2.1"), gn_ip("2001:db8::1"), ctx(8, oid_contents("1.2.3")))] + good_exts[3:]),
         "ok"),
        ("subjectAltName with trailing octets in the extnValue",
         build(good_exts[:2] + [ext("2.5.29.17", seq(gn_dns("example.com")) + b"\x00")] + good_exts[3:]),
         "der.trailingData"),
        ("nameConstraints with minimum 0 written out",
         with_ext(ext("2.5.29.30", seq(ctx(0, seq(gn_dns("example.com"), ctx(0, b"\x00")), True)), True)),
         "der.explicitDefault"),
        ("nameConstraints with minimum 1",
         with_ext(ext("2.5.29.30", seq(ctx(0, seq(gn_dns("example.com"), ctx(0, b"\x01")), True)), True)),
         "nameConstraintsMinMax"),
        ("nameConstraints with a maximum",
         with_ext(ext("2.5.29.30", seq(ctx(0, seq(gn_dns("example.com"), ctx(1, b"\x02")), True)), True)),
         "nameConstraintsMinMax"),
        ("nameConstraints with neither subtree list", with_ext(ext("2.5.29.30", seq(), True)),
         "nameConstraintsEmpty"),
        ("nameConstraints with an empty permitted list",
         with_ext(ext("2.5.29.30", seq(ctx(0, b"", True)), True)), "emptyList"),
        ("an iPAddress constraint with a non-prefix mask",
         with_ext(ext("2.5.29.30", seq(ctx(0, seq(ctx(7, bytes([10, 0, 0, 0, 255, 0, 255, 0]))), True)), True)),
         "ipMask"),
        ("an iPAddress constraint of 10 octets",
         with_ext(ext("2.5.29.30", seq(ctx(0, seq(ctx(7, bytes(10))), True)), True)), "ipAddressLength"),
        ("an empty RDN", build(good_exts, subject_name=seq(tlv(0x31, b""))), "emptyRdn"),
        ("a multi-valued RDN out of order",
         build(good_exts, subject_name=seq(tlv(0x31, seq(oid(ATTR["O"]), utf8("b")) + seq(oid(ATTR["CN"]), utf8("a"))))),
         "der.setOfUnsorted"),
        ("a multi-valued RDN in order",
         build(good_exts, subject_name=seq(set_of(seq(oid(ATTR["O"]), utf8("b")), seq(oid(ATTR["CN"]), utf8("a"))))),
         "ok"),
        ("an empty subject Name", build(good_exts, subject_name=seq()), "ok"),
        ("a PrintableString with '@'", build(good_exts, subject_name=dn(("CN", [printable("a@b")][0]))),
         "der.stringCharacter"),
        ("an attribute value that isn't UTF-8", build(good_exts, subject_name=dn(("CN", tlv(0x0C, b"\xc3")))),
         "der.utf8Invalid"),
        ("a TeletexString and a BMPString", build(good_exts, subject_name=dn(
            ("CN", tlv(0x14, b"caf\xe9")), ("OU", tlv(0x1E, "x".encode("utf-16-be"))))), "ok"),
        ("UTCTime without seconds", build(good_exts, nb=utc_time("2601010000Z")), "der.timeFormat"),
        ("UTCTime in month 13", build(good_exts, na=utc_time("271331235959Z")), "der.timeRange"),
        ("GeneralizedTime before 2050 is read", build(good_exts, nb=gen_time("20260101000000Z")), "ok"),
        ("a serial number with a leading zero octet", build(good_exts, serial=tlv(0x02, b"\x00\x01")),
         "der.integerNotMinimal"),
        ("a 21-octet serial number", build(good_exts, serial=integer(1 << 160)), "ok"),
        ("a non-minimal OID in an extension", with_ext(seq(tlv(0x06, b"\x80\x01"), octet_string(NULL))),
         "der.oidNotMinimal"),
        ("an AlgorithmIdentifier with two parameters",
         build(good_exts, sig_alg=seq(oid("1.2.840.10045.4.3.2"), NULL, NULL)), "der.trailingData"),
        ("SPKI parameters that aren't DER",
         build(good_exts, spki=seq(seq(oid("1.2.840.10045.2.1"), b"\x05\x01\x00"), bit_string(b"\x04" + bytes(64)))),
         "der.nullNotEmpty"),
        ("an element after the extensions",
         build(after_spki=ctx(3, seq(*good_exts), True) + NULL), "der.trailingData"),
        ("subject before issuer (names swapped with validity)",
         certificate(seq(ctx(0, integer(2), True), integer(1), alg, seq(NB, NA), issuer, subject, k.spki),
                     alg, b"\x00"), "der.unexpectedTag"),
    ]
    good = build(good_exts)
    cases += [
        ("an octet after the certificate", good + b"\x00", "der.trailingData"),
        ("the certificate's length in a non-minimal long form",
         b"\x30\x83" + len(read_tlv(good)[1]).to_bytes(3, "big") + read_tlv(good)[1], "der.lengthNotMinimal"),
        ("the certificate in the indefinite form", b"\x30\x80" + read_tlv(good)[1] + b"\x00\x00",
         "der.indefiniteLength"),
        ("a truncated certificate", good[:-1], "der.lengthBeyondInput"),
    ]
    lines = []
    for why, der, result in cases:
        lines.append(f"# {why}")
        lines.append(f"cert in={hx(der)} result={result}")
    # Subject public keys.
    spkis = [
        ("P-256", key("p256").spki, "ok"),
        ("P-384", key("p384").spki, "ok"),
        ("P-521 is outside the profile", key("p521").spki, "unsupportedAlgorithm"),
        ("Ed25519", key("ed25519").spki, "ok"),
        ("X25519 is a key agreement key", key("x25519").spki, "unsupportedAlgorithm"),
        ("RSA 2048", key("rsa2048").spki, "ok"),
        ("RSA 3072", key("rsa3072").spki, "ok"),
        ("RSA 1024 is below the key policy", key("rsa1024").spki, "rsaKeyPolicy"),
        ("an id-RSASSA-PSS key without parameters", key("rsapss2048").spki, "ok"),
        ("ML-DSA-44", key("mldsa44").spki, "ok"),
        ("ML-DSA-65", key("mldsa65").spki, "ok"),
        ("ML-DSA-87", key("mldsa87").spki, "ok"),
    ]
    p = key("p256")
    point = p.key_bits
    compressed = bytes([2 + (point[-1] & 1)]) + point[1:33]
    ec = lambda params, bits: seq(seq(oid("1.2.840.10045.2.1"), *params), bit_string(bits))
    spkis += [
        ("a compressed P-256 point (RFC 5480 §2.2)", ec([oid("1.2.840.10045.3.1.7")], compressed),
         "publicKeyEncoding"),
        ("an EC key without parameters", ec([], point), "algorithmParameters"),
        ("an EC key with NULL parameters", ec([NULL], point), "algorithmParameters"),
        ("an EC key with specifiedCurve parameters", ec([seq(integer(1))], point), "algorithmParameters"),
        ("a P-256 point one octet short", ec([oid("1.2.840.10045.3.1.7")], point[:-1]), "publicKeyEncoding"),
        ("a P-256 key with unused bits", seq(seq(oid("1.2.840.10045.2.1"), oid("1.2.840.10045.3.1.7")),
                                            bit_string(point[:-1] + bytes([point[-1] & 0xFE]), 1)),
         "publicKeyEncoding"),
        ("an Ed25519 key with NULL parameters", seq(seq(oid("1.3.101.112"), NULL),
                                                    bit_string(key("ed25519").key_bits)), "algorithmParameters"),
        ("an Ed25519 key of 31 octets", seq(seq(oid("1.3.101.112")), bit_string(key("ed25519").key_bits[:31])),
         "publicKeyEncoding"),
        ("rsaEncryption without NULL", seq(seq(oid("1.2.840.113549.1.1.1")),
                                           bit_string(key("rsa2048").key_bits)), "rsaAlgorithm.parameters"),
        ("an RSAPublicKey of one NULL, then a NULL: the first refusal in octet order",
         seq(seq(oid("1.2.840.113549.1.1.1"), NULL), bit_string(seq(NULL) + NULL)), "der.unexpectedTag"),
        ("a HashAlgorithm of one NULL, then a NULL, in RSASSA-PSS parameters",
         seq(seq(oid("1.2.840.113549.1.1.10"), seq(ctx(0, seq(NULL) + NULL, True))), bit_string(b"")),
         "der.unexpectedTag"),
        ("a MaskGenAlgorithm of one NULL, then a NULL, in RSASSA-PSS parameters",
         seq(seq(oid("1.2.840.113549.1.1.10"), seq(ctx(1, seq(NULL) + NULL, True))), bit_string(b"")),
         "der.unexpectedTag"),
    ]
    # One key restriction for each refusal of RSASSA-PSS-params (RFC 4055 §3.1, RFC 8017 A.2.3).
    sha256 = ctx(0, hash_alg("sha256"), True)
    mgf1 = ctx(1, seq(oid("1.2.840.113549.1.1.8"), hash_alg("sha256")), True)
    salt = ctx(2, integer(32), True)
    pss_params = [
        ("a hash outside OAEP-PSSDigestAlgorithms", [ctx(0, seq(oid("1.2.3.4")), True)], "hashUnknown"),
        ("SHA-256 with INTEGER parameters", [ctx(0, seq(oid("2.16.840.1.101.3.4.2.1"), integer(0)), True)],
         "hashParameters"),
        ("a mask generation function other than id-mgf1", [sha256, ctx(1, seq(oid("1.2.3.4")), True)],
         "maskGenUnknown"),
        ("id-mgf1 without its HashAlgorithm", [sha256, ctx(1, seq(oid("1.2.840.113549.1.1.8")), True)],
         "maskGenParameters"),
        ("a saltLength of -1", [sha256, mgf1, ctx(2, integer(-1), True)], "saltLengthNegative"),
        ("a trailerField of 2", [sha256, mgf1, salt, ctx(3, integer(2), True)], "trailerField"),
    ]
    for why, fields, result in pss_params:
        spkis.append((f"an id-RSASSA-PSS key restricted to {why}",
                      seq(seq(oid("1.2.840.113549.1.1.10"), seq(*fields)), bit_string(b"")),
                      f"rsaAlgorithm.pss.{result}"))
    for why, der, result in spkis:
        lines.append(f"# {why}")
        lines.append(f"spki in={hx(der)} result={result}")
    write_suite("generated-certs.txt", "certificate and SubjectPublicKeyInfo decoding, generated",
                [f"generate.py with {openssl('version').decode().strip()}"], lines, len(cases) + len(spkis))


# ---------------------------------------------------------------------------------------------
# Generated signatures and chains

def generated_sigs():
    """`sig` lines: each algorithm's signature, a changed message, and the dispatch refusals."""
    msg = b"the profile signs this message"
    out = []
    pairs = [("p256", "ecdsa-sha256", "ok"), ("p256", "ecdsa-sha384", "ok"),
             ("p384", "ecdsa-sha384", "ok"), ("p384", "ecdsa-sha256", "ok"),
             ("ed25519", "ed25519", "ok"), ("rsa2048", "rsa-sha256", "ok"),
             ("rsa2048", "rsa-sha384", "ok"), ("rsa2048", "rsa-sha512", "ok"),
             ("rsa2048", "rsa-sha256-absent", "ok"), ("rsa2048", "pss-sha256", "ok"),
             ("rsa2048", "pss-sha384", "ok"), ("rsa2048", "pss-sha512", "ok"),
             ("rsa2048", "pss-sha256-absent", "ok"), ("rsapss2048", "pss-sha256", "ok"),
             ("mldsa44", "mldsa44", "ok"), ("mldsa65", "mldsa65", "ok"), ("mldsa87", "mldsa87", "ok")]
    for k, a, result in pairs:
        s = key(k).sign(a, msg)
        out.append((f"{k} {a}", key(k).spki, ALGS[a]["der"], msg, bit_string(s), result))
        out.append((f"{k} {a} on another message", key(k).spki, ALGS[a]["der"], msg + b"!",
                    bit_string(s), "badSignature"))
    s = key("p256").sign("ecdsa-sha256", msg)
    out += [
        ("ecdsa-with-SHA512 is outside the profile", key("p256").spki, ALGS["ecdsa-sha512"]["der"], msg,
         bit_string(key("p256").sign("ecdsa-sha512", msg)), "unsupportedAlgorithm"),
        ("sha1WithRSAEncryption is outside the profile", key("rsa2048").spki, ALGS["rsa-sha1"]["der"], msg,
         bit_string(key("rsa2048").sign("rsa-sha1", msg)), "unsupportedAlgorithm"),
        ("ecdsa-with-SHA256 with NULL parameters (RFC 5758 §3.2)", key("p256").spki,
         seq(oid("1.2.840.10045.4.3.2"), NULL), msg, bit_string(s), "algorithmParameters"),
        ("an ECDSA signature with unused bits", key("p256").spki, ALGS["ecdsa-sha256"]["der"], msg,
         bit_string(s[:-1] + bytes([s[-1] & 0xFE]), 1), "badSignature"),
        ("an ECDSA signature that isn't an Ecdsa-Sig-Value", key("p256").spki,
         ALGS["ecdsa-sha256"]["der"], msg, bit_string(s + b"\x00"), "badSignature"),
        ("an Ed25519 key with an ECDSA algorithm", key("ed25519").spki, ALGS["ecdsa-sha256"]["der"],
         msg, bit_string(s), "algorithmMismatch"),
        ("an ML-DSA-44 key with ML-DSA-65", key("mldsa44").spki, ALGS["mldsa65"]["der"], msg,
         bit_string(key("mldsa65").sign("mldsa65", msg)), "algorithmMismatch"),
        ("an id-RSASSA-PSS key with PKCS #1 v1.5 (RFC 4055 §1.2)", key("rsapss2048").spki,
         ALGS["rsa-sha256"]["der"], msg, bit_string(b"\x00" * 256), "rsaUse.pssKeyOnly"),
        ("PSS with saltLength 20 written out (X.690 §11.5)", key("rsa2048").spki,
         ALGS["pss-sha256-salt20"]["der"], msg, bit_string(key("rsa2048").sign("pss-sha256-salt20", msg)),
         "der.explicitDefault"),
        ("PSS with a salt shorter than the hash", key("rsa2048").spki,
         pss_alg("sha256", "sha256", 16), msg, bit_string(b"\x00" * 256), "unsupportedAlgorithm"),
        ("PSS with MGF1 over another hash", key("rsa2048").spki,
         pss_alg("sha256", "sha512", 32), msg, bit_string(b"\x00" * 256), "unsupportedAlgorithm"),
        ("PSS with SHA-1 (the defaults)", key("rsa2048").spki,
         seq(oid("1.2.840.113549.1.1.10"), seq()), msg, bit_string(b"\x00" * 256), "unsupportedAlgorithm"),
        ("PSS without parameters (RFC 4055 §3.1)", key("rsa2048").spki,
         seq(oid("1.2.840.113549.1.1.10")), msg, bit_string(b"\x00" * 256), "rsaAlgorithm.parameters"),
        ("an unknown algorithm", key("p256").spki, seq(oid("1.2.3.4")), msg, bit_string(s),
         "unsupportedAlgorithm"),
    ]
    return out


class Chain:
    """A root, intermediates and an end entity, built in order."""

    def __init__(self, alg="ecdsa-sha256", root_key="p256", name="Root"):
        self.k = key(root_key)
        self.name, self.cert = root(name, self.k, alg)
        self.alg = alg


def generated_chains_suite():
    lines = []
    cases = []  # (why, anchors, ee, inter, ref, time, result, divergence)

    def case(why, anchors, ee, inter, ref, result, time=TIME, divergence=None):
        cases.append((why, anchors, ee, inter, ref, time, result, divergence))

    host = ("dns", "www.example.com")
    www = [gn_dns("www.example.com")]

    def chain(alg_root, k_root, alg_int, k_int, alg_leaf_key, *, int_exts=(), leaf_names=www,
              leaf_extra=(), leaf_ku=(KU_DS,), leaf_ekus=(SERVER_AUTH,), int_path_len=None,
              tag="", leaf_kw=None, int_kw=None, int_bc=True, int_version=2):
        rk = key(f"{k_root}-root", k_root)
        ik = key(f"{k_int}-int", k_int)
        lk = key(f"{alg_leaf_key}-leaf", alg_leaf_key)
        rn, rc = root(f"Root {tag}{k_root}", rk, alg_root)
        iname = dn(("O", "Example"), ("CN", f"Intermediate {tag}{k_int}"))
        bc_ext = {True: [bc(True, int_path_len)], False: [ext("2.5.29.19", seq(), True)],
                  None: []}[int_bc]
        iexts = bc_ext + [ku(KU_CERT, KU_CRL), ski(ik), aki(rk)] + list(int_exts)
        ic = issue(iname, ik, rn, rk, alg_root, iexts if int_version == 2 else (),
                   version=int_version if int_version != 0 else None, **(int_kw or {}))
        lname = dn(("CN", "www.example.com"))
        lc = issue(lname, lk, iname, ik, alg_int,
                   leaf_exts(lk, ik, leaf_names, leaf_extra, leaf_ku, leaf_ekus), **(leaf_kw or {}))
        return rc, ic, lc

    # Each signature algorithm along a whole path.
    for ra, rk, ia, ik, lk in [
            ("ecdsa-sha256", "p256", "ecdsa-sha256", "p256", "p256"),
            ("ecdsa-sha384", "p384", "ecdsa-sha384", "p384", "p384"),
            ("ecdsa-sha384", "p384", "ecdsa-sha256", "p256", "p256"),
            ("ed25519", "ed25519", "ed25519", "ed25519", "ed25519"),
            ("rsa-sha256", "rsa2048", "rsa-sha256", "rsa2048", "rsa2048"),
            ("rsa-sha384", "rsa3072", "rsa-sha384", "rsa3072", "rsa2048"),
            ("rsa-sha512", "rsa3072", "rsa-sha512", "rsa2048", "p256"),
            ("pss-sha256", "rsa2048", "pss-sha256", "rsa2048", "rsa2048"),
            ("pss-sha384", "rsa3072", "pss-sha384", "rsa3072", "p384"),
            ("pss-sha512", "rsa3072", "pss-sha512", "rsa2048", "ed25519"),
            ("pss-sha256-absent", "rsa2048", "pss-sha256", "rsapss2048", "p256"),
            ("mldsa44", "mldsa44", "mldsa44", "mldsa44", "mldsa44"),
            ("mldsa65", "mldsa65", "mldsa65", "mldsa65", "p256"),
            ("mldsa87", "mldsa87", "mldsa87", "mldsa87", "mldsa65"),
            ("mldsa87", "mldsa87", "ecdsa-sha384", "p384", "p256")]:
        rc, ic, lc = chain(ra, rk, ia, ik, lk, tag=f"{ra}/{ia} ")
        case(f"{ra} root, {ia} intermediate, {lk} end entity", [rc], lc, [ic], host, "ok")

    # Refusals along a P-256 path.
    rc, ic, lc = chain("ecdsa-sha256", "p256", "ecdsa-sha256", "p256", "p256", tag="base ")
    tbs, a, sig = children(read_tlv(lc)[1])
    s = bytearray(read_tlv(sig)[1][1:])
    s[-3] ^= 1
    case("the end entity's signature changed", [rc], seq(tbs, a, bit_string(bytes(s))), [ic], host,
         "badSignature")
    case("the intermediate missing", [rc], lc, [], host, "unknownIssuer")
    case("an unrelated root", [root("Other", key("p256"), "ecdsa-sha256")[1]], lc, [ic], host,
         "unknownIssuer")
    case("the reference identifier differs", [rc], lc, [ic], ("dns", "www.example.org"),
         "hostnameMismatch")
    case("an IP reference against DNS names", [rc], lc, [ic], ("ip", "192.0.2.1"), "hostnameMismatch")
    case("the reference with a trailing dot", [rc], lc, [ic], ("dns", "www.example.com."), "ok",
         divergence="OpenSSL compares the absolute name's trailing dot; the profile reads it as "
                    "the root label (RFC 1034 §3.1), as rustls-platform-verifier's "
                    "valid_no_stapling_dns_trailing_label expects")
    case("the reference in capitals", [rc], lc, [ic], ("dns", "WWW.Example.COM"), "ok")
    case("unrelated intermediates beside the right one", [rc], lc,
         [chain("ecdsa-sha256", "p256", "ecdsa-sha256", "p256", "p256", tag="x ")[1],
          chain("ecdsa-sha256", "p256", "ecdsa-sha256", "p256", "p256", tag="y ")[1], ic], host, "ok")
    case("validation at notBefore", [rc], lc, [ic], host, "ok", time="20260101000000")
    case("validation at notAfter", [rc], lc, [ic], host, "ok", time="20271231235959")
    case("before notBefore", [rc], lc, [ic], host, "notYetValid", time="20251231235959")
    case("after notAfter", [rc], lc, [ic], host, "expired", time="20280101000000")

    def variant(why, result, divergence=None, ref=host, **kw):
        rc, ic, lc = chain("ecdsa-sha256", "p256", "ecdsa-sha256", "p256", "p256", tag="v ", **kw)
        case(why, [rc], lc, [ic], ref, result, divergence=divergence)

    variant("an intermediate with cA FALSE", "notCa", int_bc=False)
    variant("an intermediate without basicConstraints", "notCa", int_bc=None)
    variant("a version 1 intermediate", "notCa", int_version=0)
    rk, ik, lk = key("p256"), key("p256"), key("p256")
    rn, rcx = root("Root kcs", rk, "ecdsa-sha256")
    iname = dn(("CN", "Intermediate kcs"))
    icx = issue(iname, ik, rn, rk, "ecdsa-sha256", [bc(True), ku(KU_DS), ski(ik), aki(rk)])
    lcx = issue(dn(("CN", "www.example.com")), lk, iname, ik, "ecdsa-sha256", leaf_exts(lk, ik, www))
    case("an intermediate whose keyUsage lacks keyCertSign", [rcx], lcx, [icx], host,
         "keyCertSignMissing")
    variant("an unknown critical extension in the intermediate", "unknownCriticalExtension",
            int_exts=[ext("1.2.3.4", NULL, critical=True)])
    variant("an unknown critical extension in the end entity", "unknownCriticalExtension",
            leaf_extra=[ext("1.2.3.4", NULL, critical=True)])
    variant("an unknown non-critical extension", "ok", leaf_extra=[ext("1.2.3.4", NULL)])
    variant("an end entity with cA TRUE", "caUsedAsEndEntity", leaf_extra=[bc(True)],
            divergence="OpenSSL accepts a CA certificate as a TLS server's; rustls-webpki and "
                       "Chromium refuse it, as this profile does")
    variant("an end entity whose keyUsage lacks digitalSignature", "digitalSignatureMissing",
            leaf_ku=(KU_KE,),
            divergence="OpenSSL's sslserver purpose takes keyEncipherment; RFC 8446 §4.4.2.2 "
                       "needs digitalSignature for CertificateVerify")
    variant("an end entity without keyUsage", "ok", leaf_ku=None)
    variant("an end entity without extKeyUsage", "ok", leaf_ekus=None)
    variant("an end entity for clientAuth only", "serverAuthMissing", leaf_ekus=(CLIENT_AUTH,))
    variant("an end entity for anyExtendedKeyUsage only", "serverAuthMissing",
            leaf_ekus=("2.5.29.37.0",))
    variant("an intermediate for clientAuth only", "serverAuthMissing", int_exts=[eku(CLIENT_AUTH)])
    variant("an intermediate for serverAuth", "ok", int_exts=[eku(SERVER_AUTH, CLIENT_AUTH)])
    variant("an end entity without subjectAltName", "hostnameMismatch", leaf_names=None)
    variant("a wildcard name", "ok", leaf_names=[gn_dns("*.example.com")])
    variant("a wildcard doesn't cover two labels", "hostnameMismatch",
            leaf_names=[gn_dns("*.example.com")], ref=("dns", "a.www.example.com"))
    variant("a wildcard doesn't cover the parent", "hostnameMismatch",
            leaf_names=[gn_dns("*.example.com")], ref=("dns", "example.com"))
    variant("a wildcard over a single label", "hostnameMismatch", leaf_names=[gn_dns("*.com")],
            ref=("dns", "example.com"))
    variant("a partial wildcard", "hostnameMismatch", leaf_names=[gn_dns("w*.example.com")],
            divergence="OpenSSL takes partial wildcards unless told not to; RFC 9525 §6.3 makes "
                       "them optional and the profile refuses them, as rustls-webpki does")
    variant("an IPv4 address", "ok", leaf_names=[gn_ip("192.0.2.1")], ref=("ip", "192.0.2.1"))
    variant("another IPv4 address", "hostnameMismatch", leaf_names=[gn_ip("192.0.2.1")],
            ref=("ip", "192.0.2.2"))
    variant("an IPv6 address", "ok", leaf_names=[gn_ip("2001:db8::1")], ref=("ip", "2001:db8::1"))
    variant("a DNS reference against an IP name", "hostnameMismatch",
            leaf_names=[gn_ip("192.0.2.1")], ref=("dns", "www.example.com"))
    variant("name constraints permitting the name", "ok", int_exts=[nc([gn_dns("example.com")])])
    variant("name constraints not permitting the name", "nameNotPermitted",
            int_exts=[nc([gn_dns("example.org")])])
    variant("name constraints excluding the name", "nameExcluded",
            int_exts=[nc([], [gn_dns("www.example.com")])])
    variant("a leading-dot permitted constraint", "ok", int_exts=[nc([gn_dns(".example.com")])])
    variant("a wildcard name under a narrower permitted constraint", "nameNotPermitted",
            int_exts=[nc([gn_dns("www.example.com")])], leaf_names=[gn_dns("*.example.com")])
    variant("a wildcard name that may fall in an excluded subtree", "nameExcluded",
            int_exts=[nc([], [gn_dns("bad.example.com")])], leaf_names=[gn_dns("*.example.com")],
            divergence="OpenSSL compares the wildcard name as a string; CVE-2025-61727's rule "
                       "excludes a wildcard that can stand for an excluded name")
    variant("a wildcard name beside a leading-dot excluded subtree it can't reach", "ok",
            int_exts=[nc([], [gn_dns(".x.example.com")])], leaf_names=[gn_dns("*.example.com")])
    variant("IP constraints permitting the address", "ok", int_exts=[nc([ip_subtree("192.0.2.0/24")])],
            leaf_names=[gn_ip("192.0.2.1")], ref=("ip", "192.0.2.1"))
    variant("IP constraints not permitting the address", "nameNotPermitted",
            int_exts=[nc([ip_subtree("198.51.100.0/24")])], leaf_names=[gn_ip("192.0.2.1")],
            ref=("ip", "192.0.2.1"))
    variant("a DNS constraint doesn't restrict an IP name", "ok",
            int_exts=[nc([gn_dns("example.org")])], leaf_names=[gn_ip("192.0.2.1")],
            ref=("ip", "192.0.2.1"))
    variant("directoryName constraints permitting the subject", "ok",
            int_exts=[nc([gn_dir(dn(("CN", "www.example.com")))])])
    variant("directoryName constraints not permitting the subject", "nameNotPermitted",
            int_exts=[nc([gn_dir(dn(("O", "Other")))])])
    variant("an rfc822Name constraint and an rfc822Name SAN", "unsupportedNameConstraint",
            int_exts=[nc([gn_email("example.com")])],
            leaf_names=[gn_dns("www.example.com"), gn_email("a@example.com")],
            divergence="OpenSSL processes rfc822Name constraints; the profile refuses a name of a "
                       "form it doesn't process under a constraint of that form")
    variant("a URI SAN without URI constraints", "ok",
            int_exts=[nc([gn_dns("example.com")])],
            leaf_names=[gn_dns("www.example.com"), gn_uri("https://www.example.com/")])

    # pathLenConstraint: root -> I1 (pathLen 0) -> I2 -> leaf.
    rk = key("p256")
    rn, rc = root("Root pathlen", rk, "ecdsa-sha256")
    i1n, i2n = dn(("CN", "I1")), dn(("CN", "I2"))
    for pl, result in [(0, "pathLenExceeded"), (1, "ok")]:
        i1 = issue(i1n, rk, rn, rk, "ecdsa-sha256", ca_exts(rk, rk, pl))
        i2 = issue(i2n, rk, i1n, rk, "ecdsa-sha256", ca_exts(rk, rk))
        lc = issue(dn(("CN", "www.example.com")), rk, i2n, rk, "ecdsa-sha256", leaf_exts(rk, rk, www))
        case(f"two intermediates under pathLenConstraint {pl}", [rc], lc, [i2, i1], host, result)
    # Path length: six intermediates are the bound.
    for n, result, div in [(6, "ok", None),
                           (7, "unknownIssuer", "OpenSSL's depth limit is 100; the profile "
                                                "stops at six intermediates (maxPathIntermediates)")]:
        names = [dn(("CN", f"Depth {n} I{i}")) for i in range(n)]
        inters, prev_n = [], rn
        for nm in names:
            inters.append(issue(nm, rk, prev_n, rk, "ecdsa-sha256", ca_exts(rk, rk)))
            prev_n = nm
        lc = issue(dn(("CN", "www.example.com")), rk, prev_n, rk, "ecdsa-sha256", leaf_exts(rk, rk, www))
        case(f"{n} intermediates", [rc], lc, list(reversed(inters)), host, result, divergence=div)
    # Path building: an expired intermediate and a valid one with the same name and key.
    iname = dn(("CN", "Rollover"))
    old = issue(iname, rk, rn, rk, "ecdsa-sha256", ca_exts(rk, rk), na=utc_time("260601000000Z"))
    new = issue(iname, rk, rn, rk, "ecdsa-sha256", ca_exts(rk, rk))
    lc = issue(dn(("CN", "www.example.com")), rk, iname, rk, "ecdsa-sha256", leaf_exts(rk, rk, www))
    case("an expired intermediate before a valid one", [rc], lc, [old, new], host, "ok")
    case("only the expired intermediate", [rc], lc, [old], host, "expired")
    # Name chaining under RFC 5280 §7.1's preparation.
    ik = key("p256")
    i_issued = dn(("O", "Example  Org"), ("CN", "Chain"))
    i_print = seq(set_of(seq(oid(ATTR["O"]), printable("example org"))),
                  set_of(seq(oid(ATTR["CN"]), printable(" CHAIN "))))
    ic = issue(i_issued, ik, rn, rk, "ecdsa-sha256", ca_exts(ik, rk))
    lc = issue(dn(("CN", "www.example.com")), ik, i_print, ik, "ecdsa-sha256", leaf_exts(ik, ik, www))
    case("issuer and subject that match after RFC 4518 preparation", [rc], lc, [ic], host, "ok",
         divergence=None)
    # Key policy along the path.
    rk2 = key("rsa1024")
    rn2, rc2 = root("Root RSA 1024", rk2, "rsa-sha256")
    lk = key("p256")
    lc = issue(dn(("CN", "www.example.com")), lk, rn2, rk2, "rsa-sha256", leaf_exts(lk, rk2, www))
    case("a 1024-bit RSA issuer", [rc2], lc, [], host, "rsaKeyPolicy",
         divergence="OpenSSL's default security level takes 1024-bit RSA; the profile's key "
                    "policy is 2048 to 8192 bits, as ring and rustls-webpki enforce")
    rk3 = key("rsa2048")
    rn3, rc3 = root("Root SHA-1", rk3, "rsa-sha256")
    lc = issue(dn(("CN", "www.example.com")), lk, rn3, rk3, "rsa-sha1", leaf_exts(lk, rk3, www))
    case("a SHA-1 signature", [rc3], lc, [], host, "unsupportedAlgorithm",
         divergence="OpenSSL's default security level takes SHA-1; the profile's RSA hashes are "
                    "SHA-256, SHA-384 and SHA-512, as TLS 1.3's rsa_pkcs1 and rsa_pss schemes")
    lc = issue(dn(("CN", "www.example.com")), lk, rn, rk, "ecdsa-sha512", leaf_exts(lk, rk, www))
    case("ecdsa-with-SHA512", [rc], lc, [], host, "unsupportedAlgorithm",
         divergence="OpenSSL takes ecdsa-with-SHA512; the profile's ECDSA identifiers are "
                    "RFC 5758's with SHA-256 and SHA-384 on P-256 and P-384, as rustls-webpki's")
    lc = issue(dn(("CN", "www.example.com")), key("rsa1024"), rn, rk, "ecdsa-sha256",
               leaf_exts(key("rsa1024"), rk, www))
    case("a 1024-bit RSA end-entity key: the TLS handshake, not the path, uses it", [rc], lc, [],
         host, "ok")

    problems = []
    for why, anchors, ee, inter, ref, time, result, divergence in cases:
        accepted, detail = openssl_verify(anchors, ee, inter, ref, time)
        agree = accepted == (result == "ok")
        if divergence is None and not agree:
            problems.append(f"OpenSSL disagrees on '{why}' (expected {result}): {detail[-200:]}")
        if divergence is not None and agree:
            problems.append(f"OpenSSL agrees on '{why}', which records a divergence")
        lines.append(f"# {why}; OpenSSL {'accepts' if accepted else 'refuses'}" +
                     (f"; differs: {divergence}" if divergence else ""))
        lines.append(f"server ee={hx(ee)} inter={hxl(inter)} anchors={hxl(anchors)} "
                     f"{ref_field(ref)} time={time} result={result}")
    if problems:
        raise SystemExit("\n".join(problems))
    sigs = generated_sigs()
    for why, spki, alg, data, sig, result in sigs:
        lines.append(f"# {why}")
        lines.append(f"sig spki={hx(spki)} alg={hx(alg)} data={hx(data)} sig={hx(sig)} result={result}")
    write_suite("generated-chains.txt",
                "certification paths and signatures for each algorithm and refusal, generated; "
                "paths cross-checked with openssl verify",
                [f"generate.py with {openssl('version').decode().strip()}"], lines,
                len(cases) + len(sigs))


# ---------------------------------------------------------------------------------------------
# Generated work-bound cases

# The profile's work bounds: `Bounds.profile` in X509/Spec/Path.lean, x509-verify's
# MAX_PRESENTED_INTERMEDIATES, MAX_SEARCH_NODES and MAX_NAME_CONSTRAINT_CHECKS, and
# names::MAX_MATCHED_RDN_ATTRIBUTES.
MAX_PRESENTED = 16
MAX_SEARCH_NODES = 65536
MAX_NC_CHECKS = 250000
MAX_RDN_ATTRIBUTES = 16
MAX_PATH_INTERMEDIATES = 6

# The search-node cases: intermediates as (subject, issuer, copies) by name, the end entity issued
# by N and no name reaching the trust anchor's, so the search visits every partial chain. The
# copies of one entry are the same certificate presented again, which no chain holds twice.
# SEARCH_AT_BOUND gives exactly MAX_SEARCH_NODES partial chains and SEARCH_PAST_BOUND one more;
# both were found by searching small graphs of names.
SEARCH_AT_BOUND = [("N", "N", 1)] * 8 + [("N", "Z", 1), ("N", "W", 1), ("Y", "Y", 1),
                                         ("Z", "Y", 1), ("Z", "Z", 1), ("W", "N", 1),
                                         ("W", "X", 1)]
SEARCH_PAST_BOUND = [("N", "N", 1)] * 6 + [("Z", "W", 1), ("N", "N", 2), ("N", "Y", 1),
                                           ("N", "W", 2), ("N", "X", 1), ("Y", "Z", 1),
                                           ("Z", "N", 1), ("W", "N", 1)]


def search_visits(ee_issuer, groups):
    """`search` on intermediates given as (subject, issuer, copies) by name, every name distinct
    from the trust anchor's: the partial chains visited, the end entity's alone the first, and
    the outcome, `pathBudget` past MAX_SEARCH_NODES or `unknownIssuer`."""
    certs = [(s, i, g) for g, (s, i, copies) in enumerate(groups) for _ in range(copies)]
    nodes = 1

    def go(issuer, used, depth):
        nonlocal nodes
        if depth == 0:
            return False
        for subject, next_issuer, g in certs:
            if subject == issuer and not used >> g & 1:
                nodes += 1
                if nodes > MAX_SEARCH_NODES or go(next_issuer, used | 1 << g, depth - 1):
                    return True
        return False

    outcome = "pathBudget" if go(ee_issuer, 0, MAX_PATH_INTERMEDIATES) else "unknownIssuer"
    return nodes, outcome


def name_checks(names_and_sets):
    """Name constraint comparisons for a path: each certificate's constrained names times the
    subtrees of every set in force for it."""
    return sum(names * subtrees for names, subtrees in names_and_sets)


def generated_bounds_suite():
    lines = []
    cases = []  # (why, anchors, ee, inter, ref, result, divergence)

    def case(why, anchors, ee, inter, ref, result, divergence=None):
        cases.append((why, anchors, ee, inter, ref, result, divergence))

    host = ("dns", "www.example.com")
    rk = key("bounds-root", "p256")
    rn, rc = root("Bounds Root", rk, "ecdsa-sha256")
    lk = key("bounds-leaf", "p256")
    leaf = issue(dn(("CN", "www.example.com")), lk, rn, rk, "ecdsa-sha256",
                 leaf_exts(lk, rk, [gn_dns("www.example.com")]))

    # Presented intermediates: certificates on no path still count while they decode.
    uk = key("bounds-unrelated", "p256")
    unrelated = []
    for i in range(MAX_PRESENTED + 1):
        un = dn(("CN", f"Bounds Unrelated {i}"))
        unrelated.append(issue(un, uk, un, uk, "ecdsa-sha256", ca_exts(uk)))
    no_bound = "OpenSSL sets no bound on the certificates presented"
    case(f"{MAX_PRESENTED} intermediates presented, none on the path", [rc], leaf,
         unrelated[:MAX_PRESENTED], host, "ok")
    case(f"{MAX_PRESENTED + 1} intermediates presented, past Bounds.profile", [rc], leaf,
         unrelated, host, "pathBudget", divergence=no_bound)
    case(f"{MAX_PRESENTED} intermediates and one that doesn't decode, which doesn't count",
         [rc], leaf, unrelated[:MAX_PRESENTED] + [unrelated[MAX_PRESENTED][:-1]], host, "ok")

    # Search nodes: each name has one key, which signs the certificates it issues.
    def name_key(n):
        return key(f"bounds-search-{n}", "p256")

    def search_name(n):
        return dn(("CN", f"Bounds Search {n}"))

    def search_case(groups, result):
        nodes, outcome = search_visits("N", groups)
        assert outcome == result, (outcome, result)
        inter = []
        for s, i, copies in groups:
            inter += [issue(search_name(s), name_key(s), search_name(i), name_key(i),
                            "ecdsa-sha256", ca_exts(name_key(s), name_key(i)))] * copies
        assert len(inter) <= MAX_PRESENTED
        ek = name_key("leaf")
        ee = issue(dn(("CN", "www.example.com")), ek, search_name("N"), name_key("N"),
                   "ecdsa-sha256", leaf_exts(ek, name_key("N"), [gn_dns("www.example.com")]))
        case(f"{len(inter)} intermediates whose partial chains number {nodes} with the end "
             "entity's, none reaching a trust anchor", [rc], ee, inter, host, result)
        return nodes

    assert search_case(SEARCH_AT_BOUND, "unknownIssuer") == MAX_SEARCH_NODES
    assert search_case(SEARCH_PAST_BOUND, "pathBudget") == MAX_SEARCH_NODES + 1

    # Name constraint comparisons: the trust anchor permits one DNS subtree, the intermediate
    # SUBTREES more, and the end entity has its subject and NAMES subjectAltName entries, each
    # compared with every subtree in force; the intermediate's names make up the rest.
    subtrees, names = 498, 500
    nk = key("bounds-nc-root", "p256")
    nn, nc_root = root("Bounds Constrained Root", nk, "ecdsa-sha256",
                       extra=[nc(permitted=[gn_dns("test")])])
    ik = key("bounds-nc-int", "p256")
    iname = dn(("CN", "Bounds Constrained Intermediate"))
    ek = key("bounds-nc-leaf", "p256")
    hosts = [f"h{j}.s{j % subtrees}.test" for j in range(names)]
    for extra_names in (0, 1):
        sans = [san(gn_dns("ca.s0.test"))] if extra_names else []
        ic = issue(iname, ik, nn, nk, "ecdsa-sha256",
                   ca_exts(ik, nk, extra=[nc(permitted=[gn_dns(f"s{i}.test")
                                                         for i in range(subtrees)])] + sans))
        ee = issue(dn(("CN", hosts[0])), ek, iname, ik, "ecdsa-sha256",
                   leaf_exts(ek, ik, [gn_dns(h) for h in hosts]))
        checks = name_checks([(1 + extra_names, 1), (1 + names, 1 + subtrees)])
        assert checks == MAX_NC_CHECKS + extra_names
        case(f"{checks} name constraint comparisons", [nc_root], ee, [ic], ("dns", hosts[0]),
             "nameConstraintBudget" if extra_names else "ok",
             divergence="OpenSSL bounds one certificate's names times subtrees at 2^20"
             if extra_names else None)

    # RDN attributes: a trust anchor whose one RDN holds n attributes in PrintableString, and an
    # end entity naming its issuer with the same values in UTF8String, which RFC 5280 §7.1's
    # string preparation matches; past the bound only equal encodings match.
    for n, same in ((MAX_RDN_ATTRIBUTES, False), (MAX_RDN_ATTRIBUTES + 1, False),
                    (MAX_RDN_ATTRIBUTES + 1, True)):
        values = [f"a{i:02}" for i in range(n)]
        subject = dn([("CN", printable(v)) for v in values])
        issuer = subject if same else dn([("CN", utf8(v)) for v in values])
        ak = key(f"bounds-rdn-{n}", "p256")
        anchor = issue(subject, ak, subject, ak, "ecdsa-sha256", ca_exts(ak))
        ee = issue(dn(("CN", "www.example.com")), lk, issuer, ak, "ecdsa-sha256",
                   leaf_exts(lk, ak, [gn_dns("www.example.com")]))
        result = "ok" if n <= MAX_RDN_ATTRIBUTES or same else "unknownIssuer"
        case(f"an issuer RDN of {n} attributes, "
             f"{'the same encoding' if same else 'UTF8String for PrintableString'}",
             [anchor], ee, [], host, result,
             divergence=None if result == "ok" else "OpenSSL compares every attribute")

    problems = []
    for why, anchors, ee, inter, ref, result, divergence in cases:
        accepted, detail = openssl_verify(anchors, ee, inter, ref)
        agree = accepted == (result == "ok")
        if divergence is None and not agree:
            problems.append(f"OpenSSL disagrees on '{why}' (expected {result}): {detail[-200:]}")
        if divergence is not None and agree:
            problems.append(f"OpenSSL agrees on '{why}', which records a divergence")
        lines.append(f"# {why}; OpenSSL {'accepts' if accepted else 'refuses'}" +
                     (f"; differs: {divergence}" if divergence else ""))
        lines.append(f"server ee={hx(ee)} inter={hxl(inter)} anchors={hxl(anchors)} "
                     f"{ref_field(ref)} time={TIME} result={result}")
    if problems:
        raise SystemExit("\n".join(problems))
    write_suite("generated-bounds.txt",
                "each work bound of Bounds.profile at and past its limit, generated; paths "
                "cross-checked with openssl verify",
                [f"generate.py with {openssl('version').decode().strip()}"], lines, len(cases))


# ---------------------------------------------------------------------------------------------
# Generated Merkle Tree Certificates

def relative_oid(arcs):
    return b"".join(subid(a) for a in arcs)


def origin_name(arcs):
    return b"oid/1.3.6.1.4.1." + ".".join(map(str, arcs)).encode()


def ca_id_name(ca_id):
    return seq(set_of(seq(oid("1.3.6.1.5.5.7.25.3"), tlv(0x0D, ca_id))))


def u(n, v):
    return v.to_bytes(n, "big")


def vec(n, b):
    return u(n, len(b)) + b


ID_ALG_MTC = seq(oid("1.3.6.1.5.5.7.6.67"))
ID_ALG_UNSIGNED = seq(oid("1.3.6.1.5.5.7.6.36"))
TWO48 = 1 << 48


def tbs_parts(tbs):
    fields = children(read_tlv(tbs)[1])
    version, serial, alg, issuer, validity, subject, spki = fields[:7]
    return version, issuer, validity, subject, spki, b"".join(fields[7:])


def log_entry(tbs, extensions=b""):
    version, issuer, validity, subject, spki, after = tbs_parts(tbs)
    spki_alg = children(read_tlv(spki)[1])[0]
    data = version + issuer + validity + subject + spki_alg + \
        octet_string(hashlib.sha256(spki).digest()) + after
    return vec(2, extensions) + u(2, 1) + data


def cosigned_subtree(cosigner_arcs, log_arcs, start, end, h):
    return b"subtree/v1\n\x00" + vec(1, origin_name(cosigner_arcs)) + u(8, 0) + \
        vec(1, origin_name(log_arcs)) + u(8, start) + u(8, end) + h


def mtc_proof(extensions, start, end, proof, sigs):
    body = b"".join(vec(1, i) + vec(2, s) for i, s in sigs)
    return vec(2, extensions) + u(6, start) + u(6, end) + vec(2, b"".join(proof)) + vec(3, body)


def generated_mtc_suite():
    ca_arcs = [32473, 1]
    ca_id = relative_oid(ca_arcs)
    ext_arcs = [32473, 2]
    ext_id = relative_oid(ext_arcs)
    grease_id = relative_oid([32473, 99])
    log_arcs = ca_arcs + [0, 1]
    ca_key = key("mldsa44")
    ext_key = key("p256")
    issuer = ca_id_name(ca_id)
    min_serial, max_serial = TWO48 + 3, (1 << 64) - 1

    def ca_cert(min_s=min_serial, max_s=max_serial, critical=True, sig_alg="mldsa44", value=None):
        mtc_ext = ext("1.3.6.1.5.5.7.1.38",
                      value or seq(ALGS[sig_alg]["der"], integer(min_s), integer(max_s)), critical)
        tbs = tbs_cert(serial=1, alg=ID_ALG_UNSIGNED, issuer=issuer, subject=issuer,
                       spki=ca_key.spki, exts=[bc(True), ku(KU_CERT), mtc_ext])
        return certificate(tbs, ID_ALG_UNSIGNED, b"")

    leaf_key = key("p256")

    def leaf_tbs(index, host="www.example.com", log=1, alg=ID_ALG_MTC, serial=None, **kw):
        exts = leaf_exts(leaf_key, ca_key, [gn_dns(host)])[:3]
        return tbs_cert(serial=serial if serial is not None else (log << 48) | index, alg=alg,
                        issuer=issuer, subject=dn(("CN", host)), spki=leaf_key.spki, exts=exts, **kw)

    # The log: a null entry at index 0, then one entry per host; entry 9 carries an MTCLogEntry
    # extension.
    hosts = [f"host{i}.example.com" for i in range(13)]
    entry_ext = u(2, 0x1234) + vec(2, b"ab")
    tbss = [None] + [leaf_tbs(i, hosts[i]) for i in range(1, 13)]
    entries = [vec(2, b"") + u(2, 0)] + \
        [log_entry(tbss[i], entry_ext if i == 9 else b"") for i in range(1, 13)]
    leaves = [hashlib.sha256(b"\x00" + e).digest() for e in entries]
    memo = {}
    n = len(leaves)
    (l0, l1), (r0, r1) = covering_subtrees(0, n)
    assert valid_subtree(l0, l1) and valid_subtree(r0, r1)

    def subtree_of(i):
        return (l0, l1) if l0 <= i < l1 else (r0, r1)

    def sign_subtree(k, alg, cosigner_arcs, start, end, h):
        return k.sign(alg, cosigned_subtree(cosigner_arcs, log_arcs, start, end, h))

    def mtc_cert(i, *, tbs=None, sigs=("ca",), proof=None, start_end=None, extensions=None,
                 tamper_sig=False, extra=b"", order=None):
        tbs = tbs or tbss[i]
        start, end = start_end or subtree_of(i)
        h = mth(leaves, start, end, memo)
        path = proof if proof is not None else inclusion_path(leaves, i, start, end, memo)
        signatures = []
        for s in sigs:
            if s == "ca":
                sig = sign_subtree(ca_key, "mldsa44", ca_arcs, start, end, h)
                if tamper_sig:
                    sig = bytes([sig[0] ^ 1]) + sig[1:]
                signatures.append((ca_id, sig))
            elif s == "ext":
                signatures.append((ext_id, sign_subtree(ext_key, "ecdsa-sha256", ext_arcs, start, end, h)))
            elif s == "grease":
                signatures.append((grease_id, b"\x00" * 7))
        canonical = sorted(signatures, key=lambda x: (len(x[0]), x[0]))
        signatures.sort(key=order if callable(order) else (lambda x: (len(x[0]), x[0])))
        assert not callable(order) or signatures != canonical, "the order matches §6.2's"
        if order == "dup":
            signatures = signatures + signatures[-1:]
        exts = extensions if extensions is not None else (entry_ext if i == 9 else b"")
        proof_bytes = mtc_proof(exts, start, end, path, signatures) + extra
        return certificate(tbs, ID_ALG_MTC, proof_bytes)

    ca = ca_cert()
    ext_cosigner = f"cosigners={ext_id.hex()}:{ext_key.spki.hex()}:{ALGS['ecdsa-sha256']['der'].hex()}"
    lines = []
    count = 0

    def case(why, cert, result, host="www.example.com", ca_der=ca, extra="", time=TIME):
        nonlocal count
        lines.append(f"# {why}")
        lines.append(f"server ee={hx(cert)} inter=- anchors=- mtc={hx(ca_der)} {extra} "
                     f"dns={host.encode().hex()} time={time} result={result}".replace("  ", " "))
        count += 1

    case("a standalone certificate with the CA's cosignature", mtc_cert(5), "ok", hosts[5])
    case("an entry in the right-hand subtree", mtc_cert(11), "ok", hosts[11])
    case("an entry with an MTCLogEntry extension", mtc_cert(9), "ok", hosts[9])
    case("the extension left out of the proof", mtc_cert(9, extensions=b""), "mtcCosigners", hosts[9])
    case("another reference identifier", mtc_cert(5), "hostnameMismatch", hosts[6])
    case("the CA's cosignature changed", mtc_cert(5, tamper_sig=True), "mtcCosigners", hosts[5])
    case("no cosignatures", mtc_cert(5, sigs=()), "mtcCosigners", hosts[5])
    case("an unknown cosigner beside the CA's (§7.2 step 12 ignores it)",
         mtc_cert(5, sigs=("ca", "grease")), "ok", hosts[5])
    case("an external cosigner's signature as well, required by policy",
         mtc_cert(5, sigs=("ca", "ext")), "ok", hosts[5],
         extra=f"{ext_cosigner} quorum=1 quorumof={ext_id.hex()}")
    case("a required external cosignature missing", mtc_cert(5, sigs=("ca",)), "mtcCosigners", hosts[5],
         extra=f"{ext_cosigner} quorum=1 quorumof={ext_id.hex()}")
    case("only the external cosignature, the CA's required", mtc_cert(5, sigs=("ext",)), "mtcCosigners",
         hosts[5], extra=ext_cosigner)
    case("cosigner IDs out of order (§6.2)",
         mtc_cert(5, sigs=("ca", "ext"), order=lambda x: (-len(x[0]), [-b for b in x[0]])),
         "mtcProofEncoding", hosts[5], extra=ext_cosigner)
    case("a duplicate cosigner ID (§6.2)", mtc_cert(5, sigs=("ca",), order="dup"),
         "mtcProofEncoding", hosts[5])
    case("an octet after the MTCProof", mtc_cert(5, extra=b"\x00"), "mtcProofEncoding", hosts[5])
    case("an unused bit in signatureValue, which decoding refuses before the MTCProof is read "
         "(RFC 5280 §4.1.1.3)", signature_unused_bit(mtc_cert(5)), "badSignature", hosts[5])
    start, end = subtree_of(5)
    good_path = inclusion_path(leaves, 5, start, end, memo)
    case("an inclusion proof one octet short", mtc_cert(5, proof=[good_path[0][:-1]] + good_path[1:]),
         "mtcInclusionProof", hosts[5])
    case("an inclusion proof with an extra hash", mtc_cert(5, proof=good_path + [bytes(32)]),
         "mtcInclusionProof", hosts[5])
    flipped = [bytes([good_path[0][0] ^ 1]) + good_path[0][1:]] + good_path[1:]
    case("an inclusion proof hash changed", mtc_cert(5, proof=flipped), "mtcCosigners", hosts[5])
    case("a subtree that isn't one (§4.1)", mtc_cert(5, start_end=(1, 9)), "mtcInclusionProof", hosts[5])
    case("the certificate's subjectAltName changed after logging",
         mtc_cert(5, tbs=leaf_tbs(5, hosts[6])), "mtcCosigners", hosts[6])
    case("a landmark-relative certificate against a trusted subtree (§7.4)",
         mtc_cert(5, sigs=()), "ok", hosts[5],
         extra=f"subtrees=1:{start}:{end}:{mth(leaves, start, end, memo).hex()}")
    case("a trusted subtree with another hash", mtc_cert(5, sigs=()), "mtcSubtreeHash", hosts[5],
         extra=f"subtrees=1:{start}:{end}:{bytes(32).hex()}")
    case("a revoked range covering the serial number (§7.5)", mtc_cert(5), "mtcRevoked", hosts[5],
         extra=f"revoked={TWO48 + 4}:{TWO48 + 6}")
    case("a serial number below minSerial", mtc_cert(2), "mtcRevoked", hosts[2])
    well_formed = mtc_proof(b"", start, end, good_path, [])
    case("a negative serial number", certificate(leaf_tbs(5, hosts[5], serial=-5), ID_ALG_MTC,
                                                 well_formed), "mtcSerial", hosts[5])
    case("id-alg-mtcProof with NULL parameters",
         certificate(leaf_tbs(5, hosts[5], alg=seq(oid("1.3.6.1.5.5.7.6.67"), NULL)),
                     seq(oid("1.3.6.1.5.5.7.6.67"), NULL), mtc_proof(b"", start, end, good_path, [])),
         "mtcAlgorithm", hosts[5])
    t = leaf_tbs(5, hosts[5], alg=ALGS["ecdsa-sha256"]["der"])
    case("an ECDSA signature from the CA cosigner's issuer name",
         certificate(t, ALGS["ecdsa-sha256"]["der"], ext_key.sign("ecdsa-sha256", t)), "mtcAlgorithm",
         hosts[5])
    case("after the certificate's notAfter", mtc_cert(5), "expired", hosts[5], time="20280101000000")
    case("a CA certificate whose MTC extension isn't critical", mtc_cert(5), "mtcIssuer", hosts[5],
         ca_der=ca_cert(critical=False))
    case("a CA certificate with minSerial below 2^48", mtc_cert(5), "mtcIssuer", hosts[5],
         ca_der=ca_cert(min_s=5))
    case("a CA certificate with a NULL for minSerial, then a NULL: the first refusal in octet order",
         mtc_cert(5), "der.unexpectedTag", hosts[5],
         ca_der=ca_cert(value=seq(ALGS["mldsa44"]["der"], NULL) + NULL))
    other = dn(("CN", "Not an MTC CA"))
    t = tbs_cert(serial=(1 << 48) | 5, alg=ID_ALG_MTC, issuer=other, subject=dn(("CN", hosts[5])),
                 spki=leaf_key.spki, exts=leaf_exts(leaf_key, ca_key, [gn_dns(hosts[5])])[:3])
    case("an issuer that isn't the CA", certificate(t, ID_ALG_MTC, b"\x00"), "unknownIssuer", hosts[5])
    write_suite("generated-mtc.txt",
                "Merkle Tree Certificates (draft-ietf-plants-merkle-tree-certs-09 §5 to §7), "
                "generated: CA ID 32473.1, log 1, an ML-DSA-44 CA cosigner and a P-256 external "
                "cosigner", [f"generate.py with {openssl('version').decode().strip()}"], lines, count)


# ---------------------------------------------------------------------------------------------
# The differential fuzz target's findings

FUZZ_CHAINS = SOURCES / "fuzz-differential.txt"


def fuzz_chains():
    """The chains in `sources/fuzz-differential.txt`: after its header, one block per finding,
    blocks separated by a blank line, each the input's name and octets, the lines the fuzz
    target's `presented` prints for it, and the verification time."""
    text = FUZZ_CHAINS.read_text().split("\n\n", 1)[1]
    out = []
    for block in text.strip().split("\n\n"):
        c = {"intermediate": []}
        for line in block.splitlines():
            key, value = line.split(" ", 1)
            if key == "intermediate":
                c[key].append(bytes.fromhex(value))
            elif key in ("root", "leaf"):
                c[key] = bytes.fromhex(value)
            else:
                c[key] = value
        out.append(c)
    return out


def signature_unused_octet(cert):
    """The offset of the unused-bits octet of `cert`'s `signatureValue`."""
    _, contents, end = read_tlv(cert)
    sig = children(contents)[-1]
    return end - len(read_tlv(sig)[1])


def signature_unused_bit(cert):
    """`cert` with one unused bit in `signatureValue`, its last octet's low bit cleared so the
    BIT STRING stays DER (X.690 §11.2.1)."""
    tbs, alg, sig = children(read_tlv(cert)[1])
    octets = read_tlv(sig)[1][1:]
    return seq(tbs, alg, bit_string(octets[:-1] + bytes([octets[-1] & 0xFE]), 1))


def fuzz_suite():
    lines = []
    for c in fuzz_chains():
        name = c["input"].split(" ")[0]
        server = lambda ee, inter, anchor, result: (
            f"server ee={hx(ee)} inter={hxl(inter)} anchors={hx(anchor)} "
            f"dns={c['reference'].encode().hex()} time={c['time']} result={result}")
        position, offset, xor = c["mutation"].split(" ")
        root = c["root"]
        if position != "0" or int(offset) != signature_unused_octet(root) or xor != "01":
            raise SystemExit(f"{name}: a mutation this suite doesn't describe: {c['mutation']}")
        original = root[:int(offset)] + bytes([root[int(offset)] ^ 1]) + root[int(offset) + 1:]
        lines += [
            f"# {name}: the root with one unused bit in signatureValue (RFC 5280 §4.1.1.3, "
            "RFC 8410 §6), which rustls-webpki refuses as BadDer",
            f"anchor in={hx(root)} result=badSignature",
            f"cert in={hx(root)} result=badSignature",
            f"# {name}: the chain under that root",
            server(c["leaf"], c["intermediate"], root, "badSignature"),
            f"# {name}: the chain under the root as generated",
            server(c["leaf"], c["intermediate"], original, "ok"),
            f"# {name}: the end entity with one unused bit in signatureValue",
            server(signature_unused_bit(c["leaf"]), c["intermediate"], original,
                   "badSignature"),
        ]
        for k, inter in enumerate(c["intermediate"]):
            rest = c["intermediate"][:k] + [signature_unused_bit(inter)] + \
                c["intermediate"][k + 1:]
            lines += [
                f"# {name}: presented intermediate {k + 1} with one unused bit in "
                "signatureValue, which doesn't decode, so nothing issues the certificate "
                "below it",
                server(c["leaf"], rest, original, "unknownIssuer"),
            ]
    count = len([l for l in lines if not l.startswith("#")])
    write_suite("fuzz-differential.txt",
                "the differential fuzz target's findings against rustls-webpki (libs/x509/fuzz), "
                "minimized, as chains its generator builds",
                [f"sources/fuzz-differential.txt sha256={sha256_hex(FUZZ_CHAINS.read_bytes())}"],
                lines, count)

SUITES = {
    "der": lambda: der_suite(),
    "mtc-merkle": lambda: merkle_suite(),
    "chromium-signed-data": lambda: chromium_suite(),
    "webpki": lambda: webpki_suite(),
    "platform-verifier": lambda: platform_suite(),
    "rustls-names": lambda: names_suite(),
    "rfc9881": lambda: rfc9881_suite(),
    "pkits": lambda: pkits_suite(),
    "generated-certs": lambda: generated_certs_suite(),
    "generated-chains": lambda: generated_chains_suite(),
    "generated-bounds": lambda: generated_bounds_suite(),
    "generated-mtc": lambda: generated_mtc_suite(),
    "fuzz-differential": lambda: fuzz_suite(),
}


def main():
    """Writes every suite, or those named on the command line (`generated-bounds` for
    `generated-bounds.txt`), leaving the other files as they are."""
    names = sys.argv[1:] or list(SUITES)
    unknown = [n for n in names if n not in SUITES]
    if unknown:
        raise SystemExit(f"unknown suites {unknown}; suites: {' '.join(SUITES)}")
    for n in names:
        SUITES[n]()


if __name__ == "__main__":
    main()
