#!/usr/bin/env python3
"""Writes the vector files in this directory from their sources.

Usage (run isolated, sources passed by path):

    RSA_SOURCES=<dir> OPENSSL=<openssl 3 or later> TMPDIR=<scratch> python3 -I generate.py

RSA_SOURCES holds verbatim copies of:
  go/pss-vect.txt.bz2, go/det-keygen.json   Go 1.27.4 src/crypto/rsa/testdata
  ring/rsa_*_tests.txt                      ring 0.16.20 tests/
  rustcrypto-rsa/pss.rs, pkcs1v15.rs        rsa 0.9.10 src/
  chromium/                                 webpki 0.22.0 third-party/chromium/data/verify_signed_data/

Every verdict this script writes for a signature comes from the OpenSSL command line
(`openssl dgst -verify`), except where RFC 8017 section 3.1 rules the key invalid, and each
third-party verdict is compared with OpenSSL's: a disagreement stops the script unless the
signature's length decides it (RFC 8017 step 1) or it is one of the incumbent's documented
policies (`ring_policy_*`). For the cases this script builds, the refusal named is the step its
construction breaks, and OpenSSL must reject each of them and accept each valid one. Private keys
come only from the sources above (test keys published with them). `oracle-notes.txt` records
each count and every case where a source and the expected result differ, with the reason.
"""

import base64
import bz2
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.environ["RSA_SOURCES"]
OPENSSL = os.environ.get("OPENSSL", "/opt/homebrew/bin/openssl")
TMP = tempfile.mkdtemp(prefix="rsa-vectors-")

HASHES = {
    "sha1": (hashlib.sha1, 20),
    "sha224": (hashlib.sha224, 28),
    "sha256": (hashlib.sha256, 32),
    "sha384": (hashlib.sha384, 48),
    "sha512": (hashlib.sha512, 64),
    "sha512-224": (lambda m=b"": hashlib.new("sha512_224", m), 28),
    "sha512-256": (lambda m=b"": hashlib.new("sha512_256", m), 32),
}

HASH_OIDS = {
    "sha1": "1.3.14.3.2.26",
    "sha224": "2.16.840.1.101.3.4.2.4",
    "sha256": "2.16.840.1.101.3.4.2.1",
    "sha384": "2.16.840.1.101.3.4.2.2",
    "sha512": "2.16.840.1.101.3.4.2.3",
    "sha512-224": "2.16.840.1.101.3.4.2.5",
    "sha512-256": "2.16.840.1.101.3.4.2.6",
}
RSA_ENCRYPTION = "1.2.840.113549.1.1.1"
MGF1 = "1.2.840.113549.1.1.8"
RSASSA_PSS = "1.2.840.113549.1.1.10"


def digest(name, m):
    return HASHES[name][0](m).digest()


def hlen(name):
    return HASHES[name][1]


# ---------------------------------------------------------------- DER


def read_tlv(data, i):
    tag = data[i]
    i += 1
    n = data[i]
    i += 1
    if n & 0x80:
        k = n & 0x7F
        n = int.from_bytes(data[i:i + k], "big")
        i += k
    return tag, i, i + n


def children(data, start=0, end=None):
    end = len(data) if end is None else end
    out = []
    i = start
    while i < end:
        tag, s, e = read_tlv(data, i)
        out.append((tag, s, e))
        i = e
    return out


def der_int_value(data, s, e):
    return int.from_bytes(data[s:e], "big", signed=True)


def decode_oid(b):
    arcs = []
    v = 0
    for x in b:
        v = (v << 7) | (x & 0x7F)
        if not x & 0x80:
            arcs.append(v)
            v = 0
    first = min(arcs[0] // 40, 2)
    return ".".join(str(a) for a in [first, arcs[0] - 40 * first] + arcs[1:])


def der_len(n):
    if n < 0x80:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


def der(tag, content):
    return bytes([tag]) + der_len(len(content)) + content


def der_uint(x):
    b = x.to_bytes(max(1, (x.bit_length() + 7) // 8), "big")
    if b[0] & 0x80:
        b = b"\x00" + b
    return der(0x02, b)


def encode_oid(s):
    arcs = [int(a) for a in s.split(".")]
    out = bytearray()
    for a in [40 * arcs[0] + arcs[1]] + arcs[2:]:
        chunk = [a & 0x7F]
        a >>= 7
        while a:
            chunk.append(0x80 | (a & 0x7F))
            a >>= 7
        out += bytes(reversed(chunk))
    return der(0x06, bytes(out))


def spki_der(n, e):
    rsa_pub = der(0x30, der_uint(n) + der_uint(e))
    alg = der(0x30, encode_oid(RSA_ENCRYPTION) + der(0x05, b""))
    return der(0x30, alg + der(0x03, b"\x00" + rsa_pub))


def der_ints(data):
    """The INTEGERs of a DER SEQUENCE, in order, read leniently (the outer length unchecked)."""
    tag, s, e = read_tlv(data, 0)
    ints = []
    i = s
    while i < len(data):
        t, a, b = read_tlv(data, i)
        if t == 0x02:
            ints.append(der_int_value(data, a, b))
        i = b
    return ints


def rsa_private_key(data):
    """(n, e, d) from a DER RSAPrivateKey: version, n, e, d."""
    ints = der_ints(data)
    return ints[1], ints[2], ints[3]


def rsa_public_key(data):
    tag, s, e = read_tlv(data, 0)
    (t1, a1, b1), (t2, a2, b2) = children(data, s, e)
    return der_int_value(data, a1, b1), der_int_value(data, a2, b2)


# ---------------------------------------------------------------- oracle

ORACLE_CALLS = [0]


def openssl_verify(n, e, msg, sig, scheme, hash_name, mgf=None, slen=None, strict=True):
    """True when `openssl dgst -verify` prints "Verified OK", False on "Verification failure";
    raises on anything else, so a broken oracle run never becomes a verdict."""
    ORACLE_CALLS[0] += 1
    pub = os.path.join(TMP, "pub.der")
    with open(pub, "wb") as f:
        f.write(spki_der(n, e))
    mf = os.path.join(TMP, "msg.bin")
    sf = os.path.join(TMP, "sig.bin")
    with open(mf, "wb") as f:
        f.write(msg)
    with open(sf, "wb") as f:
        f.write(sig)
    cmd = [OPENSSL, "dgst", "-" + hash_name, "-keyform", "DER", "-verify", pub,
           "-signature", sf]
    if scheme == "pss":
        cmd += ["-sigopt", "rsa_padding_mode:pss", "-sigopt", f"rsa_pss_saltlen:{slen}",
                "-sigopt", f"rsa_mgf1_md:{mgf}"]
    cmd.append(mf)
    r = subprocess.run(cmd, capture_output=True, text=True)
    if "Verified OK" in r.stdout:
        return True
    if "Verification failure" in r.stdout + r.stderr:
        return False
    if not strict:
        return "error: " + (r.stdout + r.stderr).strip().splitlines()[0]
    raise RuntimeError(f"openssl: {r.returncode} {r.stdout} {r.stderr}")


def key_check(n, e):
    """RFC 8017 section 3.1's checks on (n, e): the refusal name, or None."""
    if n % 2 == 0:
        return "modulus-even"
    if e < 3:
        return "exponent-too-small"
    if e > n - 1:
        return "exponent-too-large"
    if e % 2 == 0:
        return "exponent-even"
    return None


# ---------------------------------------------------------------- lines


def hx(b):
    return b.hex() if b else "-"


def ib(x):
    return x.to_bytes((x.bit_length() + 7) // 8 or 1, "big")


def kbytes(n):
    return (n.bit_length() + 7) // 8


def pss_line(h, mgf, slen, n, e, msg, sig, result):
    return (f"pss hash={h} mgf={mgf} slen={slen} n={hx(ib(n))} e={hx(ib(e))} msg={hx(msg)} "
            f"sig={hx(sig)} result={result}")


def pkcs1_line(h, n, e, msg, sig, result):
    return f"pkcs1 hash={h} n={hx(ib(n))} e={hx(ib(e))} msg={hx(msg)} sig={hx(sig)} result={result}"


class Disagreement(Exception):
    pass


def third_party_verdict(src_ok, oracle_ok, n, e, sig, policy, c):
    """The expected result for a third-party case: section 3.1's refusal if the key fails it,
    step 1's if the signature isn't k octets, otherwise OpenSSL's verdict, which must equal the
    source's unless `policy` explains it."""
    kc = key_check(n, e)
    if kc:
        return "invalid-key:" + kc, f"key {kc}"
    if len(sig) != kbytes(n):
        note = None if not oracle_ok else (
            f"signature of {len(sig)} octets for k = {kbytes(n)}: openssl accepts it, RFC 8017 "
            "section 8.2.2 step 1 refuses it")
        return "signature-length", note
    if src_ok != oracle_ok:
        reason = policy(n, e, c)
        if reason is None:
            raise Disagreement(f"source {src_ok} openssl {oracle_ok}")
        return ("valid" if oracle_ok else "reject"), reason
    return ("valid" if oracle_ok else "reject"), None


def write(name, header, lines, expected):
    assert len(lines) == expected, (name, len(lines), expected)
    path = os.path.join(HERE, name)
    with open(path, "w") as f:
        for h in header:
            f.write(f"# {h}\n")
        for l in lines:
            f.write(l + "\n")
    print(f"{name}: {len(lines)} cases")


NOTES = []

# ---------------------------------------------------------------- RFC 8017 primitives used to build cases


def mgf1(name, seed, length):
    out = b""
    c = 0
    while len(out) < length:
        out += digest(name, seed + c.to_bytes(4, "big"))
        c += 1
    return out[:length]


def pss_encode(h, mgf, msg, salt, em_bits, fault=None):
    """EMSA-PSS-ENCODE (RFC 8017 section 9.1.1) with one optional fault injected."""
    hl = hlen(h)
    em_len = (em_bits + 7) // 8
    m_hash = digest(h, msg)
    H = digest(h, b"\x00" * 8 + m_hash + salt)
    ps_len = em_len - len(salt) - hl - 2
    db = bytearray(b"\x00" * ps_len + b"\x01" + salt)
    if fault == "padding":
        db[ps_len - 1] = 0x01
    elif fault == "separator":
        db[ps_len] = 0x02
    elif fault == "separator0":
        db[ps_len] = 0x00
    mask = mgf1(mgf, H, em_len - hl - 1)
    masked = bytearray(x ^ y for x, y in zip(db, mask))
    t = 8 * em_len - em_bits
    masked[0] &= 0xFF >> t
    if fault == "top-bits":
        masked[0] |= 0x80 >> (t - 1) if t > 0 else 0
    em = bytes(masked) + H + (b"\xbd" if fault == "trailer" else b"\xbc")
    return em


def raw_sign(key, em):
    n, e, d = key
    m = int.from_bytes(em, "big")
    if m >= n:
        return None
    return pow(m, d, n).to_bytes(kbytes(n), "big")


def det_salt(label, length):
    out = b""
    c = 0
    while len(out) < length:
        out += hashlib.sha256(f"{label}/{c}".encode()).digest()
        c += 1
    return out[:length]


def pkcs1_encode(h, msg, k, fault=None):
    """EMSA-PKCS1-v1_5-ENCODE (RFC 8017 section 9.2) with one optional fault injected."""
    if fault == "absent-null":
        alg = encode_oid(HASH_OIDS[h])
    else:
        alg = encode_oid(HASH_OIDS[h]) + der(0x05, b"")
    dig = digest(h, msg)
    t = der(0x30, der(0x30, alg) + der(0x04, dig))
    if fault == "trailing":
        t = t + b"\x00"
    ps = b"\xff" * (k - len(t) - 3)
    if fault == "ps-fe":
        ps = ps[:4] + b"\xfe" + ps[5:]
    bt = b"\x02" if fault == "block-type" else b"\x01"
    return b"\x00" + bt + ps + b"\x00" + t


# ---------------------------------------------------------------- sources


def load_pss_vect():
    text = bz2.open(os.path.join(SRC, "go", "pss-vect.txt.bz2"), "rt").read()
    keys = []
    cur = None
    field = None
    buf = []

    def flush():
        nonlocal buf
        if field is not None and cur is not None:
            cur[field] = bytes.fromhex("".join(buf))
        buf = []

    for line in text.splitlines():
        s = line.strip()
        if s.startswith("#"):
            flush()
            label = s.lstrip("# ").strip()
            if label.startswith("Example") and "RSA Key Pair" in label:
                cur = {"examples": []}
                keys.append(cur)
                field = None
            elif label == "RSA modulus n:":
                field = "n"
            elif label == "RSA public exponent e:":
                field = "e"
            elif label == "RSA private exponent d:":
                field = "d"
            elif label.startswith("RSASSA-PSS Signature Example"):
                ex = {}
                keys[-1]["examples"].append(ex)
                cur = ex
                field = None
            elif label == "Message to be signed:":
                field = "msg"
            elif label == "Salt:":
                field = "salt"
            elif label == "Signature:":
                field = "sig"
            elif label in ("Prime p:", "Prime q:", "p's CRT exponent dP:",
                           "q's CRT exponent dQ:", "CRT coefficient qInv:"):
                field = "skip"
            else:
                field = None
            if cur is not None and keys and cur is not keys[-1] and field in ("n", "e", "d"):
                cur = keys[-1]
        elif s:
            buf.append(s.replace(" ", ""))
    flush()
    out = []
    for k in keys:
        n = int.from_bytes(k["n"], "big")
        e = int.from_bytes(k["e"], "big")
        d = int.from_bytes(k["d"], "big")
        out.append(((n, e, d), k["examples"]))
    return out


def load_ring(name):
    text = open(os.path.join(SRC, "ring", name)).read()
    cases = []
    cur = {}
    comment = []
    for line in text.splitlines() + [""]:
        s = line.strip()
        if not s:
            if cur:
                cur["comment"] = " ".join(comment)
                cases.append(cur)
            cur = {}
            comment = []
            continue
        if s.startswith("#"):
            comment.append(s.lstrip("# "))
            continue
        k, v = [x.strip() for x in s.split("=", 1)]
        cur[k] = v
    return cases


def ring_bytes(v):
    if v == '""':
        return b""
    if v.startswith('"'):
        return v.strip('"').encode()
    return bytes.fromhex(v)


def load_det_keys():
    entries = json.load(open(os.path.join(SRC, "go", "det-keygen.json")))
    keys = {}
    for ent in entries:
        bits = ent["bits"]
        if bits in keys:
            continue
        p8 = base64.b64decode(ent["private_key_pkcs8"])
        tag, s, e = read_tlv(p8, 0)
        ver, alg, octets = children(p8, s, e)[:3]
        keys[bits] = rsa_private_key(p8[octets[1]:octets[2]])
    return keys


def load_rustcrypto():
    src = open(os.path.join(SRC, "rustcrypto-rsa", "pss.rs")).read()
    nums = re.findall(r'from_str_radix\("(\d+)",\s*10\)', src)
    n, d = int(nums[0]), int(nums[1])
    key = (n, 65537, d)
    # A tuple's first element is the message, or `Sha1::digest(message)` in the prehash tests,
    # which verify the same signatures over the message's digest.
    tup = re.compile(r'\(\s*(?:Sha1::digest\()?"((?:[^"\\]|\\.)*)"\)?,\s*hex!\(((?:\s*"[0-9a-f]+")+)\s*\),\s*(true|false),?\s*\)')
    cases = []
    for fname, scheme in (("pss.rs", "pss"), ("pkcs1v15.rs", "pkcs1")):
        text = open(os.path.join(SRC, "rustcrypto-rsa", fname)).read()
        for fn in re.finditer(r"fn (test_verify\w*)\(\) \{(.*?)\n    \}\n", text, re.S):
            for m in tup.finditer(fn.group(2)):
                msg = m.group(1).encode().decode("unicode_escape").encode()
                sig = bytes.fromhex("".join(re.findall(r'"([0-9a-f]+)"', m.group(2))))
                cases.append((scheme, fn.group(1), msg, sig, m.group(3) == "true"))
    return key, cases


# ---------------------------------------------------------------- suites


def digest_info_suite():
    lines = []
    for h in ["sha1", "sha224", "sha256", "sha384", "sha512", "sha512-224", "sha512-256"]:
        alg = der(0x30, encode_oid(HASH_OIDS[h]) + der(0x05, b""))
        full = der(0x30, alg + der(0x04, b"\x00" * hlen(h)))
        lines.append(f"prefix hash={h} der={full[:-hlen(h)].hex()}")
    write("digest-info.txt",
          ["DigestInfo { SEQUENCE { OID, NULL }, OCTET STRING (hLen octets) } without the digest,",
           "DER-encoded by generate.py from appendix B.1's OIDs (RFC 8017 section 9.2 note 1)."],
          lines, 7)


def sha1_suite():
    msgs = [b"abc", b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            b"a" * 1000000] + [bytes((7 * i + 3) & 0xFF for i in range(L)) for L in range(0, 131)]
    lines = [f"sha1 msg={hx(m)} md={hashlib.sha1(m).hexdigest()}" for m in msgs]
    lines[2] = f"sha1 msg=rep:1000000:61 md={hashlib.sha1(msgs[2]).hexdigest()}"
    write("sha1.txt",
          ["The runner's SHA-1 (vector-only): FIPS 180-4's examples \"abc\", the 448-bit message",
           "and one million 'a', then every length 0 to 130; digests from Python hashlib (OpenSSL)."],
          lines, len(msgs))
    return len(msgs)


def pss_vect_suite(pv):
    lines = []
    for (n, e, d), exs in pv:
        for ex in exs:
            ok = openssl_verify(n, e, ex["msg"], ex["sig"], "pss", "sha1", "sha1", 20)
            assert ok
            lines.append(pss_line("sha1", "sha1", 20, n, e, ex["msg"], ex["sig"], "valid"))
    write("pss-vect.txt",
          ["RSA Laboratories pss-vect.txt (PKCS #1 v2.1 vectors), as Go 1.27.4 ships it in",
           "src/crypto/rsa/testdata/pss-vect.txt.bz2: 10 keys of 1024 to 1031, 1536 and 2048 bits,",
           "6 signatures each, SHA-1, MGF1 with SHA-1, 20-octet salt. OpenSSL accepts all 60."],
          lines, 60)


def ring_policy_pkcs1(n, e, c):
    if e.bit_length() > 33:
        return "ring refuses e above 2^33 - 1 (its key policy, not RFC 8017)"
    return None


def ring_policy_primitive(n, e, c):
    if c["n"].startswith("00") or c["e"].startswith("00"):
        return ("ring refuses n or e with leading zero octets (its encoding rule; RFC 8017's n "
                "and e are integers)")
    if n.bit_length() < 2048:
        return "ring's RSA_PKCS1_2048_8192 refuses moduli under 2048 bits"
    if e.bit_length() > 33:
        return "ring refuses e above 2^33 - 1 (its key policy, not RFC 8017)"
    return None


def ring_verify_suite(src, out, scheme, expected, policy):
    lines = []
    for c in load_ring(src):
        h = c.get("Digest", "SHA256").lower()  # the primitive file is all SHA-256
        if "Key" in c:
            n, e = rsa_public_key(bytes.fromhex(c["Key"]))
        else:
            n, e = int(c["n"], 16), int(c["e"], 16)
        msg, sig = ring_bytes(c["Msg"]), ring_bytes(c["Sig"])
        src_ok = c["Result"] in ("P", "Pass")
        if scheme == "pss":
            ok = openssl_verify(n, e, msg, sig, "pss", h, h, hlen(h), strict=False)
        else:
            ok = openssl_verify(n, e, msg, sig, "pkcs1", h, strict=False)
        if isinstance(ok, str):
            # OpenSSL refuses to run on an empty signature file or an unusable key; the text
            # decides those cases at the key check or step 1, before any oracle verdict counts.
            if len(sig) == kbytes(n) and key_check(n, e) is None:
                raise RuntimeError(f"{out}: {c['comment'][:80]!r}: {ok}")
            ok = False
        try:
            res, note = third_party_verdict(src_ok, ok, n, e, sig, policy, c)
        except Disagreement as d:
            raise Disagreement(f"{out}: {c['comment'][:200]!r} n bits {n.bit_length()} "
                               f"e {e:#x}: {d}")
        if note:
            NOTES.append(f"{out}: {c['comment'][:70]!r}: ring {c['Result']}, openssl {ok}: {note}")
        if scheme == "pss":
            lines.append(pss_line(h, h, hlen(h), n, e, msg, sig, res))
        else:
            lines.append(pkcs1_line(h, n, e, msg, sig, res))
    return lines


def ring_sign_suite(src, scheme):
    lines = []
    for c in load_ring(src):
        h = c["Digest"].lower()
        msg, sig = ring_bytes(c["Msg"]), ring_bytes(c["Sig"])
        ints = der_ints(bytes.fromhex(c["Key"]))
        # An RSAPrivateKey starts version, n, e; ring's invalid-key cases drop or change the
        # version, so a first INTEGER wider than a version is n.
        n, e = (ints[1], ints[2]) if ints[0].bit_length() <= 8 else (ints[0], ints[1])
        if scheme == "pss":
            slen = len(bytes.fromhex(c["Salt"]))
            ok = openssl_verify(n, e, msg, sig, "pss", h, h, slen)
            assert ok and c["Result"] == "Pass"
            lines.append(pss_line(h, h, slen, n, e, msg, sig, "valid"))
            continue
        ok = openssl_verify(n, e, msg, sig, "pkcs1", h, strict=False)
        kc = key_check(n, e)
        if kc:
            res = "invalid-key:" + kc
        elif ok is True:
            res = "valid"
        else:
            assert ok is False, (c["comment"], ok)
            res = "reject"
        if c["Result"] != "Pass":
            NOTES.append(f"ring-pkcs1-sign: {c['comment'][:60]!r}: ring {c['Result']} (its "
                         f"private-key DER); (n, e) with e = {e:#x} gives {res}")
        else:
            assert res == "valid", c["comment"]
        lines.append(pkcs1_line(h, n, e, msg, sig, res))
    return lines


def rustcrypto_suite():
    key, cases = load_rustcrypto()
    n, e, _ = key
    lines = []
    for scheme, fn, msg, sig, want in cases:
        if scheme == "pss":
            ok = openssl_verify(n, e, msg, sig, "pss", "sha1", "sha1", 20)
            assert ok == want, fn
            lines.append(pss_line("sha1", "sha1", 20, n, e, msg, sig, "valid" if ok else "reject"))
        else:
            ok = openssl_verify(n, e, msg, sig, "pkcs1", "sha1")
            assert ok == want, fn
            lines.append(pkcs1_line("sha1", n, e, msg, sig, "valid" if ok else "reject"))
    write("rustcrypto-rsa.txt",
          ["rsa 0.9.10 src/pss.rs and src/pkcs1v15.rs: the (message, signature, verdict) tuples of",
           "every test_verify* function, 512-bit key, SHA-1 (salt length 20 for PSS)."],
          lines, 14)
    return len(cases)


# ---------------------------------------------------------------- crafted


def crafted_pss(keys):
    lines = []

    def emit(h, mgf, slen, key, msg, sig, result, oracle_slen=None):
        n, e = key[0], key[1]
        if sig is None:
            return
        if not result.startswith("invalid-key") and not result.startswith("pss:em-len") and \
                len(sig) == kbytes(n) and int.from_bytes(sig, "big") < n:
            ok = openssl_verify(n, e, msg, sig, "pss", h, mgf, slen, strict=False)
            assert (ok is True) == (result == "valid"), (h, slen, n.bit_length(), result, ok)
        lines.append(pss_line(h, mgf, slen, n, e, msg, sig, result))

    for kname, key in keys:
        n, e, d = key
        mod_bits = n.bit_length()
        em_bits = mod_bits - 1
        em_len = (em_bits + 7) // 8
        t = 8 * em_len - em_bits
        for h in ["sha256", "sha384", "sha512"]:
            hl = hlen(h)
            if em_len < 2 * hl + 2:
                msg = f"{kname} {h} em-len".encode()
                sig = raw_sign(key, pss_encode("sha256", "sha256", msg, det_salt(msg, 32), em_bits))
                emit(h, h, hl, key, msg, sig, "pss:em-len")
                continue
            msg = f"{kname} {h}".encode()

            def sign(slen, fault=None, mgf=h, label=""):
                for attempt in range(64):
                    salt = det_salt(f"{kname}/{h}/{slen}/{fault}/{label}/{attempt}", slen)
                    sig = raw_sign(key, pss_encode(h, mgf, msg, salt, em_bits, fault))
                    if sig is not None:
                        return sig
                raise RuntimeError("no encoding below n")

            sig = sign(hl)
            emit(h, h, hl, key, msg, sig, "valid")
            emit(h, h, 0, key, msg, sign(0), "valid")
            max_s = em_len - hl - 2
            emit(h, h, max_s, key, msg, sign(max_s), "valid")
            emit(h, h, max_s + 1, key, msg, sign(max_s), "pss:em-len")
            other = {"sha256": "sha512", "sha384": "sha256", "sha512": "sha384"}[h]
            emit(h, other, hl, key, msg, sign(hl, mgf=other), "valid")
            # A salt one octet shorter than the signer's moves the expected 0x01 right, onto
            # the signer's separator; one octet longer puts it on the signer's zero padding.
            emit(h, h, hl - 1, key, msg, sig, "pss:padding")
            emit(h, h, hl + 1, key, msg, sig, "pss:separator")
            emit(h, h, 0, key, msg, sig, "pss:padding")
            emit(h, h, hl, key, msg, sign(hl, "trailer"), "pss:trailer")
            if t > 0:
                emit(h, h, hl, key, msg, sign(hl, "top-bits"), "pss:top-bits")
            emit(h, h, hl, key, msg, sign(hl, "padding"), "pss:padding")
            emit(h, h, hl, key, msg, sign(hl, "separator"), "pss:separator")
            emit(h, h, hl, key, msg, sign(hl, "separator0"), "pss:separator")
            emit(h, h, hl, key, msg + b"!", sig, "pss:hash")
        h, hl = "sha256", 32
        msg = f"{kname} range".encode()
        k = kbytes(n)
        emit(h, h, hl, key, msg, n.to_bytes(k, "big"), "out-of-range")
        if n + 1 < 256 ** k:
            emit(h, h, hl, key, msg, (n + 1).to_bytes(k, "big"), "out-of-range")
        emit(h, h, hl, key, msg, b"\xff" * k, "out-of-range")
        good = raw_sign(key, pss_encode(h, h, msg, det_salt(msg, hl), em_bits))
        emit(h, h, hl, key, msg, good, "valid")
        emit(h, h, hl, key, msg, good[1:], "signature-length")
        emit(h, h, hl, key, msg, b"\x00" + good, "signature-length")
        emit(h, h, hl, key, msg, b"", "signature-length")
        emit(h, h, hl, key, msg, (0).to_bytes(k, "big"), "pss:trailer")
        emit(h, h, hl, key, msg, (1).to_bytes(k, "big"), "pss:trailer")
        # s = n - 1 gives m = n - 1 (e is odd): too large for emLen = k - 1 octets, otherwise
        # an encoded message whose last octet is n - 1's.
        if em_bits % 8 == 0:
            emit(h, h, hl, key, msg, (n - 1).to_bytes(k, "big"), "integer-too-large")
        elif (n - 1) % 256 != 0xBC:
            emit(h, h, hl, key, msg, (n - 1).to_bytes(k, "big"), "pss:trailer")
        if em_bits % 8 == 0:
            # emLen = k - 1: a representative at or above 256^emLen has no I2OSP encoding.
            m = 256 ** em_len + 0xBC
            assert m < n
            emit(h, h, hl, key, msg, pow(m, d, n).to_bytes(k, "big"), "integer-too-large")
    # Section 3.1: keys whose exponent or modulus fails, with signatures the text never reaches.
    n, e, d = keys[-1][1]
    k = kbytes(n)
    msg = b"invalid key"
    em = pss_encode("sha256", "sha256", msg, det_salt(msg, 32), n.bit_length() - 1)
    forged = em.rjust(k, b"\x00")
    lines.append(pss_line("sha256", "sha256", 32, n, 1, msg, forged,
                          "invalid-key:exponent-too-small"))
    lines.append(pss_line("sha256", "sha256", 32, n, 2, msg, forged,
                          "invalid-key:exponent-too-small"))
    lines.append(pss_line("sha256", "sha256", 32, n, n, msg, forged,
                          "invalid-key:exponent-too-large"))
    lines.append(pss_line("sha256", "sha256", 32, n, 65536, msg, forged,
                          "invalid-key:exponent-even"))
    lines.append(pss_line("sha256", "sha256", 32, n + 1, 65537, msg, forged,
                          "invalid-key:modulus-even"))
    NOTES.append("crafted-pss: with e = 1 the encoded message is its own signature; "
                 f"openssl gives: {openssl_verify(n, 1, msg, forged, 'pss', 'sha256', 'sha256', 32, strict=False)}")
    return lines


def crafted_pkcs1(keys):
    lines = []

    def emit(h, key, msg, sig, result):
        n, e = key[0], key[1]
        if len(sig) == kbytes(n) and int.from_bytes(sig, "big") < n:
            ok = openssl_verify(n, e, msg, sig, "pkcs1", h, strict=False)
            assert (ok is True) == (result == "valid"), (h, n.bit_length(), result, ok)
        lines.append(pkcs1_line(h, n, e, msg, sig, result))

    for kname, key in keys:
        n, e, d = key
        k = kbytes(n)
        for h in ["sha1", "sha224", "sha256", "sha384", "sha512", "sha512-224", "sha512-256"]:
            msg = f"{kname} {h} pkcs1".encode()
            t_len = 2 + 2 + len(encode_oid(HASH_OIDS[h])) + 2 + 2 + hlen(h)
            if k < t_len + 11:
                emit(h, key, msg, raw_sign(key, b"\x00\x01" + b"\xff" * (k - 3) + b"\x00"),
                     "modulus-too-short")
                continue
            sig = raw_sign(key, pkcs1_encode(h, msg, k))
            emit(h, key, msg, sig, "valid")
            emit(h, key, msg + b"!", sig, "mismatch")
            for fault in ["absent-null", "trailing", "ps-fe", "block-type"]:
                emit(h, key, msg, raw_sign(key, pkcs1_encode(h, msg, k, fault)), "mismatch")
        h = "sha256"
        msg = f"{kname} range pkcs1".encode()
        good = raw_sign(key, pkcs1_encode(h, msg, k))
        # SHA-384's T is 67 octets, so a 512-bit key stops at step 3.
        emit("sha384", key, msg, good, "mismatch" if k >= 67 + 11 else "modulus-too-short")
        emit(h, key, msg, n.to_bytes(k, "big"), "out-of-range")
        emit(h, key, msg, b"\xff" * k, "out-of-range")
        emit(h, key, msg, good[1:], "signature-length")
        emit(h, key, msg, b"\x00" + good, "signature-length")
        emit(h, key, msg, (0).to_bytes(k, "big"), "mismatch")
    n, e, d = keys[-1][1]
    msg = b"invalid key"
    em = pkcs1_encode("sha256", msg, kbytes(n))
    lines.append(pkcs1_line("sha256", n, 1, msg, em, "invalid-key:exponent-too-small"))
    lines.append(pkcs1_line("sha256", n + 1, 65537, msg, em, "invalid-key:modulus-even"))
    return lines


TLS_PSS = [("rsa_pss_rsae_sha256", "sha256"), ("rsa_pss_rsae_sha384", "sha384"),
           ("rsa_pss_rsae_sha512", "sha512"), ("rsa_pss_pss_sha256", "sha256"),
           ("rsa_pss_pss_sha384", "sha384"), ("rsa_pss_pss_sha512", "sha512")]
TLS_PKCS1 = [("rsa_pkcs1_sha256", "sha256"), ("rsa_pkcs1_sha384", "sha384"),
             ("rsa_pkcs1_sha512", "sha512")]


def tls_line(scheme, n, e, msg, sig, result):
    return f"tls scheme={scheme} n={hx(ib(n))} e={hx(ib(e))} msg={hx(msg)} sig={hx(sig)} result={result}"


def crafted_tls(keys):
    lines = []
    for kname, key in keys:
        n, e, d = key
        em_bits = n.bit_length() - 1
        k = kbytes(n)
        for scheme, h in TLS_PSS:
            hl = hlen(h)
            msg = f"TLS 1.3, server CertificateVerify {kname} {scheme}".encode()
            sig = raw_sign(key, pss_encode(h, h, msg, det_salt(msg, hl), em_bits))
            assert openssl_verify(n, e, msg, sig, "pss", h, h, hl)
            lines.append(tls_line(scheme, n, e, msg, sig, "valid"))
            short = raw_sign(key, pss_encode(h, h, msg, det_salt(msg, 20), em_bits))
            if hl != 20:
                assert not openssl_verify(n, e, msg, short, "pss", h, h, hl)
                # The verifier's longer salt puts its 0x01 on the signer's zero padding.
                lines.append(tls_line(scheme, n, e, msg, short, "pss:separator"))
            lines.append(tls_line(scheme, n, e, msg[:-1], sig, "pss:hash"))
        for scheme, h in TLS_PKCS1:
            msg = f"certificate {kname} {scheme}".encode()
            sig = raw_sign(key, pkcs1_encode(h, msg, k))
            assert openssl_verify(n, e, msg, sig, "pkcs1", h)
            lines.append(tls_line(scheme, n, e, msg, sig, "valid"))
            lines.append(tls_line(scheme, n, e, msg[:-1], sig, "mismatch"))
    return lines


# ---------------------------------------------------------------- X.509 algorithm identifiers


def aid_text(data):
    """The runner's algorithm identifier syntax (RsaVectors.parseAid) for a DER
    AlgorithmIdentifier."""
    tag, s, e = read_tlv(data, 0)
    parts = children(data, s, e)
    oid = decode_oid(data[parts[0][1]:parts[0][2]])
    if len(parts) == 1:
        return oid
    ptag, ps, pe = parts[1]
    if ptag == 0x05 and ps == pe:
        return oid + ":null"
    if oid == RSASSA_PSS and ptag == 0x30:
        fields = {0: "-", 1: "-", 2: "-", 3: "-"}
        for ftag, fs, fe in children(data, ps, pe):
            num = ftag & 0x1F
            inner = data[fs:fe]
            if num == 0:
                fields[0] = hash_alg_text(inner)
            elif num == 1:
                _, ms, me = read_tlv(inner, 0)
                mparts = children(inner, ms, me)
                moid = decode_oid(inner[mparts[0][1]:mparts[0][2]])
                if len(mparts) == 1:
                    fields[1] = moid + "/-"
                elif mparts[1][0] == 0x30:
                    fields[1] = moid + "/" + hash_alg_text(inner[mparts[1][1] - 2:mparts[1][2]])
                else:
                    fields[1] = moid + "/other"
            else:
                _, is_, ie = read_tlv(inner, 0)
                fields[num] = str(der_int_value(inner, is_, ie))
        return oid + ":pss{" + ";".join(fields[i] for i in range(4)) + "}"
    return oid + ":other"


def hash_alg_text(data):
    tag, s, e = read_tlv(data, 0)
    parts = children(data, s, e)
    oid = decode_oid(data[parts[0][1]:parts[0][2]])
    if len(parts) == 1:
        return oid
    if parts[1][0] == 0x05 and parts[1][1] == parts[1][2]:
        return oid + ":null"
    return oid + ":other"


def pem_blocks(path):
    text = open(path).read()
    out = {}
    for m in re.finditer(r"-----BEGIN ([A-Z ]+)-----\n(.*?)-----END \1-----", text, re.S):
        out[m.group(1)] = base64.b64decode("".join(m.group(2).split()))
    return out


# The constraint results each Chromium case must give, from RFC 4055 and RFC 8017 (key, signature
# algorithm, use). `None` drops a case whose point is DER well-formedness, the TLS lane's DER spec.
CHROMIUM = {
    "rsa-pkcs1-sha1.pem": ("rsaEncryption", "pkcs1:sha1", "ok"),
    "rsa-pkcs1-sha1-bad-key-der-length.pem": None,
    "rsa-pkcs1-sha1-bad-key-der-null.pem": None,
    "rsa-pkcs1-sha1-key-params-absent.pem": ("error:parameters", "pkcs1:sha1", "-"),
    "rsa-pkcs1-sha1-using-pss-key-no-params.pem": ("pss", "pkcs1:sha1", "pss-key-only"),
    "rsa-pkcs1-sha1-wrong-algorithm.pem": ("rsaEncryption", "pkcs1:sha256", "ok"),
    "rsa-pkcs1-sha256.pem": ("rsaEncryption", "pkcs1:sha256", "ok"),
    "rsa-pkcs1-sha256-key-encoded-ber.pem": None,
    "rsa-pkcs1-sha256-spki-non-null-params.pem": ("error:parameters", "pkcs1:sha256", "-"),
    "rsa-pkcs1-sha256-using-ecdsa-algorithm.pem": ("rsaEncryption", "error:unknown-algorithm", "-"),
    "rsa-pkcs1-sha256-using-id-ea-rsa.pem": ("error:unknown-algorithm", "pkcs1:sha256", "-"),
    "rsa-pss-sha1-salt20.pem": ("rsaEncryption", "pss:sha1,sha1,20", "ok"),
    "rsa-pss-sha1-salt20-using-pss-key-no-params.pem": ("pss", "pss:sha1,sha1,20", "ok"),
    "rsa-pss-sha1-salt20-using-pss-key-with-null-params.pem":
        ("error:parameters", "pss:sha1,sha1,20", "-"),
    "rsa-pss-sha1-wrong-salt.pem": ("rsaEncryption", "pss:sha1,sha1,23", "ok"),
    "rsa-pss-sha256-mgf1-sha512-salt33.pem": ("rsaEncryption", "pss:sha256,sha512,33", "ok"),
    "rsa-pss-sha256-salt10.pem": ("rsaEncryption", "pss:sha256,sha256,10", "ok"),
    "rsa-pss-sha256-salt10-using-pss-key-with-params.pem":
        ("pss:sha256,sha256,10", "pss:sha256,sha256,10", "ok"),
    "rsa-pss-sha256-salt10-using-pss-key-with-wrong-params.pem":
        ("pss:sha384,sha256,10", "pss:sha256,sha256,10", "hash-differs"),
    "rsa-using-ec-key.pem": ("error:unknown-algorithm", "pkcs1:sha256", "-"),
    "rsa2048-pkcs1-sha512.pem": ("rsaEncryption", "pkcs1:sha512", "ok"),
    "ecdsa-prime256v1-sha512-using-rsa-algorithm.pem":
        ("error:unknown-algorithm", "pkcs1:sha512", "-"),
    "ours/rsa-pss-sha256-salt32.pem": ("rsaEncryption", "pss:sha256,sha256,32", "ok"),
    "ours/rsa-pss-sha384-salt48.pem": ("rsaEncryption", "pss:sha384,sha384,48", "ok"),
    "ours/rsa-pss-sha512-salt64.pem": ("rsaEncryption", "pss:sha512,sha512,64", "ok"),
    "ours/rsa-pss-sha256-salt32-corrupted-data.pem": ("rsaEncryption", "pss:sha256,sha256,32", "ok"),
    "ours/rsa-pss-sha384-salt48-corrupted-data.pem": ("rsaEncryption", "pss:sha384,sha384,48", "ok"),
    "ours/rsa-pss-sha512-salt64-corrupted-data.pem": ("rsaEncryption", "pss:sha512,sha512,64", "ok"),
}

# rsa-pss-sha1-wrong-salt.pem verifies with a 23-octet salt a signature made with 20: the
# verifier's longer salt puts its 0x01 on the signer's zero padding.
# rsa-pkcs1-sha1-wrong-algorithm.pem holds a well-formed SHA-1 encoding, so SHA-256's EM' differs
# at the comparison; the corrupted-data cases sign other data, so only step 14's H' differs.
CHROMIUM_REFUSAL = {
    "rsa-pss-sha1-wrong-salt.pem": "pss:separator",
    "rsa-pkcs1-sha1-wrong-algorithm.pem": "mismatch",
    "ours/rsa-pss-sha256-salt32-corrupted-data.pem": "pss:hash",
    "ours/rsa-pss-sha384-salt48-corrupted-data.pem": "pss:hash",
    "ours/rsa-pss-sha512-salt64-corrupted-data.pem": "pss:hash",
}


def chromium_suite():
    lines = []
    base = os.path.join(SRC, "chromium")
    for name, want in sorted(CHROMIUM.items()):
        if want is None:
            NOTES.append(f"chromium: {name} left to the DER spec (its point is DER encoding)")
            continue
        b = pem_blocks(os.path.join(base, name))
        spki = b["PUBLIC KEY"]
        _, s, e = read_tlv(spki, 0)
        (at, as_, ae), (bt, bs, be) = children(spki, s, e)[:2]
        key_aid = aid_text(spki[s:ae])
        sig_aid = aid_text(b["ALGORITHM"])
        line = (f"x509 key={key_aid} sig-alg={sig_aid} key-result={want[0]} "
                f"sig-result={want[1]} use={want[2]}")
        if want[2] == "ok" and not want[1].startswith("error"):
            n, e_ = rsa_public_key(spki[bs + 1:be])
            msg = b["DATA"]
            sigbits = b["SIGNATURE"]
            _, ss, se = read_tlv(sigbits, 0)
            sig = sigbits[ss + 1:se]
            if want[1].startswith("pss:"):
                h, mgf, slen = want[1][4:].split(",")
                ok = openssl_verify(n, e_, msg, sig, "pss", h, mgf, int(slen))
            else:
                ok = openssl_verify(n, e_, msg, sig, "pkcs1", want[1][6:])
            res = "valid" if ok else CHROMIUM_REFUSAL.get(name, "reject")
            line += f" n={hx(ib(n))} e={hx(ib(e_))} msg={hx(msg)} sig={hx(sig)} result={res}"
        lines.append(line)
    write("chromium.txt",
          ["Chromium's verify_signed_data cases as webpki 0.22.0 ships them",
           "(third-party/chromium/data/verify_signed_data): algorithm identifiers decoded by",
           "generate.py, constraint results from RFC 4055 and RFC 8017, signature verdicts from",
           "OpenSSL. Three DER-encoding cases are left to the DER spec."],
          lines, len(lines))
    return len(lines)


S256 = HASH_OIDS["sha256"]
S384 = HASH_OIDS["sha384"]
S512 = HASH_OIDS["sha512"]


def crafted_x509():
    pss = lambda h, m, s, t: f"{RSASSA_PSS}:pss{{{h};{m};{s};{t}}}"
    good = pss(S256 + ":null", f"{MGF1}/{S256}:null", 32, "-")
    keys = [
        (RSA_ENCRYPTION + ":null", "rsaEncryption"),
        (RSA_ENCRYPTION, "error:parameters"),
        (RSA_ENCRYPTION + ":other", "error:parameters"),
        (RSASSA_PSS, "pss"),
        (RSASSA_PSS + ":null", "error:parameters"),
        (RSASSA_PSS + ":other", "error:parameters"),
        (good, "pss:sha256,sha256,32"),
        (pss(S256, f"{MGF1}/{S256}", 32, 1), "pss:sha256,sha256,32"),
        (pss("-", "-", "-", "-"), "pss:sha1,sha1,20"),
        (pss(S384, f"{MGF1}/{S384}", "-", "-"), "pss:sha384,sha384,20"),
        (pss(S512, f"{MGF1}/{S256}", 0, "-"), "pss:sha512,sha256,0"),
        (pss(S256, f"{MGF1}/{S256}", 32, 2), "error:trailer-field"),
        (pss(S256, f"{MGF1}/{S256}", 32, 0), "error:trailer-field"),
        (pss("1.2.840.113549.2.5", f"{MGF1}/{S256}", 32, "-"), "error:hash-unknown"),
        (pss(S256 + ":other", f"{MGF1}/{S256}", 32, "-"), "error:hash-parameters"),
        (pss(S256, f"{MGF1}/1.2.840.113549.2.5", 32, "-"), "error:hash-unknown"),
        (pss(S256, f"{MGF1}/{S256}:other", 32, "-"), "error:hash-parameters"),
        (pss(S256, f"1.2.840.113549.1.1.9/{S256}", 32, "-"), "error:mgf-unknown"),
        (pss(S256, f"{MGF1}/-", 32, "-"), "error:mgf-parameters"),
        (pss(S256, f"{MGF1}/other", 32, "-"), "error:mgf-parameters"),
        (pss(S256, f"{MGF1}/{S256}", -1, "-"), "error:salt-negative"),
        ("1.2.840.10045.2.1:other", "error:unknown-algorithm"),
    ]
    sigs = [
        (good, "pss:sha256,sha256,32"),
        (pss(S256, f"{MGF1}/{S256}", 48, "-"), "pss:sha256,sha256,48"),
        (pss(S256, f"{MGF1}/{S256}", 20, "-"), "pss:sha256,sha256,20"),
        (pss(S384, f"{MGF1}/{S384}", 48, "-"), "pss:sha384,sha384,48"),
        (pss(S256, f"{MGF1}/{S512}", 32, "-"), "pss:sha256,sha512,32"),
        (RSASSA_PSS, "error:parameters"),
        (RSASSA_PSS + ":null", "error:parameters"),
        (pss(S256, f"{MGF1}/{S256}", 32, 2), "error:trailer-field"),
        ("1.2.840.113549.1.1.11:null", "pkcs1:sha256"),
        ("1.2.840.113549.1.1.11", "pkcs1:sha256"),
        ("1.2.840.113549.1.1.11:other", "error:parameters"),
        ("1.2.840.113549.1.1.12:null", "pkcs1:sha384"),
        ("1.2.840.113549.1.1.13", "pkcs1:sha512"),
        ("1.2.840.113549.1.1.14", "pkcs1:sha224"),
        ("1.2.840.113549.1.1.5:null", "pkcs1:sha1"),
        ("1.2.840.113549.1.1.5", "error:parameters"),
        ("1.2.840.113549.1.1.15:null", "pkcs1:sha512-224"),
        ("1.2.840.113549.1.1.16", "error:parameters"),
        ("1.2.840.113549.1.1.4:null", "error:unknown-algorithm"),
        ("1.2.840.10045.4.3.2", "error:unknown-algorithm"),
    ]

    def use(k, s):
        if k.startswith("error") or s.startswith("error"):
            return "-"
        if k == "rsaEncryption":
            return "ok"
        if s.startswith("pkcs1"):
            return "pss-key-only"
        if k == "pss":
            return "ok"
        kh, km, ks = k[4:].split(",")
        sh, sm, ss = s[4:].split(",")
        if sh != kh:
            return "hash-differs"
        if sm != km:
            return "mgf-hash-differs"
        if int(ss) < int(ks):
            return "salt-shorter"
        return "ok"

    lines = []
    for ka, kr in keys:
        for sa, sr in sigs:
            lines.append(f"x509 key={ka} sig-alg={sa} key-result={kr} sig-result={sr} "
                         f"use={use(kr, sr)}")
    return lines


def tls_key_lines():
    """`tlskey` lines: RFC 8446 section 4.2.3's public key OID per scheme, and RFC 4055 section
    3.3 for an id-RSASSA-PSS key's parameters."""
    keys = [
        (RSA_ENCRYPTION + ":null", {"rsae"}),
        (RSASSA_PSS, {"pss256", "pss384", "pss512"}),
        (f"{RSASSA_PSS}:pss{{{S256};{MGF1}/{S256};32;-}}", {"pss256"}),
        (f"{RSASSA_PSS}:pss{{{S384};{MGF1}/{S384};48;-}}", {"pss384"}),
        (f"{RSASSA_PSS}:pss{{{S512};{MGF1}/{S512};64;-}}", {"pss512"}),
        (f"{RSASSA_PSS}:pss{{{S256};{MGF1}/{S256};20;-}}", {"pss256"}),
        (f"{RSASSA_PSS}:pss{{{S256};{MGF1}/{S256};33;-}}", set()),
        (f"{RSASSA_PSS}:pss{{{S256};{MGF1}/{S512};32;-}}", set()),
    ]
    lines = []
    for ka, allowed in keys:
        for scheme, h in TLS_PSS:
            tag = ("rsae" if "rsae" in scheme else "pss" + h[3:])
            ok = tag in allowed
            lines.append(f"tlskey scheme={scheme} key={ka} allowed={1 if ok else 0}")
    return lines


def keys_suite(all_keys):
    lines = []
    for n, e in all_keys:
        lines.append(f"key n={hx(ib(n))} e={hx(ib(e))} result={key_check(n, e) or 'ok'}")
    n, e = all_keys[0]
    for e2, r in [(0, "exponent-too-small"), (1, "exponent-too-small"), (2, "exponent-too-small"),
                  (3, "ok"), (4, "exponent-even"), (n - 2, "ok"), (n - 1, "exponent-even"),
                  (n, "exponent-too-large"), (n + 1, "exponent-too-large")]:
        lines.append(f"key n={hx(ib(n))} e={hx(ib(e2))} result={r}")
    lines.append(f"key n={hx(ib(n + 1))} e={hx(ib(e))} result=modulus-even")
    lines.append(f"key n=- e=03 result=modulus-even")
    lines.append(f"key n=0f e=03 result=ok")
    lines.append(f"key n=0f e=0f result=exponent-too-large")
    return lines


def main():
    pv = load_pss_vect()
    assert len(pv) == 10 and all(len(x) == 6 for _, x in pv)
    det = load_det_keys()
    rc_key, _ = load_rustcrypto()
    digest_info_suite()
    n_sha1 = sha1_suite()
    pss_vect_suite(pv)
    write("ring-pss-verify.txt",
          ["ring 0.16.20 tests/rsa_pss_verify_tests.txt (NIST CAVP SigVerPSS_186-3, filtered by",
           "ring): salt length = hash length, MGF1 with the same hash; verdicts from OpenSSL."],
          ring_verify_suite("rsa_pss_verify_tests.txt", "ring-pss-verify", "pss", 54,
                            lambda n, e, c: None), 54)
    write("ring-pss-sign.txt",
          ["ring 0.16.20 tests/rsa_pss_sign_tests.txt (NIST CAVP SigGenPSS_186-3): the public",
           "key of each private key, the salt's length, and the signature; OpenSSL accepts all."],
          ring_sign_suite("rsa_pss_sign_tests.txt", "pss"), 20)
    write("ring-pkcs1-verify.txt",
          ["ring 0.16.20 tests/rsa_pkcs1_verify_tests.txt (NIST CAVP SigVer15_186-3 and ring's",
           "edge cases); verdicts from OpenSSL and RFC 8017 section 3.1."],
          ring_verify_suite("rsa_pkcs1_verify_tests.txt", "ring-pkcs1-verify", "pkcs1", 217,
                            ring_policy_pkcs1), 217)
    write("ring-pkcs1-sign.txt",
          ["ring 0.16.20 tests/rsa_pkcs1_sign_tests.txt (NIST CAVP SigGen15_186-3 and ring's",
           "private-key cases): the (n, e) of each private key and its signature."],
          ring_sign_suite("rsa_pkcs1_sign_tests.txt", "pkcs1"), 74)
    write("ring-primitive.txt",
          ["ring 0.16.20 tests/rsa_primitive_verify_tests.txt: (n, e) as integers, PKCS #1 v1.5",
           "with SHA-256; verdicts from OpenSSL (ring's 2048-bit and 33-bit-exponent limits are",
           "its policy)."],
          ring_verify_suite("rsa_primitive_verify_tests.txt", "ring-primitive", "pkcs1", 9,
                            ring_policy_primitive), 9)
    n_rc = rustcrypto_suite()
    n_chromium = chromium_suite()
    pv_keys = [(f"pss-vect-{i + 1}", k) for i, (k, _) in enumerate(pv)]
    det_keys = [(f"go-det-{b}", det[b]) for b in (2048, 2064, 3072, 4096)]
    pss_lines = crafted_pss(pv_keys + det_keys)
    write("crafted-pss.txt",
          ["RSASSA-PSS cases built by generate.py on pss-vect.txt's keys (1024 to 1031, 1536 and",
           "2048 bits) and Go's det-keygen.json keys (2048, 2064, 3072 and 4096 bits): every",
           "EMSA-PSS-VERIFY refusal, salt lengths 0, hLen and the largest, wrong salt lengths,",
           "MGF1 over another hash, s >= n, wrong signature lengths, I2OSP's integer too large,",
           "and section 3.1 key refusals. OpenSSL agrees with every verdict it can reach."],
          pss_lines, len(pss_lines))
    pkcs1_keys = [("rustcrypto-512", rc_key)] + pv_keys[:2] + det_keys
    pkcs1_lines = crafted_pkcs1(pkcs1_keys)
    write("crafted-pkcs1.txt",
          ["RSASSA-PKCS1-v1_5 cases built by generate.py: all seven hashes on a 512-bit key (RSA",
           "modulus too short for the longer ones), 1024-, 1025-bit and Go's keys; DigestInfo",
           "without NULL, trailing data, a 0xfe padding octet, block type 2, s >= n, wrong",
           "lengths and key refusals. OpenSSL agrees with every verdict it can reach."],
          pkcs1_lines, len(pkcs1_lines))
    tls_lines = crafted_tls(det_keys + [pv_keys[9]])
    write("crafted-tls.txt",
          ["RFC 8446 section 4.2.3's RSA schemes by name, on Go's 2048-, 2064-, 3072- and",
           "4096-bit keys and pss-vect.txt's 2048-bit key: valid signatures, a 20-octet salt",
           "(wrong for these schemes), and a changed message."],
          tls_lines, len(tls_lines))
    x509_lines = crafted_x509() + tls_key_lines()
    write("crafted-x509.txt",
          ["RFC 4055 and RFC 8017 algorithm identifier constraints: every key identifier against",
           "every signature identifier, then RFC 8446's key OID per scheme (tlskey)."],
          x509_lines, len(x509_lines))
    all_keys = sorted({(k[0], k[1]) for _, k in pv_keys + det_keys + [("rc", rc_key)]})
    key_lines = keys_suite(all_keys)
    write("keys.txt",
          ["RFC 8017 section 3.1's checks on (n, e): every private key's public half used above,",
           "and exponents and moduli around the bounds."],
          key_lines, len(key_lines))
    print(f"oracle calls: {ORACLE_CALLS[0]}")
    counts = {
        "sha1.txt": n_sha1, "rustcrypto-rsa.txt": n_rc, "chromium.txt": n_chromium,
        "crafted-pss.txt": len(pss_lines), "crafted-pkcs1.txt": len(pkcs1_lines),
        "crafted-tls.txt": len(tls_lines), "crafted-x509.txt": len(x509_lines),
        "keys.txt": len(key_lines)}
    with open(os.path.join(HERE, "oracle-notes.txt"), "w") as f:
        for k, v in counts.items():
            f.write(f"count {k} {v}\n")
        for n in NOTES:
            f.write(n + "\n")
    print("\n".join(NOTES))


if __name__ == "__main__":
    try:
        main()
    except Disagreement as e:
        print(f"oracle disagreement: {e}", file=sys.stderr)
        sys.exit(1)
    finally:
        shutil.rmtree(TMP)
