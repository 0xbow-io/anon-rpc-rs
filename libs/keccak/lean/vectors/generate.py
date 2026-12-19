#!/usr/bin/env python3
"""Writes the known-answer vector files beside this script.

Sources, each named in the file it feeds:
  - the vectors shipped in the oracle crates in ~/.cargo/registry: RustCrypto sha3 0.10.9
    (tests/data/*.blb), tiny-keccak 2.0.2 (tests/*.rs, which carries SP 800-185's cSHAKE and KMAC
    samples) and keccak 0.2.2 (tests/xkcp.rs, XKCP's Keccak-f intermediate values);
  - Keccak-256 values the Ethereum ecosystem quotes, each confirmed against OpenSSL;
  - rate-boundary vectors computed by two implementations that must agree: Python's hashlib on
    OpenSSL 3.2 or later (SHA-3, SHAKE and KECCAK-256) checked against a second Python's hashlib
    or the OpenSSL 4 command line, and the OpenSSL 3 command line's KMAC checked against OpenSSL 4's.

Run with an isolated Homebrew Python, from any directory:
  /opt/homebrew/bin/python3 -I libs/keccak/lean/vectors/generate.py
"""

import glob
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REGISTRY = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")) / "registry" / "src"
SECOND_PYTHON = os.environ.get("KECCAK_SECOND_PYTHON", "/usr/bin/python3")
OPENSSL = os.environ.get("KECCAK_OPENSSL", "/opt/homebrew/opt/openssl@3/bin/openssl")
SECOND_OPENSSL = os.environ.get("KECCAK_SECOND_OPENSSL", "/opt/homebrew/opt/openssl@4/bin/openssl")

# ptn(17^4) = 83,521 bytes is the longest TurboSHAKE pattern the run evaluates.
MAX_TURBOSHAKE_PATTERN = 17 ** 4

# Rates in bytes (FIPS 202 section 6 and SP 800-185 section 3.3).
RATES = {
    "sha3-224": 144, "sha3-256": 136, "sha3-384": 104, "sha3-512": 72,
    "shake128": 168, "shake256": 136, "keccak256": 136,
    "kmac128": 168, "kmac256": 136, "kmacxof128": 168, "kmacxof256": 136,
}


def crate(name):
    hits = sorted(glob.glob(str(REGISTRY / "*" / name)))
    if not hits:
        sys.exit(f"generate: {name} is not in {REGISTRY}; fetch it with cargo")
    return Path(hits[0])


# --- blobby (.blb), the format of RustCrypto's test data ---------------------------------------

def vlq(data, pos):
    b = data[pos]
    val = b & 0x7F
    pos += 1
    if b & 0x80 == 0:
        return val, pos
    for _ in range(4):
        b = data[pos]
        pos += 1
        val = ((val + 1) << 7) + (b & 0x7F)
        if b & 0x80 == 0:
            return val, pos
    raise ValueError("vlq longer than 5 bytes")


def blobby_rows(path, width):
    data = path.read_bytes()
    n, pos = vlq(data, 0)
    dedup = []
    for _ in range(n):
        m, pos = vlq(data, pos)
        dedup.append(data[pos:pos + m])
        pos += m
    blobs = []
    while pos < len(data):
        v, pos = vlq(data, pos)
        if v & 1:
            blobs.append(dedup[v >> 1])
        else:
            blobs.append(data[pos:pos + (v >> 1)])
            pos += v >> 1
    if pos != len(data) or len(blobs) % width:
        raise ValueError(f"{path}: malformed blobby file")
    return [blobs[i:i + width] for i in range(0, len(blobs), width)]


# --- Rust byte-string literals in tiny-keccak's tests ------------------------------------------

def rust_bytes(lit):
    lit = re.sub(r"\\\n\s*", "", lit)
    out = bytearray()
    i = 0
    while i < len(lit):
        c = lit[i]
        if c == "\\":
            e = lit[i + 1]
            if e == "x":
                out.append(int(lit[i + 2:i + 4], 16))
                i += 4
                continue
            out.append({"n": 10, "t": 9, "\\": 92, '"': 34, "0": 0}[e])
            i += 2
            continue
        out.append(ord(c))
        i += 1
    return bytes(out)


def rust_tests(path):
    """Each `#[test] fn` of a tiny-keccak test file as (name, body, {variable: bytes})."""
    text = path.read_text()
    tests = []
    for m in re.finditer(r"#\[test\]\s*fn (\w+)\(\) \{(.*?)\n\}", text, re.S):
        name, body = m.group(1), m.group(2)
        lets = {v: rust_bytes(lit) for v, lit in re.findall(r'let (\w+) = b"((?:[^"\\]|\\.)*)";', body, re.S)}
        tests.append((name, body, lets))
    return tests


def out_len(body):
    return int(re.search(r"let mut output = \[0(?:u8)?; (\d+)\]", body).group(1))


# --- independent implementations for the boundary vectors --------------------------------------

def second_python(exprs):
    """Evaluates `<hashlib name> <message hex or -> <output bytes>` lines in the second Python."""
    script = (
        "import hashlib, sys\n"
        "for line in sys.stdin:\n"
        "    f, m, n = line.split()\n"
        "    h = hashlib.new(f, bytes.fromhex('' if m == '-' else m))\n"
        "    print(h.hexdigest(int(n)) if f.startswith('shake') else h.hexdigest())\n"
    )
    r = subprocess.run([SECOND_PYTHON, "-I", "-c", script], input="\n".join(exprs) + "\n",
                       capture_output=True, text=True, check=True)
    return r.stdout.split()


def openssl_kmac(binary, name, key, msg, s, outlen, xof):
    with tempfile.NamedTemporaryFile() as f:
        f.write(msg)
        f.flush()
        args = [binary, "mac", "-macopt", f"hexkey:{key.hex()}", "-macopt", f"size:{outlen}"]
        if s:
            args += ["-macopt", f"hexcustom:{s.hex()}"]
        if xof:
            args += ["-macopt", "xof:1"]
        r = subprocess.run(args + ["-in", f.name, name], capture_output=True, text=True, check=True)
    return r.stdout.strip().lower()


def pattern(n, seed=0):
    return bytes((i * 151 + 17 + seed) % 256 for i in range(n))


def boundary_lengths(rate):
    return sorted({0, 1, rate - 1, rate, rate + 1, 2 * rate - 1, 2 * rate, 2 * rate + 1})


# --- the files ----------------------------------------------------------------------------------

def write(name, header, lines):
    path = HERE / name
    body = "".join(f"# {h}\n" for h in header) + "\n".join(lines) + "\n"
    path.write_text(body)
    print(f"generate: {name}: {len(lines)} vectors")


def fips202_rustcrypto():
    sha3 = crate("sha3-0.10.9") / "tests" / "data"
    lines = []
    for fn in ("sha3-224", "sha3-256", "sha3-384", "sha3-512"):
        for msg, md in blobby_rows(sha3 / (fn.replace("-", "_") + ".blb"), 2):
            lines.append(f"{fn} msg={msg.hex()} md={md.hex()}")
    for fn in ("shake128", "shake256"):
        for msg, out in blobby_rows(sha3 / f"{fn}.blb", 2):
            lines.append(f"{fn} msg={msg.hex()} out={out.hex()}")
    write("fips202-rustcrypto-sha3.txt", [
        "SHA-3 and SHAKE vectors shipped with RustCrypto sha3 0.10.9 (tests/data/*.blb).",
        "Each message length from 0 to 255 bytes; SHAKE outputs are 512 bytes.",
    ], lines)


def fips202_tiny_keccak():
    tests = crate("tiny-keccak-2.0.2") / "tests"
    lines = []
    sha3 = {"v256": "sha3-256", "v512": "sha3-512"}
    for name, body, lets in rust_tests(tests / "sha3.rs"):
        fn = sha3[re.search(r"Sha3::(v\d+)", body).group(1)]
        updates = re.findall(r'update\((?:b"((?:[^"\\]|\\.)*)"|(\w+))\)', body)
        msg = b"".join(rust_bytes(lit) if lit else lets[var] for lit, var in updates)
        lines.append(f"{fn} msg={msg.hex()} md={lets['expected'].hex()}")
    for name, body, lets in rust_tests(tests / "shake.rs"):
        rounds = int(re.search(r"for _ in 0\.\.(\d+) \{\s*shake\.squeeze", body).group(1))
        size = out_len(body)
        msg = b""
        rep = re.search(r"for _ in 0\.\.(\d+) \{\s*shake\.update\(&\[0x([0-9a-f]{2}); (\d+)\]\);", body)
        if rep:
            msg = bytes([int(rep.group(2), 16)]) * (int(rep.group(1)) * int(rep.group(3)))
        lines.append(f"shake128 msg={msg.hex()} skip={(rounds - 1) * size} out={lets['expected'].hex()}")
    if len(lines) != 8:
        sys.exit(f"generate: tiny-keccak sha3.rs and shake.rs gave {len(lines)} vectors, want 8")
    write("fips202-tiny-keccak.txt", [
        "SHA-3 and SHAKE vectors from tiny-keccak 2.0.2 (tests/sha3.rs, tests/shake.rs).",
        "shake128's skip=480 compares the output's last 32 of 512 bytes, the bytes the test squeezes",
        "last; the second message is SP 800-185's and FIPS 202's 200 bytes of 0xa3.",
    ], lines)


def keccak_p():
    text = (crate("keccak-0.2.2") / "tests" / "xkcp.rs").read_text()
    lines = []
    for m in re.finditer(r"fn keccak_f(\d+)\(\) \{(.*?)\n\}", text, re.S):
        width, body = int(m.group(1)), m.group(2)
        lane_bits = width // 25
        ell = {8: 3, 16: 4, 32: 5, 64: 6}[lane_bits]

        def state(words):
            return b"".join(int(x, 16).to_bytes(lane_bits // 8, "little") for x in words)

        before = state(re.findall(r"0x([0-9A-Fa-f]+)", re.search(r"let before = \[(.*?)\];", body, re.S).group(1)))
        after = state(re.findall(r"0x([0-9A-Fa-f]+)", re.search(r"let after = \[(.*?)\];", body, re.S).group(1)))
        zero = bytes(width // 8)
        lines.append(f"keccak-p l={ell} in={zero.hex()} out={before.hex()}")
        lines.append(f"keccak-p l={ell} in={before.hex()} out={after.hex()}")
    if len(lines) != 8:
        sys.exit(f"generate: keccak 0.2.2 xkcp.rs gave {len(lines)} vectors, want 8")
    write("fips202-keccak-p.txt", [
        "Keccak-f[200], [400], [800] and [1600] applied twice to the zero state: XKCP's",
        "KeccakF-*-IntermediateValues.txt as keccak 0.2.2 ships them (tests/xkcp.rs).",
        "Lane words are written as bytes little-endian, Appendix B.1's order for S[w(5y+x)+z].",
    ], lines)


def fips202_boundaries():
    lines, exprs = [], []
    for fn in ("sha3-224", "sha3-256", "sha3-384", "sha3-512"):
        for n in boundary_lengths(RATES[fn]):
            msg = pattern(n)
            md = hashlib.new(fn.replace("-", "_"), msg).hexdigest()
            lines.append(f"{fn} msg={msg.hex()} md={md}")
            exprs.append(f"{fn.replace('-', '_')} {msg.hex() or '-'} 0")
    for fn in ("shake128", "shake256"):
        rate = RATES[fn]
        for n in boundary_lengths(rate):
            for out in sorted({32, rate - 1, rate, rate + 1, 2 * rate}):
                msg = pattern(n, out)
                got = hashlib.new(fn.replace("shake", "shake_"), msg).hexdigest(out)
                lines.append(f"{fn} msg={msg.hex()} out={got}")
                exprs.append(f"{fn.replace('shake', 'shake_')} {msg.hex() or '-'} {out}")
    check = second_python(exprs)
    for line, theirs in zip(lines, check, strict=True):
        ours = line.rsplit("=", 1)[1]
        if ours != theirs:
            sys.exit(f"generate: the two Pythons disagree on: {line}")
    write("fips202-boundaries.txt", [
        "Rate-boundary messages (0, 1, r-1, r, r+1, 2r-1, 2r, 2r+1 bytes) and, for SHAKE, output",
        f"lengths 32, r-1, r, r+1 and 2r bytes. Computed by {sys.executable} (hashlib on",
        f"{__import__('ssl').OPENSSL_VERSION}) and checked against {SECOND_PYTHON}'s hashlib.",
        "Message bytes are (151 i + 17 + seed) mod 256.",
    ], lines)


def openssl_dgst(binary, name, msg):
    with tempfile.NamedTemporaryFile() as f:
        f.write(msg)
        f.flush()
        r = subprocess.run([binary, "dgst", f"-{name}", "-r", f.name], capture_output=True, text=True,
                           check=True)
    return r.stdout.split()[0].lower()


def keccak256_openssl(msg):
    """Keccak-256 from Python's OpenSSL, checked against the second OpenSSL's command line."""
    ours = hashlib.new("KECCAK-256", msg).hexdigest()
    theirs = openssl_dgst(SECOND_OPENSSL, "KECCAK-256", msg)
    if ours != theirs:
        sys.exit(f"generate: the two OpenSSLs disagree on Keccak-256 of {len(msg)} bytes")
    return ours


def unrep(field):
    """The bytes of a vector field, expanding `rep:<count>:<hex>`."""
    if field.startswith("rep:"):
        _, count, unit = field.split(":")
        return bytes.fromhex(unit) * int(count)
    return bytes.fromhex(field)


# Values the Ethereum ecosystem quotes, each confirmed against OpenSSL before it is written.
ETHEREUM_KNOWN = [
    (b"", "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"),
    (b"abc", "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"),
    (b"The quick brown fox jumps over the lazy dog",
     "4d741b6f1eb29cb2a9b9911c82f56fa8d73b04959d3d9d222895df6c0b28aa15"),
    (b"transfer(address,uint256)", "a9059cbb2ab09eb219583f4a59a5d0623ade346d962bcd4e46b11da047c9049b"),
]


def keccak256_vectors():
    sha3 = crate("sha3-0.10.9") / "tests" / "data"
    lines = []
    for msg, md in blobby_rows(sha3 / "keccak_256.blb", 2):
        lines.append(f"keccak256 msg={msg.hex()} md={md.hex()}")
    for c, name in ((448, "keccak_224"), (768, "keccak_384"), (1024, "keccak_512")):
        for msg, md in blobby_rows(sha3 / f"{name}.blb", 2):
            lines.append(f"keccak-c c={c} msg={msg.hex()} md={md.hex()}")
    for name, body, lets in rust_tests(crate("tiny-keccak-2.0.2") / "tests" / "keccak.rs"):
        msg = bytes(range(1, 6)) if "in_and_out[0..5]" in body else b""
        lines.append(f"keccak256 msg={msg.hex()} md={lets['expected'].hex()}")
    if len(lines) != 8:
        sys.exit(f"generate: the crates' Keccak vectors number {len(lines)}, want 8")
    for msg, md in ETHEREUM_KNOWN:
        if keccak256_openssl(msg) != md:
            sys.exit(f"generate: OpenSSL disagrees with the quoted Keccak-256 of {msg!r}")
        lines.append(f"keccak256 msg={msg.hex()} md={md}")
    write("keccak256-ecosystem.txt", [
        "Keccak-256 as Ethereum uses it, and the submission's other Keccak[c] hashes:",
        "RustCrypto sha3 0.10.9 (tests/data/keccak_*.blb), tiny-keccak 2.0.2 (tests/keccak.rs),",
        "then values the Ethereum ecosystem quotes (empty, abc, the pangram, the ERC-20 transfer",
        "selector's preimage), each confirmed against OpenSSL.",
    ], lines)

    lines = []
    for n in boundary_lengths(RATES["keccak256"]):
        msg = pattern(n)
        lines.append(f"keccak256 msg={msg.hex()} md={keccak256_openssl(msg)}")
    for field in ("rep:1000:" + pattern(10).hex(), "rep:100000:" + pattern(1).hex(), "rep:1000000:61"):
        lines.append(f"keccak256 msg={field} md={keccak256_openssl(unrep(field))}")
    write("keccak256-boundaries.txt", [
        "Keccak-256 at its rate boundaries (0, 1, 135, 136, 137, 271, 272, 273 bytes) and on long",
        "messages (10,000 bytes, 100,000 bytes, a million 'a'). Computed by Python's hashlib",
        f"({__import__('ssl').OPENSSL_VERSION}) and checked against {SECOND_OPENSSL}.",
    ], lines)


def sp800_185_tiny_keccak():
    tests = crate("tiny-keccak-2.0.2") / "tests"
    lines = []
    for name, body, lets in rust_tests(tests / "cshake.rs"):
        v = re.search(r"CShake::(v128|v256)", body).group(1)
        fn = "cshake128" if v == "v128" else "cshake256"
        if name == "test_cshake_as_shake":
            size = out_len(body)
            rounds = int(re.search(r"for _ in 0\.\.(\d+)", body).group(1))
            lines.append(f"{fn} msg= n= s= skip={(rounds - 1) * size} out={lets['expected'].hex()}")
            continue
        expected = lets["expected"][:out_len(body)]
        lines.append(f"{fn} msg={lets['input'].hex()} n={lets['name'].hex()} s={lets['custom'].hex()} "
                     f"out={expected.hex()}")
    for name, body, lets in rust_tests(tests / "kmac.rs"):
        v = re.search(r"Kmac::(v128|v256)", body).group(1)
        fn = ("kmacxof" if "into_xof" in body else "kmac") + v[1:]
        expected = lets["expected"][:out_len(body)]
        lines.append(f"{fn} key={lets['key'].hex()} msg={lets['data'].hex()} s={lets['custom'].hex()} "
                     f"out={expected.hex()}")
    if len(lines) != 17:
        sys.exit(f"generate: tiny-keccak cshake.rs and kmac.rs gave {len(lines)} vectors, want 17")
    write("sp800-185-samples.txt", [
        "SP 800-185's cSHAKE, KMAC and KMACXOF samples (NIST's cSHAKE_samples.pdf, KMAC_samples.pdf",
        "and KMACXOF_samples.pdf) as tiny-keccak 2.0.2 ships them (tests/cshake.rs, tests/kmac.rs),",
        "and cSHAKE128 with N = S = \"\" falling back to SHAKE128 (last 32 of 512 output bytes).",
    ], lines)


def sp800_185_rustcrypto():
    data = crate("sha3-0.10.9") / "tests" / "data"
    lines = []
    for fn in ("cshake128", "cshake256"):
        for s, msg, out in blobby_rows(data / f"{fn}.blb", 3):
            lines.append(f"{fn} msg={msg.hex()} n= s={s.hex()} out={out.hex()}")
    write("sp800-185-rustcrypto-cshake.txt", [
        "cSHAKE vectors shipped with RustCrypto sha3 0.10.9 (tests/data/cshake*.blb): N = \"\",",
        "S empty or 15 bytes, messages of 0 to 255 bytes.",
    ], lines)


def kmac_openssl(fn, key, msg, s, outlen):
    name = "KMAC128" if fn.endswith("128") else "KMAC256"
    xof = fn.startswith("kmacxof")
    ours = openssl_kmac(OPENSSL, name, key, msg, s, outlen, xof)
    theirs = openssl_kmac(SECOND_OPENSSL, name, key, msg, s, outlen, xof)
    if ours != theirs:
        sys.exit(f"generate: the two OpenSSLs disagree on {fn}")
    return ours


def sp800_185_boundaries():
    lines = []
    for fn in ("kmac128", "kmac256", "kmacxof128", "kmacxof256"):
        r = RATES[fn]
        outs = [32, 64, r + 1]
        # newX = bytepad(encode_string(K), r) || X || right_encode(L) ends 3 bytes after X for
        # these output lengths, so X lengths around r - 3 and 2r - 3 cross the rate.
        cases = [(32, n, s) for n in sorted({0, 1, r - 4, r - 3, r - 2, r, 2 * r - 4, 2 * r - 3, 2 * r - 2, 2 * r})
                 for s in (b"", b"My Tagged Application")]
        # encode_string(K) is left_encode(8|K|) || K inside a bytepad of r bytes, so keys of r - 5
        # to r - 3 bytes fill the first block exactly or spill into a second.
        cases += [(k, 16, b"") for k in (4, r - 6, r - 5, r - 4, r - 3, r, 2 * r)]
        for i, (klen, n, s) in enumerate(cases):
            key, msg, out = pattern(klen, 101), pattern(n, i), outs[i % len(outs)]
            lines.append(f"{fn} key={key.hex()} msg={msg.hex()} s={s.hex()} "
                         f"out={kmac_openssl(fn, key, msg, s, out)}")
    write("sp800-185-boundaries.txt", [
        "KMAC and KMACXOF with messages and keys at the rate boundaries of newX and of",
        "bytepad(encode_string(K), r), outputs of 32, 64 and r + 1 bytes. OpenSSL takes keys of",
        "4 to 512 bytes. Computed by",
        f"{OPENSSL} and checked against",
        f"{SECOND_OPENSSL}.",
    ], lines)


def turboshake():
    data = crate("sha3-0.10.9") / "tests" / "data"
    lines = []
    for fn, c in (("turboshake128", 256), ("turboshake256", 512)):
        for d, msg, ptn, out, skip in blobby_rows(data / f"{fn}.blb", 5):
            if ptn:
                n = int.from_bytes(ptn, "big")
                if n > MAX_TURBOSHAKE_PATTERN:
                    continue
                field = f"ptn:{n}"
            else:
                field = msg.hex()
            skip_bytes = int.from_bytes(skip, "big")
            lines.append(f"turboshake c={c} d={d.hex()} msg={field} skip={skip_bytes} out={out.hex()}")
    write("rfc9861-turboshake.txt", [
        "TurboSHAKE128 and TurboSHAKE256 (RFC 9861 section 5's vectors) as RustCrypto sha3 0.10.9",
        "ships them (tests/data/turboshake*.blb): the ecosystem's vectors for Keccak-p[1600, 12].",
        f"Patterns longer than {MAX_TURBOSHAKE_PATTERN:,} bytes (17^5 and 17^6) are left out to keep the",
        "run short; skip=10000 compares bytes 10,000 to 10,031 of the output.",
    ], lines)


def main():
    fips202_rustcrypto()
    fips202_tiny_keccak()
    keccak_p()
    fips202_boundaries()
    keccak256_vectors()
    sp800_185_tiny_keccak()
    sp800_185_rustcrypto()
    sp800_185_boundaries()
    turboshake()


if __name__ == "__main__":
    main()
