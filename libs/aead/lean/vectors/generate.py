#!/usr/bin/env python3
"""Writes the known-answer vector files beside this script.

Sources, each named in the header of the file it feeds:
  - the texts of RFC 8439, draft-irtf-cfrg-xchacha-03, RFC 8448 (rfc-editor.org and
    ietf.org plain text) and FIPS 197 (the 2001 edition for its Appendix A tables and Appendix C
    round traces, the 2023 update for its tables 4 to 6 and Appendix B), and McGrew and Viega's
    "The Galois/Counter Mode of Operation (GCM)" Appendix B (gcm-spec.pdf), the PDFs as macOS
    PDFKit extracts their text (`AEAD_SOURCES`, see `source()`);
  - the vector files shipped in the oracle crates in ~/.cargo/registry: ring 0.16.20 and
    0.17.14, RustCrypto aes-gcm 0.11.1, chacha20poly1305 0.11.0, chacha20 0.10.2, aes 0.9.4
    and ghash 0.6.0;
  - the vector tables of Go's standard library tests (crypto/cipher, crypto/aes), compiled by
    Go itself from the test sources so no literal is re-parsed here;
  - boundary vectors from the standalone oracle crate in ./oracle (RustCrypto and ring, which
    must agree on every line); its output is `oracle.txt`, written by `cargo run` there.

`rfc8452.txt` is not written here: its header says where its lines come from.

Run with an isolated Homebrew Python, from any directory:
  AEAD_SOURCES=<dir with the RFC texts and the PDFs' .txt> \
    /opt/homebrew/bin/python3 -I libs/aead/lean/vectors/generate.py
Go runs with GOTOOLCHAIN=local and GOPROXY=off: it compiles the standard library only. Its
build directory goes under AEAD_SCRATCH (default: the system temporary directory).
"""

import ctypes
import glob
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REGISTRY = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")) / "registry" / "src"
SOURCES = Path(os.environ.get("AEAD_SOURCES", "."))
SCRATCH = os.environ.get("AEAD_SCRATCH")
GO = os.environ.get("AEAD_GO", "/opt/homebrew/opt/go/bin/go")
LIBCRYPTO = os.environ.get("AEAD_LIBCRYPTO", "/opt/homebrew/opt/openssl@3/lib/libcrypto.dylib")


def fail(msg):
    sys.exit(f"generate.py: {msg}")


def check(cond, msg):
    if not cond:
        fail(msg)


def write(name, header, lines):
    if not lines:
        fail(f"{name}: no vectors")
    path = HERE / name
    body = "".join(f"# {h}\n" if h else "#\n" for h in header) + "".join(l + "\n" for l in lines)
    path.write_text(body)
    print(f"{name}: {sum(1 for l in lines if not l.startswith('#'))} lines")


def h(b):
    return b.hex()


def compact(b):
    """A byte string as a field: `seq:<n>` for 0, 1, 2, … and `rep:<n>:<byte>` for one byte
    repeated, when it is long."""
    if len(b) > 64 and b == bytes(i % 256 for i in range(len(b))):
        return f"seq:{len(b)}"
    if len(b) > 64 and len(set(b)) == 1:
        return f"rep:{len(b)}:{b[:1].hex()}"
    return b.hex()


def source(name):
    path = SOURCES / name
    if not path.exists():
        fail(f"set AEAD_SOURCES: {path} not found")
    return path.read_text()


# ---------------------------------------------------------------------------------------------
# Plain-text RFCs: page breaks out, then fields read after their labels

PAGE_BREAK = re.compile(r"^(\S.*\[Page \d+\]|RFC \d{4} {2,}.*|Internet-Draft {2,}.*)$")


def rfc_lines(name):
    return [l.replace("\f", "") for l in source(name).split("\n")
            if not PAGE_BREAK.match(l.replace("\f", ""))]


DUMP = re.compile(r"^\s*(\d{3}):? {1,2}((?:[0-9a-f]{2} ){0,15}[0-9a-f]{2})(?=  |\s*$)")
WORDS = re.compile(r"^\s*\*?[0-9a-f]{8}(?:\s+\*?[0-9a-f]{8}){3}\s*$")
COLONS = re.compile(r"^\s*[0-9a-f]{1,2}(?::[0-9a-f]{0,2})+:?\s*$")
SPACED = re.compile(r"^\s*[0-9A-Fa-f]{2}(?: [0-9A-Fa-f]{2})+\s*$")
PLAIN = re.compile(r"^\s*(?:[0-9a-f]{2})+\s*$")


def find(lines, label, start=0, end=None):
    end = len(lines) if end is None else end
    for i in range(start, end):
        if lines[i].strip() == label:
            return i
    fail(f"label {label!r} not found after line {start + 1}")


def data_after(lines, i):
    """The octets printed after line `i`: an offset dump (which may cross a page break), colon-
    separated octets, space-separated octets, a run of plain hex, or rows of four words."""
    j = i + 1
    while j < len(lines) and not lines[j].strip():
        j += 1
    first = lines[j]
    out = bytearray()
    if DUMP.match(first):
        while True:
            m = DUMP.match(lines[j])
            check(int(m.group(1)) == len(out), f"dump offset at line {j + 1}")
            row = bytes.fromhex(m.group(2).replace(" ", ""))
            out += row
            k = j + 1
            while k < len(lines) and not lines[k].strip():
                k += 1
            if len(row) == 16 and k < len(lines) and DUMP.match(lines[k]) and \
                    int(DUMP.match(lines[k]).group(1)) == len(out):
                j = k
            else:
                return bytes(out)
    for style in (WORDS, COLONS, SPACED, PLAIN):
        if style.match(first):
            text = ""
            while j < len(lines) and style.match(lines[j]):
                text += lines[j]
                j += 1
            return bytes.fromhex(re.sub(r"[\s:*]", "", text))
    fail(f"no data after line {i + 1}: {first!r}")


def words_after(lines, i):
    """The 16 words of a ChaCha state printed after line `i`, as their big-endian octets."""
    b = data_after(lines, i)
    check(len(b) == 64, f"state after line {i + 1} is {len(b)} octets")
    return b


def colon_value(lines, i, label):
    """`label = aa:bb:…` on line `i`, continued over the next lines up to a `.` or `)`."""
    text = lines[i].split(label, 1)[1]
    j = i
    while not re.search(r"[.)]", text):
        j += 1
        text += lines[j]
    text = re.split(r"[.)]", text)[0]
    return bytes.fromhex(re.sub(r"[\s:=(]", "", text))


def serialized(state):
    """Section 2.3's serialization of a state printed as big-endian words."""
    return b"".join(state[i:i + 4][::-1] for i in range(0, 64, 4))


def le_words(b):
    return [int.from_bytes(b[i:i + 4], "little") for i in range(0, len(b), 4)]


# ---------------------------------------------------------------------------------------------
# RFC 8439


def rfc8439_vectors():
    t = rfc_lines("rfc8439.txt")
    sec = {}
    for name in ["2.1.1.", "2.2.1.", "2.3.2.", "2.4.2.", "2.5.2.", "2.6.2.", "2.8.2.", "A.1.",
                 "A.2.", "A.3.", "A.4.", "A.5.", "Appendix B."]:
        sec[name] = next(i for i, l in enumerate(t) if l.startswith(name + "  "))
    out = []

    # 2.1.1: the quarter round on four words.
    s = t[sec["2.1.1."]:sec["2.2.1."]]
    vals = [re.match(r"^\s+([abcd]) = 0x([0-9a-f]{8})$", l) for l in s]
    vals = [(m.group(1), m.group(2)) for m in vals if m]
    check([v[0] for v in vals] == list("abcdabcd"), "2.1.1 layout")
    out.append("# RFC 8439 section 2.1.1")
    out.append(f"chacha-qround a={vals[0][1]} b={vals[1][1]} c={vals[2][1]} d={vals[3][1]} "
               f"out={''.join(v[1] for v in vals[4:])}")

    # 2.2.1: QUARTERROUND(2, 7, 8, 13) on a state.
    a = sec["2.2.1."]
    before = words_after(t, find(t, "Sample ChaCha State", a))
    after = words_after(t, find(t, "After applying QUARTERROUND(2, 7, 8, 13)", a))
    out.append("# RFC 8439 section 2.2.1")
    out.append(f"chacha-qround-state state={h(before)} idx=2,7,8,13 out={h(after)}")

    # 2.3.2: the block function's states and serialized block.
    a = sec["2.3.2."]
    key = colon_value(t, next(i for i in range(a, sec["2.4.2."]) if "Key = " in t[i]), "Key = ")
    nonce = colon_value(t, next(i for i in range(a, sec["2.4.2."]) if "Nonce = " in t[i]),
                        "Nonce = ")
    check(any("Block Count = 1." in l for l in t[a:sec["2.4.2."]]), "2.3.2 block count")
    setup = words_after(t, find(t, "ChaCha state with the key setup.", a))
    rounds = words_after(t, find(t, "ChaCha state after 20 rounds", a))
    final = words_after(t, find(t, "ChaCha state at the end of the ChaCha20 operation", a))
    block = data_after(t, find(t, "Serialized Block:", a))
    out.append("# RFC 8439 section 2.3.2")
    for fn, st in (("chacha-setup", setup), ("chacha-rounds", rounds), ("chacha-block-state", final)):
        out.append(f"{fn} key={h(key)} counter=1 nonce={h(nonce)} state={h(st)}")
    out.append(f"chacha-block key={h(key)} counter=1 nonce={h(nonce)} out={h(block)}")

    # 2.4.2: encryption of the sunscreen text, with both blocks' states and the keystream.
    a, z = sec["2.4.2."], sec["A.1."]
    key = colon_value(t, next(i for i in range(a, z) if "Key = " in t[i]), "Key = ")
    nonce = colon_value(t, next(i for i in range(a, z) if "Nonce = " in t[i]), "Nonce = ")
    check(any("Initial Counter = 1." in l for l in t[a:z]), "2.4.2 counter")
    pt = data_after(t, find(t, "Plaintext Sunscreen:", a))
    st = {}
    for label in ["First block setup:", "Second block setup:", "First block after block operation:",
                  "Second block after block operation:"]:
        st[label] = words_after(t, find(t, label, a))
    ks = data_after(t, find(t, "Keystream:", a))
    ct = data_after(t, find(t, "Ciphertext Sunscreen:", a))
    check(len(pt) == 114 and len(ct) == 114 and len(ks) == 114, "2.4.2 lengths")
    out.append("# RFC 8439 section 2.4.2")
    out.append(f"chacha-setup key={h(key)} counter=1 nonce={h(nonce)} state={h(st['First block setup:'])}")
    out.append(f"chacha-setup key={h(key)} counter=2 nonce={h(nonce)} state={h(st['Second block setup:'])}")
    out.append(f"chacha-block-state key={h(key)} counter=1 nonce={h(nonce)} "
               f"state={h(st['First block after block operation:'])}")
    out.append(f"chacha-block-state key={h(key)} counter=2 nonce={h(nonce)} "
               f"state={h(st['Second block after block operation:'])}")
    out.append(f"chacha20 key={h(key)} counter=1 nonce={h(nonce)} pt={h(bytes(114))} ct={h(ks)}")
    out.append(f"chacha20 key={h(key)} counter=1 nonce={h(nonce)} pt={h(pt)} ct={h(ct)}")

    # 2.5.2: Poly1305 with r, s, the accumulator after each block, and the tag.
    a, z = sec["2.5.2."], sec["2.6.2."]
    km = next(i for i in range(a, z) if "Key Material:" in t[i])
    key = bytes.fromhex(re.sub(r"[\s:]", "", t[km].split("Key Material:")[1] + t[km + 1]))
    check(len(key) == 32, "2.5.2 key")
    s_num = next(re.search(r"s as a 128-bit number: ([0-9a-f]+)", l).group(1) for l in t[a:z]
                 if "s as a 128-bit number" in l)
    r_num = next(re.search(r"Clamped r as a number: ([0-9a-f]+)", l).group(1) for l in t[a:z]
                 if "Clamped r as a number" in l)
    msg = data_after(t, find(t, "Message to be Authenticated:", a))
    accs = [re.search(r"% P = ([0-9a-f]+)$", l).group(1) for l in t[a:z] if re.search(r"% P = ", l)]
    check(len(accs) == 3 and len(msg) == 34, "2.5.2 trace")
    tag = bytes.fromhex(next(l for l in t[a:z] if l.strip().startswith("Tag:")).split("Tag:")[1]
                        .replace(":", "").strip())
    out.append("# RFC 8439 section 2.5.2")
    out.append(f"poly1305-r key={h(key)} r={r_num}")
    out.append(f"poly1305-s key={h(key)} s={s_num}")
    for n, acc in zip([16, 32, 34], accs):
        out.append(f"poly1305-acc key={h(key)} msg={h(msg[:n])} acc={acc}")
    out.append(f"poly1305 key={h(key)} msg={h(msg)} tag={h(tag)}")

    # 2.6.2: the one-time key.
    a, z = sec["2.6.2."], sec["2.8.2."]
    key = data_after(t, find(t, "Key:", a))
    nonce = data_after(t, find(t, "Nonce:", a))
    setup = words_after(t, find(t, "The ChaCha state setup with key, nonce, and block counter zero:", a))
    rounds = words_after(t, find(t, "The ChaCha state after 20 rounds:", a))
    otk = data_after(t, find(t, "Output bytes:", a))
    out.append("# RFC 8439 section 2.6.2")
    out.append(f"chacha-setup key={h(key)} counter=0 nonce={h(nonce)} state={h(setup)}")
    # The state printed "after 20 rounds" already has the input added (section 2.3's last
    # step): its serialization is the output bytes.
    check(serialized(rounds)[:32] == otk, "2.6.2 state")
    out.append("# The state printed after 20 rounds, with the input state added")
    out.append(f"chacha-block-state key={h(key)} counter=0 nonce={h(nonce)} state={h(rounds)}")
    out.append(f"poly1305-keygen key={h(key)} nonce={h(nonce)} otk={h(otk)}")

    # 2.8.2: the AEAD with sender constant and IV, and every intermediate value it prints.
    a, z = sec["2.8.2."], sec["A.1."]
    pt = data_after(t, find(t, "Plaintext:", a))
    aad = data_after(t, find(t, "AAD:", a))
    key = data_after(t, find(t, "Key:", a))
    iv = data_after(t, find(t, "IV:", a))
    constant = data_after(t, find(t, "32-bit fixed-common part:", a))
    nonce = constant + iv
    setup = words_after(t, find(t, "Setup for generating Poly1305 one-time key (sender id=7):", a))
    after = words_after(t, find(t, "After generating Poly1305 one-time key:", a))
    otk = data_after(t, find(t, "Poly1305 Key:", a))
    r_num = next(re.search(r"Poly1305 r = +([0-9a-f]+)", l).group(1) for l in t[a:z] if "Poly1305 r =" in l)
    s_num = next(re.search(r"Poly1305 s = +([0-9a-f]+)", l).group(1) for l in t[a:z] if "Poly1305 s =" in l)
    ks = data_after(t, find(t, "keystream bytes:", a))
    ct = data_after(t, find(t, "Ciphertext:", a))
    macdata = data_after(t, find(t, "AEAD Construction for Poly1305:", a))
    tag = data_after(t, find(t, "Tag:", a))
    check(len(ks) == len(pt) == len(ct) == 114 and len(tag) == 16, "2.8.2 lengths")
    out.append("# RFC 8439 section 2.8.2")
    out.append(f"chacha-setup key={h(key)} counter=0 nonce={h(nonce)} state={h(setup)}")
    out.append(f"chacha-block-state key={h(key)} counter=0 nonce={h(nonce)} state={h(after)}")
    out.append(f"poly1305-keygen key={h(key)} nonce={h(nonce)} otk={h(otk)}")
    out.append(f"poly1305-r key={h(otk)} r={r_num}")
    out.append(f"poly1305-s key={h(otk)} s={s_num}")
    out.append(f"chacha20 key={h(key)} counter=1 nonce={h(nonce)} pt={h(bytes(len(ks)))} ct={h(ks)}")
    out.append(f"chacha-aead-macdata aad={h(aad)} ct={h(ct)} data={h(macdata)}")
    out.append(f"poly1305 key={h(otk)} msg={h(macdata)} tag={h(tag)}")
    out.append(f"chacha-aead-seal key={h(key)} constant={h(constant)} iv={h(iv)} aad={h(aad)} "
               f"pt={h(pt)} out={h(ct + tag)}")
    out.append(f"chacha-aead-open key={h(key)} constant={h(constant)} iv={h(iv)} aad={h(aad)} "
               f"ct={h(ct)} tag={h(tag)} pt={h(pt)}")
    out.append(f"aead-seal alg=chacha20-poly1305 key={h(key)} nonce={h(nonce)} aad={h(aad)} "
               f"pt={h(pt)} out={h(ct + tag)}")
    out.append(f"aead-open alg=chacha20-poly1305 key={h(key)} nonce={h(nonce)} aad={h(aad)} "
               f"ct={h(ct + tag)} pt={h(pt)}")

    def cases(a, z):
        starts = [i for i in range(a, z) if re.match(r"^\s+Test Vector #\d+:", t[i])]
        return [(int(re.search(r"#(\d+)", t[i]).group(1)), i, j)
                for i, j in zip(starts, starts[1:] + [z])]

    def label(i, z, *names):
        for n in names:
            for k in range(i, z):
                if t[k].strip() == n:
                    return k
        fail(f"none of {names} after line {i + 1}")

    def scalar(i, z, name):
        for k in range(i, z):
            m = re.match(rf"^\s+{name} = (\d+)$", t[k])
            if m:
                return int(m.group(1))
        fail(f"{name} not found after line {i + 1}")

    # A.1: block function.
    cs = cases(sec["A.1."], sec["A.2."])
    check([c[0] for c in cs] == [1, 2, 3, 4, 5], "A.1 has five vectors")
    for n, i, z in cs:
        key = data_after(t, label(i, z, "Key:"))
        nonce = data_after(t, label(i, z, "Nonce:"))
        ctr = scalar(i, z, "Block Counter")
        final = words_after(t, label(i, z, "ChaCha state at the end"))
        ks = data_after(t, label(i, z, "Keystream:"))
        out.append(f"# RFC 8439 appendix A.1 test vector #{n}")
        out.append(f"chacha-block-state key={h(key)} counter={ctr} nonce={h(nonce)} state={h(final)}")
        out.append(f"chacha-block key={h(key)} counter={ctr} nonce={h(nonce)} out={h(ks)}")

    # A.2: encryption.
    cs = cases(sec["A.2."], sec["A.3."])
    check([c[0] for c in cs] == [1, 2, 3], "A.2 has three vectors")
    for n, i, z in cs:
        key = data_after(t, label(i, z, "Key:"))
        nonce = data_after(t, label(i, z, "Nonce:"))
        ctr = scalar(i, z, "Initial Block Counter")
        pt = data_after(t, label(i, z, "Plaintext:"))
        ct = data_after(t, label(i, z, "Ciphertext:"))
        check(len(pt) == len(ct), f"A.2 #{n} lengths")
        out.append(f"# RFC 8439 appendix A.2 test vector #{n}")
        out.append(f"chacha20 key={h(key)} counter={ctr} nonce={h(nonce)} pt={h(pt)} ct={h(ct)}")

    # A.3: Poly1305, #1 to #4 as dumps, #5 to #11 as R, S, data and tag.
    cs = cases(sec["A.3."], sec["A.4."])
    check([c[0] for c in cs] == list(range(1, 12)), "A.3 has eleven vectors")
    for n, i, z in cs:
        if n <= 4:
            key = data_after(t, label(i, z, "One-time Poly1305 Key:"))
            msg = data_after(t, label(i, z, "Text to MAC:"))
            tag = data_after(t, label(i, z, "Tag:"))
        else:
            key = data_after(t, label(i, z, "R:")) + data_after(t, label(i, z, "S:"))
            msg = data_after(t, label(i, z, "data:"))
            tag = data_after(t, label(i, z, "tag:"))
        check(len(key) == 32 and len(tag) == 16, f"A.3 #{n} lengths")
        out.append(f"# RFC 8439 appendix A.3 test vector #{n}")
        out.append(f"poly1305 key={h(key)} msg={h(msg)} tag={h(tag)}")

    # A.4: key generation.
    cs = cases(sec["A.4."], sec["A.5."])
    check([c[0] for c in cs] == [1, 2, 3], "A.4 has three vectors")
    for n, i, z in cs:
        key = data_after(t, label(i, z, "The ChaCha20 Key:", "The ChaCha20 Key"))
        nonce = data_after(t, label(i, z, "The nonce:"))
        otk = data_after(t, label(i, z, "Poly1305 one-time key:"))
        out.append(f"# RFC 8439 appendix A.4 test vector #{n}")
        out.append(f"poly1305-keygen key={h(key)} nonce={h(nonce)} otk={h(otk)}")

    # A.5: decryption with its intermediate values.
    a, z = sec["A.5."], sec["Appendix B."]
    key = data_after(t, label(a, z, "The ChaCha20 Key"))
    ct = data_after(t, label(a, z, "Ciphertext:"))
    nonce = data_after(t, label(a, z, "The nonce:"))
    aad = data_after(t, label(a, z, "The AAD:"))
    tag = data_after(t, label(a, z, "Received Tag:"))
    setup = words_after(t, label(a, z, "ChaCha state with key setup"))
    rounds = words_after(t, label(a, z, "ChaCha state after 20 rounds"))
    outb = data_after(t, label(a, z, "out bytes:"))
    otk = data_after(t, label(a, z, "Poly1305 one-time key:"))
    macdata = data_after(t, label(a, z, "Poly1305 Input:"))
    calc = data_after(t, label(a, z, "Calculated Tag:"))
    pt = data_after(t, label(a, z, "Plaintext::"))
    check(calc == tag and outb == otk and len(pt) == len(ct) == 265, "A.5 values")
    out.append("# RFC 8439 appendix A.5")
    out.append(f"chacha-setup key={h(key)} counter=0 nonce={h(nonce)} state={h(setup)}")
    check(serialized(rounds)[:32] == otk, "A.5 state")
    out.append("# The state printed after 20 rounds, with the input state added, as in 2.6.2")
    out.append(f"chacha-block-state key={h(key)} counter=0 nonce={h(nonce)} state={h(rounds)}")
    out.append(f"poly1305-keygen key={h(key)} nonce={h(nonce)} otk={h(otk)}")
    out.append(f"chacha-aead-macdata aad={h(aad)} ct={h(ct)} data={h(macdata)}")
    out.append(f"poly1305 key={h(otk)} msg={h(macdata)} tag={h(calc)}")
    out.append(f"chacha-aead-open key={h(key)} nonce={h(nonce)} aad={h(aad)} ct={h(ct)} "
               f"tag={h(tag)} pt={h(pt)}")
    out.append(f"chacha-aead-seal key={h(key)} nonce={h(nonce)} aad={h(aad)} pt={h(pt)} "
               f"out={h(ct + tag)}")
    return out


# ---------------------------------------------------------------------------------------------
# draft-irtf-cfrg-xchacha-03


def xchacha_vectors():
    t = rfc_lines("draft-irtf-cfrg-xchacha-03.txt")
    sec = {}
    for name in ["2.2.1.", "2.3.", "A.1.", "A.2.", "A.2.1.", "A.2.2.", "A.3.", "A.3.1.",
                 "A.3.2.", "A.3.2.1.", "A.3.2.2.", "Author's Address"]:
        sec[name] = next(i for i, l in enumerate(t) if l.startswith(name + ("  " if name[0] != "A" or "." in name else "")))
    out = []
    a, z = sec["2.2.1."], sec["2.3."]
    key = colon_value(t, next(i for i in range(a, z) if "Key = " in t[i]), "Key = ")
    nonce = colon_value(t, next(i for i in range(a, z) if "Nonce = " in t[i]), "Nonce = ")
    setup_i = next(i for i in range(a, z) if "After setting up the HChaCha state" in t[i])
    rounds_i = next(i for i in range(a, z) if "After running 20 rounds" in t[i])
    rounds_i = next(i for i in range(rounds_i, z) if "the HChaCha state looks like this:" in t[i])
    sub_i = next(i for i in range(a, z) if "resulting in the following 256-bit key:" in t[i])
    setup = words_after(t, setup_i)
    rounds = words_after(t, rounds_i)
    sub = data_after(t, sub_i)
    check(len(sub) == 32, "2.2.1 subkey")
    # The HChaCha20 state is ChaCha20's with the nonce's first four octets as the counter word.
    ctr = int.from_bytes(nonce[:4], "little")
    out.append("# draft-irtf-cfrg-xchacha-03 section 2.2.1 (the setup and rounds as ChaCha20's state with")
    out.append("# the 16-octet nonce's first word in the block counter)")
    out.append(f"chacha-setup key={h(key)} counter={ctr} nonce={h(nonce[4:])} state={h(setup)}")
    out.append(f"chacha-rounds key={h(key)} counter={ctr} nonce={h(nonce[4:])} state={h(rounds)}")
    out.append(f"xchacha-hchacha key={h(key)} nonce={h(nonce)} out={h(sub)}")

    def aead(a, z, title):
        pt = data_after(t, find(t, "Plaintext:", a, z))
        aad = data_after(t, find(t, "AAD:", a, z))
        key = data_after(t, find(t, "Key:", a, z))
        iv = data_after(t, find(t, "IV:", a, z))
        fixed = data_after(t, find(t, "32-bit fixed-common part:", a, z))
        otk = data_after(t, find(t, "Poly1305 Key:", a, z))
        ct = data_after(t, find(t, "Ciphertext:", a, z))
        tag = data_after(t, find(t, "Tag:", a, z))
        check(fixed == bytes(4) and len(iv) == 24 and len(pt) == len(ct), f"{title} values")
        sub = None
        out.append(f"# draft-irtf-cfrg-xchacha-03 {title}")
        out.append(f"xchacha-aead-seal key={h(key)} nonce={h(iv)} aad={h(aad)} pt={h(pt)} out={h(ct + tag)}")
        out.append(f"xchacha-aead-open key={h(key)} nonce={h(iv)} aad={h(aad)} ct={h(ct)} tag={h(tag)} pt={h(pt)}")
        return key, iv, otk

    def stream(a, z, title):
        ctr = next(int(re.match(r"^\s+Counter: (\d+)$", t[i]).group(1)) for i in range(a, z)
                   if re.match(r"^\s+Counter: \d+$", t[i]))
        pi = next((i for i in range(a, z) if t[i].strip() == "Plaintext:"), None)
        pt = data_after(t, pi if pi is not None else next(i for i in range(a, z) if re.match(r"^\s+Counter: ", t[i])))
        key = data_after(t, find(t, "Key:", a, z))
        iv = data_after(t, find(t, "IV:", a, z))
        ks = data_after(t, find(t, "Keystream:", a, z))
        ct = data_after(t, find(t, "Ciphertext:", a, z))
        check(len(pt) == len(ct) and len(ks) >= len(pt), f"{title} lengths")
        out.append(f"# draft-irtf-cfrg-xchacha-03 {title}")
        out.append(f"xchacha20 key={h(key)} counter={ctr} nonce={h(iv)} pt={h(bytes(len(ks)))} ct={h(ks)}")
        out.append(f"xchacha20 key={h(key)} counter={ctr} nonce={h(iv)} pt={h(pt)} ct={h(ct)}")

    aead(sec["A.1."], sec["A.2."], "appendix A.1")
    stream(sec["A.2.1."], sec["A.2.2."], "appendix A.2.1")
    stream(sec["A.2.2."], sec["A.3."], "appendix A.2.2")
    aead(sec["A.3.1."], sec["A.3.2."], "appendix A.3.1")
    stream(sec["A.3.2.1."], sec["A.3.2.2."], "appendix A.3.2.1")
    stream(sec["A.3.2.2."], sec["Author's Address"], "appendix A.3.2.2")
    return out



# ---------------------------------------------------------------------------------------------
# FIPS 197


def fips197_vectors():
    upd = source("NIST.FIPS.197-upd1.txt").split("\n")
    old = source("NIST.FIPS.197-2001.txt").split("\n")
    out = []

    # Tables 4 and 6 print column y of every row x in turn: token k is the entry for {xy} with
    # y = k // 16 and x = k % 16.
    def table(title):
        i = next(k for k, l in enumerate(upd) if l.startswith(title))
        while upd[i].strip() != "x":
            i += 1
        labels = [upd[i + 1 + k].strip() for k in range(16)]
        check(labels == list("0123456789abcdef"), f"{title} row labels")
        toks = upd[i + 17:i + 17 + 256]
        check(all(re.fullmatch(r"[0-9a-f]{2}", x.strip()) for x in toks), f"{title} entries")
        table = [0] * 256
        for k, x in enumerate(toks):
            table[16 * (k % 16) + k // 16] = int(x, 16)
        return bytes(table)

    sbox = table("Table 4. SBOX()")
    inv = table("Table 6. INVSBOX()")
    check(all(inv[sbox[b]] == b for b in range(256)), "Tables 4 and 6 are not inverses")
    i = next(k for k, l in enumerate(upd) if l.startswith("Table 5. Round constants"))
    rows = [re.findall(r"(\d+) \[([0-9a-f]{2}),00,00,00\]", l) for l in upd[i + 2:i + 7]]
    rcon = dict((int(j), int(v, 16)) for r in rows for j, v in r)
    check(sorted(rcon) == list(range(1, 11)), "Table 5")
    out.append("# FIPS 197 (2023 update) tables 4, 5 and 6")
    out.append(f"constant name=sbox bytes={h(sbox)}")
    out.append(f"constant name=invsbox bytes={h(inv)}")
    out.append(f"constant name=rcon bytes={h(bytes(rcon[j] for j in range(1, 11)))}")

    # Appendix A: each key's expansion row by row, from the 2001 edition, whose table text
    # PDFKit keeps in rows; the 2023 update's rows that survive extraction must agree.
    def expansions(lines, titles, end):
        starts = [max(k for k, l in enumerate(lines) if l.startswith(t)) for t in titles]
        stop = next(k for k, l in enumerate(lines) if l.startswith(end) and k > starts[-1])
        res = []
        for a, z in zip(starts, starts[1:] + [stop]):
            ki = next(k for k in range(a, z) if "Key = " in lines[k])
            ke = next(k for k in range(ki, z) if lines[k].startswith("for Nk"))
            key = bytes.fromhex("".join(re.findall(r"\b[0-9a-f]{2}\b",
                                                   " ".join(lines[ki:ke]).split("Key = ")[1])))
            table = {}
            for l in lines[a:z]:
                m = re.fullmatch(r"(\d{1,2}) ([0-9a-f]{8})((?: [0-9a-f]{8})+)", l.strip())
                if m:
                    table[int(m.group(1))] = (m.group(2), m.group(3).split())
            res.append((key, table))
        return res

    old_x = expansions(old, ["A.1 Expansion of a 128-bit", "A.2 Expansion of a 192-bit",
                             "A.3 Expansion of a 256-bit"], "Appendix B")
    upd_x = expansions(upd, ["A.1 Expansion of a 128-bit", "A.2 Expansion of a 192-bit",
                             "A.3 Expansion of a 256-bit"], "Appendix B")
    for (k1, t1), (k2, t2), nk in zip(old_x, upd_x, (4, 6, 8)):
        # PDFKit reads the 2023 update's two-line A.2 key a column at a time.
        half = len(k1) // 2
        across = bytes(x for pair in zip(k1[:half], k1[half:]) for x in pair)
        check(k2 in (k1, across) and len(k1) == 4 * nk, f"appendix A key for Nk={nk}")
        check(all(t1.get(i) == r for i, r in t2.items()), f"appendix A rows for Nk={nk} disagree")
        nr = nk + 6
        check(sorted(t1) == list(range(nk, 4 * (nr + 1))), f"appendix A rows for Nk={nk}")
        w = [k1[4 * i:4 * i + 4].hex() for i in range(nk)]
        out.append(f"# FIPS 197 appendix A.{nk // 2 - 1}: Nk = {nk}, rows from the 2001 edition, "
                   f"{len(t2)} of them also read from the 2023 update")
        for i in range(nk, 4 * (nr + 1)):
            temp, rest = t1[i]
            check(temp == w[i - 1] and rest[-2] == w[i - nk], f"appendix A row {i} for Nk={nk}")
            if i % nk == 0:
                check(len(rest) == 6 and int(rest[2][:2], 16) == rcon[i // nk], f"row {i} Rcon")
            w.append(rest[-1])
            out.append(f"aes-keyexp key={h(k1)} i={i} w={rest[-1]}")
        out.append(f"aes-keyexp key={h(k1)} w={''.join(w)}")

    # Appendix B: the AES-128 example, its states printed as 4x4 matrices (row r holds bytes
    # r, r + 4, r + 8, r + 12).
    a = next(k for k, l in enumerate(upd) if l.startswith("Appendix B — Cipher Example") and k > 1000)
    z = next(k for k, l in enumerate(upd) if l.startswith("Appendix C — Example Vectors") and k > a)
    inp = bytes.fromhex(next(l for l in upd[a:z] if l.startswith("Input = ")).split("=")[1])
    key = bytes.fromhex(next(l for l in upd[a:z] if l.startswith("Key = ")).split("=")[1])
    rows = [l.split() for l in upd[a:z] if re.fullmatch(r"[0-9a-f]{2}( [0-9a-f]{2}){3}", l.strip())]
    check(len(rows) % 4 == 0, "appendix B rows")
    mats = []
    for m in range(len(rows) // 4):
        b = bytearray(16)
        for r in range(4):
            for c in range(4):
                b[r + 4 * c] = int(rows[4 * m + r][c], 16)
        mats.append(bytes(b))
    # input, round key 0, then per round start, s_box, s_row, m_col (not in round 10), round
    # key; then the output.
    steps = [(0, "input"), (0, "k_sch")]
    for r in range(1, 11):
        steps += [(r, "start"), (r, "s_box"), (r, "s_row")] + ([(r, "m_col")] if r < 10 else []) + \
                 [(r, "k_sch")]
    steps.append((10, "output"))
    check(len(mats) == len(steps), f"appendix B has {len(mats)} states, not {len(steps)}")
    check(mats[0] == inp and mats[1] == key, "appendix B input and key")
    out.append("# FIPS 197 (2023 update) appendix B")
    for (r, step), m in zip(steps, mats):
        out.append(f"aes-trace mode=cipher key={h(key)} in={h(inp)} round={r} step={step} value={h(m)}")
    out.append(f"aes-encrypt key={h(key)} in={h(inp)} out={h(mats[-1])}")

    # Appendix C of the 2001 edition: every round of the three ciphers for each key size.
    starts = [next(k for k, l in enumerate(old) if l.startswith(f"C.{n} AES-") and k > 1800)
              for n in (1, 2, 3)]
    stop = next(k for k, l in enumerate(old) if l.startswith("Appendix D") and k > starts[-1])
    for n, a, z in zip((1, 2, 3), starts, starts[1:] + [stop]):
        pt = bytes.fromhex(next(l for l in old[a:z] if l.startswith("PLAINTEXT:")).split(":")[1])
        key = bytes.fromhex(next(l for l in old[a:z] if l.startswith("KEY:")).split(":")[1])
        modes = {"CIPHER (ENCRYPT):": "cipher", "INVERSE CIPHER (DECRYPT):": "inv",
                 "EQUIVALENT INVERSE CIPHER (DECRYPT):": "eqinv"}
        mode = None
        trace = {"cipher": [], "inv": [], "eqinv": []}
        for l in old[a:z]:
            if l.strip() in modes:
                mode = modes[l.strip()]
            m = re.fullmatch(r"round\[\s*(\d+)\]\.(\w+) ([0-9a-f]{32})", l.strip())
            if m:
                trace[mode].append((int(m.group(1)), m.group(2), bytes.fromhex(m.group(3))))
        nr = {1: 10, 2: 12, 3: 14}[n]
        # Per round: cipher start, s_box, s_row, m_col, k_sch (no m_col in the last); inverse
        # istart, is_row, is_box, ik_sch, ik_add; equivalent inverse istart, is_box, is_row,
        # im_col, ik_sch (no im_col in the last); plus the ends.
        want = {"cipher": 2 + 5 * nr - 1 + 1, "inv": 2 + 5 * nr - 1 + 1, "eqinv": 2 + 5 * nr - 1 + 1}
        out.append(f"# FIPS 197 (2001) appendix C.{n}")
        for mode in ("cipher", "inv", "eqinv"):
            tr = trace[mode]
            check(len(tr) == want[mode], f"C.{n} {mode}: {len(tr)} steps, not {want[mode]}")
            src = pt if mode == "cipher" else trace["cipher"][-1][2]
            check(tr[0][2] == src, f"C.{n} {mode} input")
            for r, step, v in tr:
                out.append(f"aes-trace mode={mode} key={h(key)} in={h(src)} round={r} step={step} value={h(v)}")
        ct = trace["cipher"][-1][2]
        check(trace["inv"][-1][2] == pt and trace["eqinv"][-1][2] == pt, f"C.{n} outputs")
        out.append(f"aes-encrypt key={h(key)} in={h(pt)} out={h(ct)}")
        out.append(f"aes-decrypt key={h(key)} in={h(ct)} out={h(pt)}")
        out.append(f"aes-eqdecrypt key={h(key)} in={h(ct)} out={h(pt)}")
    return out


# ---------------------------------------------------------------------------------------------
# McGrew and Viega, "The Galois/Counter Mode of Operation (GCM)", Appendix B

GCM_LABEL = re.compile(r"^(K|P|A|IV|H|C|T|N\d+|Y\d+|X\d+|E\(K, Y\d+\)|len\(A\)\|\|len\(C\)|"
                       r"len\(\{\}\)\|\|len\(IV \)|GHASH\(H, A, C\))(?: ([0-9a-f]+))?$")


def gcm_paper_cases():
    """The eighteen cases as {variable: octets}. PDFKit keeps most rows as `label value`, a value
    continued on the next lines; where it splits a table into its label column and then its
    value column, the values go to the waiting labels in order; a label still waiting when the
    next `label value` row comes has the empty value."""
    lines = source("gcm-spec.txt").split("\n")
    a = next(k for k, l in enumerate(lines) if l.startswith("B AES Test Vectors"))
    cases, cur, pending, last = [], None, [], None
    for l in lines[a:]:
        l = re.sub(r"^Test Case \d+ ?", "", l.strip())
        if l in ("Variable Value", "Variable"):
            cur, pending, last = {}, [], None
            cases.append(cur)
            continue
        if cur is None or not l:
            continue
        m = GCM_LABEL.match(l)
        if m:
            name, value = m.group(1), m.group(2)
            check(name not in cur and name not in pending, f"case {len(cases)}: {name} twice")
            if value is None:
                pending.append(name)
            else:
                for p in pending:
                    cur[p] = b""
                pending = []
                cur[name] = bytes.fromhex(value)
                last = name
        elif re.fullmatch(r"(?:[0-9a-f]{2}){2,}", l):
            if pending:
                last = pending.pop(0)
                cur[last] = bytes.fromhex(l)
            else:
                check(last is not None, f"case {len(cases)}: a value with no variable")
                cur[last] += bytes.fromhex(l)
    check(len(cases) == 18, f"{len(cases)} cases, not 18")
    for n, c in enumerate(cases, 1):
        c.setdefault("A", b"")
        for p in pending:
            c[p] = b""
        for v in ("K", "P", "IV", "H", "Y0", "C", "T", "GHASH(H, A, C)"):
            check(v in c, f"case {n}: no {v}")
    return cases


def gcm_blocks(a, c):
    """The GHASH input of section 7.1 step 5: A, C, each padded to blocks, and their lengths."""
    pad = lambda x: x + bytes(-len(x) % 16)
    return pad(a) + pad(c) + (8 * len(a)).to_bytes(8, "big") + (8 * len(c)).to_bytes(8, "big")


def gcm_paper_vectors(ring_gcm):
    out = []
    for n, c in enumerate(gcm_paper_cases(), 1):
        k, iv, pt, aad, ct, tag, hk = c["K"], c["IV"], c["P"], c["A"], c["C"], c["T"], c["H"]
        check(len(k) == {1: 16, 7: 24, 13: 32}[(n - 1) // 6 * 6 + 1], f"case {n}: key length")
        key = f"key={h(k)}"
        out.append(f"# Test Case {n}")
        out.append(f"gcm-h {key} h={h(hk)}")
        out.append(f"gcm-j0 {key} iv={h(iv)} j0={h(c['Y0'])}")
        if len(iv) != 12:
            x = iv + bytes(-len(iv) % 16) + bytes(8) + (8 * len(iv)).to_bytes(8, "big")
            check(x[-16:] == c["len({})||len(IV )"], f"case {n}: len({{}})||len(IV)")
            ns = sorted((int(v[1:]), c[v]) for v in c if re.fullmatch(r"N\d+", v))
            check([i for i, _ in ns] == list(range(1, len(x) // 16)), f"case {n}: N_i")
            for i, v in ns:
                out.append(f"ghash h={h(hk)} x={h(x[:16 * i])} y={h(v)}")
            out.append(f"ghash h={h(hk)} x={h(x)} y={h(c['Y0'])}")
        ys = sorted(int(v[1:]) for v in c if re.fullmatch(r"Y\d+", v))
        check(ys == list(range(len(ys))) and len(ys) == 1 + (len(pt) + 15) // 16, f"case {n}: Y_i")
        for i in ys:
            if i:
                prev = c[f"Y{i - 1}"]
                inc = prev[:12] + ((int.from_bytes(prev[12:], "big") + 1) % 2 ** 32).to_bytes(4, "big")
                check(c[f"Y{i}"] == inc, f"case {n}: Y{i} is not inc32(Y{i - 1})")
            out.append(f"aes-encrypt {key} in={h(c[f'Y{i}'])} out={h(c[f'E(K, Y{i})'])}")
        x = gcm_blocks(aad, ct)
        check(x[-16:] == c["len(A)||len(C)"], f"case {n}: len(A)||len(C)")
        xs = sorted((int(v[1:]), c[v]) for v in c if re.fullmatch(r"X\d+", v))
        check([i for i, _ in xs] == list(range(1, len(x) // 16)), f"case {n}: X_i")
        for i, v in xs:
            out.append(f"ghash h={h(hk)} x={h(x[:16 * i])} y={h(v)}")
        out.append(f"ghash h={h(hk)} x={h(x)} y={h(c['GHASH(H, A, C)'])}")
        if len(k) != 24:
            check((k, iv, pt, aad, ct, tag) in ring_gcm, f"case {n} is not in ring's vectors")
        out.append(f"gcm-ae {key} iv={h(iv)} aad={h(aad)} pt={h(pt)} ct={h(ct)} tag={h(tag)}")
        out.append(f"gcm-ad {key} iv={h(iv)} aad={h(aad)} ct={h(ct)} tag={h(tag)} pt={h(pt)}")
    return out


# ---------------------------------------------------------------------------------------------
# The oracle crates' vector files


def crate(name):
    hits = sorted(glob.glob(str(REGISTRY / "*" / name)))
    if not hits:
        fail(f"{name} not in the cargo registry")
    return Path(hits[0])


def ring_cases(path):
    """ring's test files: `NAME = value` lines, cases apart by blank lines, values hex or a
    quoted string."""
    cases, cur = [], {}
    for l in Path(path).read_text().split("\n") + [""]:
        l = l.strip()
        if l.startswith("#"):
            continue
        if not l:
            if cur:
                cases.append(cur)
                cur = {}
            continue
        k, v = (x.strip() for x in l.split("=", 1))
        if v.startswith('"'):
            check(v.endswith('"') and len(v) >= 2, f"{path}: bad string {v}")
            cur[k] = v[1:-1].encode()
        elif k == "FAILS" or k == "Ctr":
            cur[k] = v
        else:
            cur[k] = bytes.fromhex(v)
    return cases


def ring_vectors():
    out, gcm = [], set()
    r16, r17 = crate("ring-0.16.20"), crate("ring-0.17.14")
    files = [("aead_aes_128_gcm_tests.txt", "aes-128-gcm", 75, 5),
             ("aead_aes_256_gcm_tests.txt", "aes-256-gcm", 67, 2),
             ("aead_chacha20_poly1305_tests.txt", "chacha20-poly1305", 67, 1)]
    for name, alg, count, fails in files:
        cases = ring_cases(r16 / "tests" / name)
        check(len(cases) == count, f"ring {name}: {len(cases)} cases, not {count}")
        check(sum("FAILS" in c for c in cases) == fails, f"ring {name}: FAILS count")
        out.append(f"# ring 0.16.20 tests/{name}")
        for c in cases:
            k, n, p, a, ct, t = c["KEY"], c["NONCE"], c["IN"], c["AD"], c["CT"], c["TAG"]
            check(c.get("FAILS", "WRONG_NONCE_LENGTH") == "WRONG_NONCE_LENGTH", f"ring {name}: FAILS")
            ok = len(n) == 12
            if alg.startswith("aes"):
                gcm.add((k, n, p, a, ct, t))
            if alg.startswith("aes") and not ok:
                # SP 800-38D takes any IV length; RFC 5116's AEAD_AES_*_GCM take 12 octets only.
                out.append(f"gcm-ae key={h(k)} iv={h(n)} aad={h(a)} pt={h(p)} ct={h(ct)} tag={h(t)}")
                out.append(f"gcm-ad key={h(k)} iv={h(n)} aad={h(a)} ct={h(ct)} tag={h(t)} pt={h(p)}")
            out.append(f"aead-seal alg={alg} key={h(k)} nonce={h(n)} aad={h(a)} pt={h(p)} "
                       f"out={h(ct + t) if ok else 'error'}")
            out.append(f"aead-open alg={alg} key={h(k)} nonce={h(n)} aad={h(a)} ct={h(ct + t)} "
                       f"pt={h(p) if ok else 'error'}")
            check(ok == ("FAILS" not in c), f"ring {name}: nonce length and FAILS disagree")
    cases = ring_cases(r16 / "src" / "aead" / "chacha_tests.txt")
    check(len(cases) == 1, "ring chacha_tests.txt")
    out.append("# ring 0.16.20 src/aead/chacha_tests.txt")
    for c in cases:
        out.append(f"chacha20 key={h(c['Key'])} counter={int(c['Ctr'])} nonce={h(c['Nonce'])} "
                   f"pt={h(c['Input'])} ct={h(c['Output'])}")
    cases = ring_cases(r16 / "src" / "aead" / "aes_tests.txt")
    check(len(cases) == 2, "ring aes_tests.txt")
    out.append("# ring 0.16.20 src/aead/aes_tests.txt")
    for c in cases:
        out.append(f"aes-encrypt key={h(c['Key'])} in={h(c['Input'])} out={h(c['Output'])}")
    cases = ring_cases(r17 / "src" / "aead" / "poly1305_test.txt")
    check(len(cases) == 35, f"ring poly1305_test.txt: {len(cases)} cases")
    out.append("# ring 0.17.14 src/aead/poly1305_test.txt")
    for c in cases:
        out.append(f"poly1305 key={h(c['Key'])} msg={compact(c['Input'])} tag={h(c['MAC'])}")
    return out, gcm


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
    fail("vlq too long")


def blobby(path, width):
    """blobby 0.3 (a dedup count, the dedup blobs, entries to the end) or 0.4 (an entry count
    first); an entry is a VLQ whose low bit marks a dedup reference."""
    data = Path(path).read_bytes()
    for version in (4, 3):
        try:
            pos, count = 0, None
            if version == 4:
                count, pos = vlq(data, pos)
            n, pos = vlq(data, pos)
            dedup = []
            for _ in range(n):
                m, pos = vlq(data, pos)
                dedup.append(data[pos:pos + m])
                pos += m
            blobs = []
            while (pos < len(data)) if count is None else (len(blobs) < count):
                v, pos = vlq(data, pos)
                if v & 1:
                    blobs.append(dedup[v >> 1])
                else:
                    blobs.append(data[pos:pos + (v >> 1)])
                    pos += v >> 1
            if pos != len(data) or len(blobs) % width or (count is not None and count != len(blobs)):
                raise ValueError
            return [blobs[i:i + width] for i in range(0, len(blobs), width)]
        except (ValueError, IndexError, SystemExit):
            continue
    fail(f"{path}: not a blobby file of width {width}")


def rustcrypto_vectors():
    out, seen = [], set()

    def add(line):
        if line not in seen:
            seen.add(line)
            out.append(line)

    gcm_crate = crate("aes-gcm-0.11.1")
    for bits, count in ((128, 375), (256, 375)):
        src = (gcm_crate / "tests" / f"aes{bits}gcm.rs").read_text()
        # A field is `&hex!("…")`, over one line or several, or `b""` for the empty string.
        lit = r"(?:&hex!\(\s*\"([0-9a-f]*)\"\s*\)|b\"\")"
        tvs = re.findall(r"TestVector \{\s*" + r",\s*".join(
            f"{name}: {lit}" for name in ("key", "nonce", "plaintext", "aad", "ciphertext", "tag")) +
            r",\s*\}", src)
        check(len(tvs) == count == src.count("TestVector {"), f"aes-gcm aes{bits}gcm.rs: {len(tvs)} vectors")
        out.append(f"# aes-gcm 0.11.1 tests/aes{bits}gcm.rs (NIST CAVS gcmEncryptExtIV{bits})")
        for k, n, p, a, c, t in tvs:
            add(f"aead-seal alg=aes-{bits}-gcm key={k} nonce={n} aad={a} pt={p} out={c + t}")
            add(f"aead-open alg=aes-{bits}-gcm key={k} nonce={n} aad={a} ct={c + t} pt={p}")
    src = (gcm_crate / "tests" / "other_ivlen.rs").read_text()
    mods = re.findall(r"let key = hex!\(\"([0-9a-f]+)\"\);\s*let nonce = hex!\(\s*\"([0-9a-f\s]+)\"\s*\);"
                      r"\s*let plaintext = hex!\(\"([0-9a-f]+)\"\);.*?assert_eq!\(hex!\(\"([0-9a-f]+)\"\), ct\);"
                      r"\s*assert_eq!\(hex!\(\"([0-9a-f]+)\"\), tag\);", src, re.S)
    check(len(mods) == 2 == src.count("fn encrypt()"), "aes-gcm other_ivlen.rs")
    out.append("# aes-gcm 0.11.1 tests/other_ivlen.rs (IVs of 8 and 1024 bits)")
    for k, n, p, c, t in mods:
        n = re.sub(r"\s", "", n)
        add(f"gcm-ae key={k} iv={n} aad= pt={p} ct={c} tag={t}")
        add(f"gcm-ad key={k} iv={n} aad= ct={c} tag={t} pt={p}")
    for bits in (128, 256):
        for kind in ("pass", "fail"):
            rows = blobby(gcm_crate / "tests" / "data" / f"wycheproof-{bits}_{kind}.blb", 5)
            out.append(f"# aes-gcm 0.11.1 tests/data/wycheproof-{bits}_{kind}.blb")
            for k, n, a, p, c in rows:
                if kind == "pass":
                    add(f"aead-seal alg=aes-{bits}-gcm key={h(k)} nonce={h(n)} aad={h(a)} pt={h(p)} out={h(c)}")
                    add(f"aead-open alg=aes-{bits}-gcm key={h(k)} nonce={h(n)} aad={h(a)} ct={h(c)} pt={h(p)}")
                else:
                    add(f"aead-open alg=aes-{bits}-gcm key={h(k)} nonce={h(n)} aad={h(a)} ct={h(c)} pt=error")
    cp = crate("chacha20poly1305-0.11.0")
    for which, fn in (("chacha20poly1305", "chacha"), ("xchacha20poly1305", "xchacha")):
        for kind in ("pass", "fail"):
            rows = blobby(cp / "tests" / "data" / f"wycheproof_{which}_{kind}.blb", 5)
            out.append(f"# chacha20poly1305 0.11.0 tests/data/wycheproof_{which}_{kind}.blb")
            for k, n, a, p, c in rows:
                ct, t = c[:-16], c[-16:]
                if fn == "chacha":
                    if kind == "pass":
                        add(f"aead-seal alg=chacha20-poly1305 key={h(k)} nonce={h(n)} aad={h(a)} pt={h(p)} out={h(c)}")
                        add(f"aead-open alg=chacha20-poly1305 key={h(k)} nonce={h(n)} aad={h(a)} ct={h(c)} pt={h(p)}")
                    else:
                        add(f"aead-open alg=chacha20-poly1305 key={h(k)} nonce={h(n)} aad={h(a)} ct={h(c)} pt=error")
                else:
                    if kind == "pass":
                        add(f"xchacha-aead-seal key={h(k)} nonce={h(n)} aad={h(a)} pt={h(p)} out={h(c)}")
                    add(f"xchacha-aead-open key={h(k)} nonce={h(n)} aad={h(a)} ct={h(ct)} tag={h(t)} "
                        f"pt={h(p) if kind == 'pass' else 'error'}")
    rows = blobby(crate("chacha20-0.10.2") / "tests" / "data" / "chacha20.blb", 4)
    out.append("# chacha20 0.10.2 tests/data/chacha20.blb (from block counter 0)")
    for k, n, p, c in rows:
        add(f"chacha20 key={h(k)} counter=0 nonce={h(n)} pt={compact(p)} ct={h(c)}")
    aes = crate("aes-0.9.4")
    blocks = []
    for bits in (128, 192, 256):
        rows = blobby(aes / "tests" / "data" / f"aes{bits}.blb", 3)
        blocks.append(f"# aes 0.9.4 tests/data/aes{bits}.blb")
        for k, p, c in rows:
            blocks.append(f"aes-encrypt key={h(k)} in={h(p)} out={h(c)}")
            blocks.append(f"aes-decrypt key={h(k)} in={h(c)} out={h(p)}")
    src = (crate("ghash-0.6.0") / "tests" / "lib.rs").read_text()
    consts = dict(re.findall(r"const (\w+): \[u8; 16\] = hex!\(\"([0-9a-f]{32})\"\);", src))
    check(sorted(consts) == ["GHASH_RESULT", "H", "X_1", "X_2"], "ghash tests/lib.rs")
    out.append("# ghash 0.6.0 tests/lib.rs (RFC 8452 appendix A)")
    add(f"ghash h={consts['H']} x={consts['X_1']}{consts['X_2']} y={consts['GHASH_RESULT']}")
    src = (crate("poly1305-0.9.1") / "tests" / "lib.rs").read_text()
    out.append("# poly1305 0.9.1 tests/lib.rs (donna_self_test2 composes 256 tags and is left out)")

    def lit(fn, name):
        body = src.split(f"fn {fn}()")[1].split("\n}\n")[0]
        m = re.search(rf"let {name} = hex!\(\s*\"([0-9a-f\s]+)\"\s*\);", body)
        check(m is not None, f"poly1305 {fn}: {name}")
        return bytes.fromhex(re.sub(r"\s", "", m.group(1)))

    fns = re.findall(r"#\[test\]\s*fn (\w+)\(\)", src)
    check(fns == ["test_nacl_vector", "donna_self_test1", "donna_self_test2", "test_tls_vectors",
                  "test_rfc7539_vector", "padded_input"], f"poly1305 tests: {fns}")
    for fn in ("test_nacl_vector", "donna_self_test1", "test_rfc7539_vector"):
        add(f"poly1305 key={h(lit(fn, 'key'))} msg={h(lit(fn, 'msg'))} tag={h(lit(fn, 'expected'))}")
    check('let key = b"this is 32-byte key for Poly1305";' in src and "let msg = [0u8; 32];" in src,
          "poly1305 test_tls_vectors")
    add(f"poly1305 key={h(b'this is 32-byte key for Poly1305')} msg={h(bytes(32))} "
        f"tag={h(lit('test_tls_vectors', 'expected'))}")
    # update_padded pads the message with zeros to a whole block.
    m = lit("padded_input", "msg")
    add(f"poly1305 key={h(lit('padded_input', 'key'))} msg={h(m + bytes(-len(m) % 16))} "
        f"tag={h(lit('padded_input', 'expected'))}")
    return out, blocks


# ---------------------------------------------------------------------------------------------
# Go's standard library tests

GO_MAIN = """package main

import (
	"bufio"
	"crypto/aes"
	"crypto/cipher"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
)

func unhex(s string) []byte {
	b, err := hex.DecodeString(s)
	if err != nil {
		panic(err)
	}
	return b
}

// serve answers one GCM sealing per input line: {"key","nonce","pt","ad","tag" (octets)}.
func serve() {
	in := bufio.NewScanner(os.Stdin)
	in.Buffer(make([]byte, 1<<20), 1<<24)
	for in.Scan() {
		var r map[string]string
		if err := json.Unmarshal(in.Bytes(), &r); err != nil {
			panic(err)
		}
		block, err := aes.NewCipher(unhex(r["key"]))
		if err != nil {
			panic(err)
		}
		var tag int
		fmt.Sscan(r["tag"], &tag)
		nonce := unhex(r["nonce"])
		var g cipher.AEAD
		if tag != 16 {
			g, err = cipher.NewGCMWithTagSize(block, tag)
		} else {
			g, err = cipher.NewGCMWithNonceSize(block, len(nonce))
		}
		if err != nil {
			fmt.Println("error")
			continue
		}
		fmt.Println(hex.EncodeToString(g.Seal(nil, nonce, unhex(r["pt"]), unhex(r["ad"]))))
	}
}

func main() {
	if len(os.Args) > 1 && os.Args[1] == "serve" {
		serve()
		return
	}
	enc := json.NewEncoder(os.Stdout)
	for _, t := range aesGCMTests {
		enc.Encode(map[string]string{"kind": "gcm", "key": t.key, "nonce": t.nonce,
			"pt": t.plaintext, "ad": t.ad, "result": t.result})
	}
	for _, t := range counterWrapTests {
		enc.Encode(map[string]string{"kind": "wrap", "nonce": t.nonce, "tag": t.tag})
	}
	for _, t := range encryptTests {
		enc.Encode(map[string]string{"kind": "aes", "key": hex.EncodeToString(t.key),
			"in": hex.EncodeToString(t.in), "out": hex.EncodeToString(t.out)})
	}
}
"""


def go_env():
    return dict(os.environ, GOTOOLCHAIN="local", GOPROXY="off", GOFLAGS="-mod=mod", CGO_ENABLED="0")


def go_tables():
    """Go's test tables, cut from the test sources: crypto/cipher's aesGCMTests and the table
    inside testGCMCounterWrap (made a package variable), crypto/aes's CryptTest and
    encryptTests."""
    root = Path(subprocess.run([GO, "env", "GOROOT"], capture_output=True, text=True, check=True,
                               env=go_env()).stdout.strip()) / "src" / "crypto"

    def block(src, start, end="\n}\n"):
        i = src.index(start)
        return src[i:src.index(end, i) + len(end)]

    gcm = (root / "cipher" / "gcm_test.go").read_text()
    aes = (root / "aes" / "aes_test.go").read_text()
    wrap = block(gcm, "\ttests := []struct {", "\n\t}\n")
    wrap = "var counterWrapTests = []struct {" + wrap.split("[]struct {", 1)[1].replace("\n\t", "\n")
    parts = [block(gcm, "var aesGCMTests = "), wrap, block(aes, "type CryptTest struct"),
             block(aes, "var encryptTests = ")]
    return "\n".join(parts)


class Go:
    """Go's test tables, and Go's GCM for the oracle's lines ring cannot check."""

    def __init__(self):
        self.dir = tempfile.mkdtemp(prefix="aead-go-", dir=SCRATCH)
        Path(self.dir, "main.go").write_text(GO_MAIN)
        Path(self.dir, "tables.go").write_text("package main\n\n" + go_tables())
        Path(self.dir, "go.mod").write_text("module aeadvectors\n\ngo 1.24\n")
        self.bin = str(Path(self.dir, "aeadvectors"))
        subprocess.run([GO, "build", "-o", self.bin, "."], cwd=self.dir, check=True, env=go_env())
        self.version = subprocess.run([GO, "version"], capture_output=True, text=True,
                                      env=go_env()).stdout.strip()

    def gcm(self, reqs):
        data = "".join(json.dumps(r) + "\n" for r in reqs)
        r = subprocess.run([self.bin, "serve"], input=data, capture_output=True, text=True, check=True)
        outs = r.stdout.splitlines()
        check(len(outs) == len(reqs), "go helper: wrong answer count")
        return outs


def go_vectors(go):
    dump = subprocess.run([go.bin], capture_output=True, text=True, check=True).stdout
    version = go.version
    rows = [json.loads(l) for l in dump.splitlines()]
    gcm = [r for r in rows if r["kind"] == "gcm"]
    wrap = [r for r in rows if r["kind"] == "wrap"]
    aes = [r for r in rows if r["kind"] == "aes"]
    check((len(gcm), len(wrap), len(aes)) == (49, 7, 4), f"go tables: {len(gcm)}, {len(wrap)}, {len(aes)}")
    out = ["# crypto/cipher aesGCMTests: ct || tag with the tag length Go infers; Go refuses the",
           "# empty nonce, as SP 800-38D section 5.2.1.1 does (len(IV) >= 1)"]
    for r in gcm:
        k, n, p, a, res = r["key"], r["nonce"], r["pt"], r["ad"], r["result"]
        t = res[len(p):]
        c = res[:len(p)]
        if not n:
            out.append(f"gcm-ae key={k} iv= aad={a} pt={p} t={4 * len(t)} ct=error tag=")
            out.append(f"gcm-ad key={k} iv= aad={a} ct={c} tag={t} pt=error")
            continue
        out.append(f"gcm-ae key={k} iv={n} aad={a} pt={p} ct={c} tag={t}")
        out.append(f"gcm-ad key={k} iv={n} aad={a} ct={c} tag={t} pt={p}")
        if len(t) == 32 and len(n) == 24 and len(k) in (32, 64):
            alg = f"aes-{4 * len(k)}-gcm"
            out.append(f"aead-seal alg={alg} key={k} nonce={n} aad={a} pt={p} out={res}")
    out.append("# crypto/cipher testGCMCounterWrap: a zero key, 16*17+1 zero octets, short nonces whose")
    out.append("# counter blocks wrap the low 32 bits; the tag alone")
    for r in wrap:
        out.append(f"gcm-tag key={h(bytes(16))} iv={r['nonce']} aad= pt=rep:273:00 tag={r['tag']}")
    out.append("# crypto/aes encryptTests (FIPS 197 appendices B and C)")
    for r in aes:
        out.append(f"aes-encrypt key={r['key']} in={r['in']} out={r['out']}")
        out.append(f"aes-decrypt key={r['key']} in={r['out']} out={r['in']}")
    return version, out


# ---------------------------------------------------------------------------------------------
# RFC 8448


def rfc8448_vectors():
    """Every protected record of the traces, with the write key and IV of its sender's current
    epoch and its sequence number in that epoch (RFC 8446 section 5.3), and its inner plaintext:
    the payload, the record's content type (section 5.1: handshake 22, application_data 23,
    alert 21) and the zero padding the record's length leaves."""
    t = rfc_lines("rfc8448.txt")
    text = "\n".join(t)
    sections = [(m.start(), m.group(1)) for m in re.finditer(r"^(\d+)\.  [A-Z].*$", text, re.M)]
    out, total = [], 0

    def octets(chunk, label):
        m = re.search(rf"{re.escape(label)} \((\d+) octets\):((?:\s+[0-9a-f]{{2}})*)", chunk)
        check(m is not None, f"{label} not found")
        b = bytes.fromhex(re.sub(r"\s", "", m.group(2)))
        check(len(b) == int(m.group(1)), f"{label}: {len(b)} octets, not {m.group(1)}")
        return b

    for (a, num), (z, _) in zip(sections, sections[1:] + [(len(text), None)]):
        if num not in ("3", "4", "5", "6", "7"):
            continue
        body = text[a:z]
        events = list(re.finditer(r"^   \{(client|server)\}  (.*?)(?=^   \{|\Z)", body, re.M | re.S))
        keys, current, seq = {}, {}, {}
        out.append(f"# RFC 8448 section {num}")
        for e in events:
            side, chunk = e.group(1), e.group(2)
            peer = "server" if side == "client" else "client"
            head = " ".join(chunk.split("\n", 2)[:2])
            m = re.match(r"derive (write|read) traffic keys for ([a-z ]+?) data", head)
            if m:
                rw, epoch = m.group(1), m.group(2)
                writer = side if rw == "write" else peer
                if "key expanded" in chunk:
                    keys[(writer, epoch)] = (octets(chunk, "key expanded"), octets(chunk, "iv expanded"))
                if rw == "write":
                    check((side, epoch) in keys, f"section {num}: no {side} {epoch} keys")
                    current[side] = keys[(side, epoch)]
                    seq[side] = 0
                continue
            m = re.match(r"send (handshake|application_data|alert|change_cipher_spec) record:", chunk)
            if not m:
                continue
            payload = octets(chunk, "payload")
            record = octets(chunk, "complete record")
            check(int.from_bytes(record[3:5], "big") == len(record) - 5, "record length")
            if record[0] != 23:
                check(record[5:] == payload, f"section {num}: a plain record that is not its payload")
                continue
            check(side in current, f"section {num}: a protected record before {side}'s keys")
            key, iv = current[side]
            ctype = {"handshake": 22, "application_data": 23, "alert": 21}[m.group(1)]
            pad = len(record) - 5 - 16 - len(payload) - 1
            check(pad >= 0, "padding")
            inner = payload + bytes([ctype]) + bytes(pad)
            n = seq[side]
            nonce = bytes(x ^ y for x, y in zip(iv, n.to_bytes(12, "big")))
            out.append(f"tls13-nonce iv={h(iv)} seq={n} nonce={h(nonce)}")
            out.append(f"tls13-protect suite=TLS_AES_128_GCM_SHA256 key={h(key)} iv={h(iv)} seq={n} "
                       f"content={h(payload)} type={ctype} padding={pad} record={h(record)}")
            out.append(f"tls13-deprotect suite=TLS_AES_128_GCM_SHA256 key={h(key)} iv={h(iv)} seq={n} "
                       f"record={h(record)} inner={h(inner)}")
            seq[side] = n + 1
            total += 1
    check(total == 27, f"RFC 8448: {total} protected records")
    return out


# ---------------------------------------------------------------------------------------------
# The oracle crate's lines, checked against Go, OpenSSL and Python


class OpenSSL:
    def __init__(self):
        self.lib = ctypes.CDLL(LIBCRYPTO)
        self.lib.EVP_CIPHER_CTX_new.restype = ctypes.c_void_p
        self.lib.EVP_chacha20.restype = ctypes.c_void_p
        self.lib.EVP_EncryptInit_ex.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
                                                ctypes.c_char_p, ctypes.c_char_p]
        self.lib.EVP_EncryptUpdate.argtypes = [ctypes.c_void_p, ctypes.c_char_p,
                                               ctypes.POINTER(ctypes.c_int), ctypes.c_char_p, ctypes.c_int]
        self.lib.EVP_CIPHER_CTX_free.argtypes = [ctypes.c_void_p]
        self.lib.OpenSSL_version.restype = ctypes.c_char_p
        self.version = self.lib.OpenSSL_version(0).decode()

    def chacha20(self, key, counter, nonce, data):
        """EVP_chacha20, whose 16-octet IV is the little-endian block counter and the nonce."""
        ctx = self.lib.EVP_CIPHER_CTX_new()
        try:
            iv = counter.to_bytes(4, "little") + nonce
            check(self.lib.EVP_EncryptInit_ex(ctx, self.lib.EVP_chacha20(), None, key, iv) == 1, "EVP init")
            out = ctypes.create_string_buffer(len(data) + 64)
            n = ctypes.c_int(0)
            check(self.lib.EVP_EncryptUpdate(ctx, out, ctypes.byref(n), data, len(data)) == 1, "EVP update")
            return out.raw[:n.value]
        finally:
            self.lib.EVP_CIPHER_CTX_free(ctx)


def poly1305(key, msg):
    """RFC 8439 section 2.5.1, on Python integers."""
    r = int.from_bytes(key[:16], "little") & 0x0ffffffc0ffffffc0ffffffc0fffffff
    s = int.from_bytes(key[16:], "little")
    p, acc = (1 << 130) - 5, 0
    for i in range(0, len(msg), 16):
        acc = (acc + int.from_bytes(msg[i:i + 16] + b"\x01", "little")) * r % p
    return ((acc + s) % (1 << 128)).to_bytes(16, "little")


def fields(line):
    name, *rest = line.split(" ")
    return name, dict(w.split("=", 1) for w in rest)


def check_oracle(go, ossl):
    """Every oracle.txt line ring could not check, against a second implementation."""
    lines = (HERE / "oracle.txt").read_text().splitlines()
    gcm, checked = [], 0
    for l in lines:
        if l.startswith("#"):
            continue
        name, f = fields(l)
        if name == "gcm-ae":
            gcm.append(f)
        elif name == "chacha20":
            ct = ossl.chacha20(bytes.fromhex(f["key"]), int(f["counter"]), bytes.fromhex(f["nonce"]),
                               bytes.fromhex(f["pt"]))
            check(ct.hex() == f["ct"], f"OpenSSL disagrees: {l[:80]}")
            checked += 1
        elif name == "poly1305":
            check(poly1305(bytes.fromhex(f["key"]), bytes.fromhex(f["msg"])).hex() == f["tag"],
                  f"Python Poly1305 disagrees: {l[:80]}")
            checked += 1
    # Go's GCM takes tags of 12 to 16 octets; a shorter tag is MSB_t of the 128-bit one
    # (SP 800-38D section 7.1 step 6).
    reqs = [{"key": f["key"], "nonce": f["iv"], "pt": f["pt"], "ad": f["aad"],
             "tag": str(max(12, int(f["t"]) // 8))} for f in gcm]
    for f, got in zip(gcm, go.gcm(reqs)):
        tag = f["tag"]
        check(got[:len(f["pt"])] == f["ct"] and got[len(f["pt"]):].startswith(tag),
              f"Go disagrees on GCM with a {len(f['iv']) // 2}-octet IV and a {len(tag) // 2}-octet tag")
        checked += 1
    check(checked == 15 + 6 + 54, f"checked {checked} oracle lines")
    return checked


# ---------------------------------------------------------------------------------------------
# Refusals the texts require


def refusal_vectors():
    k32, k16, n12 = "00" * 32, "00" * 16, "00" * 12
    return [
        "# RFC 8439 section 2.3: the block counter is 32 bits, so no keystream past block 2^32 - 1",
        f"chacha20 key={k32} counter=4294967295 nonce={n12} pt=rep:65:00 ct=error",
        f"chacha20 key={k32} counter=4294967294 nonce={n12} pt=rep:129:00 ct=error",
        f"xchacha20 key={k32} counter=4294967295 nonce={'00' * 24} pt=rep:65:00 ct=error",
        "# RFC 5116 section 2.1 and RFC 8439 section 2.8: K_LEN, N_MIN = N_MAX = 12",
        f"aead-seal alg=chacha20-poly1305 key={'00' * 31} nonce={n12} aad= pt= out=error",
        f"aead-seal alg=chacha20-poly1305 key={k32} nonce={'00' * 8} aad= pt= out=error",
        f"aead-seal alg=chacha20-poly1305 key={k32} nonce={'00' * 13} aad= pt= out=error",
        f"aead-seal alg=aes-128-gcm key={k32} nonce={n12} aad= pt= out=error",
        f"aead-seal alg=aes-256-gcm key={k16} nonce={n12} aad= pt= out=error",
        f"aead-seal alg=aes-128-gcm key={k16} nonce={'00' * 16} aad= pt= out=error",
        "# RFC 5116 section 2.2: a ciphertext shorter than the tag is not authentic",
        f"aead-open alg=chacha20-poly1305 key={k32} nonce={n12} aad= ct={'00' * 15} pt=error",
        f"aead-open alg=aes-128-gcm key={k16} nonce={n12} aad= ct= pt=error",
        "# SP 800-38D section 5.2.1.1: len(IV) >= 1; section 5.2.1.2: the tag lengths",
        f"gcm-ae key={k16} iv= aad= pt= t=128 ct=error tag=",
        f"gcm-ae key={k16} iv={n12} aad= pt= t=72 ct=error tag=",
        f"gcm-ae key={k16} iv={n12} aad= pt= t=0 ct=error tag=",
        f"gcm-ae key={k16} iv={n12} aad= pt= t=136 ct=error tag=",
        "# SP 800-38D section 7.2 step 1: FAIL when len(T) is not t",
        f"gcm-ad key={k16} iv={n12} aad= ct= tag=58e2fccefa7e3061367f1d57a4e7455a t=96 pt=error",
        "# SP 800-38D section 5.2.1.2: FAIL for a tag length outside the seven, even when len(T) is t;",
        "# T is the first 72 bits of the tag GCM-AE gives",
        f"gcm-ad key={k16} iv={n12} aad= ct= tag=58e2fccefa7e306136 t=72 pt=error",
        "# SP 800-38D section 6.4: GHASH takes a positive whole number of blocks",
        f"ghash h={k16} x= y=error",
        f"ghash h={k16} x={'00' * 15} y=error",
        f"ghash h={k16} x={'00' * 17} y=error",
        "# RFC 8446 section 5.4: a TLSInnerPlaintext longer than 2^14 + 1 octets",
        f"tls13-protect suite=TLS_AES_128_GCM_SHA256 key={k16} iv={n12} seq=0 content=rep:16384:00 type=23 padding=1 record=error",
        f"tls13-protect suite=TLS_CHACHA20_POLY1305_SHA256 key={k32} iv={n12} seq=0 content=rep:16385:00 type=23 padding=0 record=error",
        "# RFC 8446 section 5.3: the IV is iv_length (12) octets",
        f"tls13-protect suite=TLS_AES_256_GCM_SHA384 key={k32} iv={'00' * 8} seq=0 content= type=23 padding=0 record=error",
        "# RFC 8446 section 5.2: a record whose header is not 23, 0x0303 and the length of the rest,",
        "# or longer than 2^14 + 256 octets",
        f"tls13-deprotect suite=TLS_AES_128_GCM_SHA256 key={k16} iv={n12} seq=0 record=1603030011{'00' * 17} inner=error",
        f"tls13-deprotect suite=TLS_AES_128_GCM_SHA256 key={k16} iv={n12} seq=0 record=1703010011{'00' * 17} inner=error",
        f"tls13-deprotect suite=TLS_AES_128_GCM_SHA256 key={k16} iv={n12} seq=0 record=1703030012{'00' * 17} inner=error",
        f"tls13-deprotect suite=TLS_AES_128_GCM_SHA256 key={k16} iv={n12} seq=0 record=1703034101+rep:16641:00 inner=error",
        f"tls13-deprotect suite=TLS_AES_128_GCM_SHA256 key={k16} iv={n12} seq=0 record=170303 inner=error",
    ]


# ---------------------------------------------------------------------------------------------


def main():
    for name in ("rfc8439.txt", "draft-irtf-cfrg-xchacha-03.txt", "rfc8448.txt",
                 "NIST.FIPS.197-upd1.txt", "NIST.FIPS.197-2001.txt", "gcm-spec.txt"):
        source(name)
    write("rfc8439.txt", [
        "RFC 8439's test vectors (sections 2.1.1 to 2.8.2 and appendices A.1 to A.5), read by",
        "generate.py from the RFC's text (rfc-editor.org), with every intermediate value printed:",
        "ChaCha states, keystreams, Poly1305's r, s and accumulators, one-time keys and mac_data.",
    ], rfc8439_vectors())
    write("xchacha-draft03.txt", [
        "draft-irtf-cfrg-xchacha-03's test vectors (section 2.2.1, appendices A.1 to A.3), read by",
        "generate.py from the draft's text (ietf.org). XChaCha20 is optional in this package.",
    ], xchacha_vectors())
    write("fips197.txt", [
        "FIPS 197's tables 4 to 6 and appendix B from the 2023 update's text, appendices A and C from",
        "the 2001 edition's (whose appendix C the update replaced by a reference; its A tables",
        "survive PDFKit's extraction whole), read by generate.py: the S-box, inverse S-box and",
        "round constants, every expanded key word, and every state of the cipher, inverse cipher",
        "and equivalent inverse cipher for the three key sizes.",
    ], fips197_vectors())
    ring_lines, ring_gcm = ring_vectors()
    write("gcm-spec.txt", [
        "McGrew and Viega, \"The Galois/Counter Mode of Operation (GCM)\", appendix B's 18 test",
        "cases, read by generate.py from the paper's text: H, Y_0 (and the GHASH values N_i of a",
        "non-96-bit IV), E(K, Y_i), the GHASH values X_i, and the ciphertext and tag; every case",
        "with a 128- or 256-bit key is also in ring's vectors.",
    ], gcm_paper_vectors(ring_gcm))
    write("rfc8448.txt", [
        "RFC 8448's protected records (sections 3 to 7, all TLS_AES_128_GCM_SHA256), read by",
        "generate.py: each with its sender's write key and IV and its sequence number, the",
        "per-record nonce, protection of its TLSInnerPlaintext and deprotection.",
    ], rfc8448_vectors())
    write("ring.txt", [
        "Vector files shipped in ring 0.16.20 (tests/aead_*_tests.txt, src/aead/chacha_tests.txt,",
        "src/aead/aes_tests.txt) and 0.17.14 (src/aead/poly1305_test.txt). ring's",
        "WRONG_NONCE_LENGTH cases are valid GCM for SP 800-38D and refused by RFC 5116's",
        "12-octet nonce; the ChaCha20-Poly1305 one has an 8-octet nonce, which RFC 8439 refuses.",
    ], ring_lines)
    aead_lines, aes_lines = rustcrypto_vectors()
    write("rustcrypto.txt", [
        "Vectors shipped in RustCrypto's oracle crates (~/.cargo/registry): aes-gcm 0.11.1 (NIST",
        "CAVS, other IV lengths, Wycheproof as blobby), chacha20poly1305 0.11.0 (Wycheproof",
        "ChaCha20-Poly1305 and XChaCha20-Poly1305), chacha20 0.10.2, ghash 0.6.0 (RFC 8452) and",
        "poly1305 0.9.1. Duplicates are dropped; vectors RFC 8439 or the XChaCha draft already",
        "print (chacha20's kats.rs) are left out.",
    ], aead_lines)
    write("rustcrypto-aes.txt", [
        "The block cipher vectors shipped in RustCrypto aes 0.9.4 (tests/data/aes*.blb, NESSIE),",
        "each as an encryption and a decryption.",
    ], aes_lines)
    go = Go()
    version, go_lines = go_vectors(go)
    write("go-stdlib.txt", [
        f"Vector tables of Go's standard library tests ({version}): crypto/cipher aesGCMTests",
        "and testGCMCounterWrap, crypto/aes encryptTests. Go compiles the tables from the test",
        "sources.",
    ], go_lines)
    ossl = OpenSSL()
    n = check_oracle(go, ossl)
    print(f"oracle.txt: {n} lines checked against Go, {ossl.version} and Python")
    write("refusals.txt", [
        "Refusals the texts require past their bounds.",
    ], refusal_vectors())

if __name__ == "__main__":
    main()
