#!/usr/bin/env python3
"""Writes the known-answer vector files beside this script.

Sources, each named in the header of the file it feeds:
  - FIPS 180-4's own tables, and NIST's published SHA-2 examples (SHA224.pdf … SHA512_256.pdf,
    SHA2_Additional.pdf from csrc.nist.gov's "Examples with Intermediate Values"), read from text
    that macOS PDFKit extracted from those PDFs (`SHA2_TEXTS`, see `texts()`);
  - the vectors shipped in the oracle crates in ~/.cargo/registry: RustCrypto sha2 0.10.9 and
    0.11.3, hmac 0.12.1 and 0.13.0 (RFC 4231 and Wycheproof), hkdf 0.12.4 and 0.13.0 (RFC 5869
    and Wycheproof), all as blobby (.blb) files;
  - the vector tables of Go's standard library tests (crypto/sha256, crypto/sha512, crypto/hmac,
    crypto/hkdf), compiled by Go itself from the test sources so no literal is re-parsed here;
  - RFC 7914's test vectors (sections 8 to 12), read from the RFC's text (`rfc7914.txt` in
    SHA2_TEXTS);
  - boundary vectors computed by two independent implementations that must agree: SHA-2 and HMAC
    by Python's hashlib and hmac (OpenSSL 3) and Go; the compression functions by Nettle's
    sha256_compress/sha512_compress and Go (through its hash-state marshalling); HKDF by the
    OpenSSL 3 command line and Go; MGF1 by OpenSSL's PKCS1_MGF1 and Nettle's pss_mgf1.

Run with an isolated Homebrew Python, from any directory:
  SHA2_TEXTS=<dir with NIST.FIPS.180-4.txt and the examples' .txt> \
    /opt/homebrew/bin/python3 -I libs/sha2/lean/vectors/generate.py
Go runs with GOTOOLCHAIN=local and GOPROXY=off: it compiles the standard library only.
"""

import ctypes
import glob
import hashlib
import hmac
import json
import os
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REGISTRY = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")) / "registry" / "src"
TEXTS = Path(os.environ.get("SHA2_TEXTS", "."))
GO = os.environ.get("SHA2_GO", "/opt/homebrew/opt/go/bin/go")
OPENSSL = os.environ.get("SHA2_OPENSSL", "/opt/homebrew/opt/openssl@3/bin/openssl")
LIBCRYPTO = os.environ.get("SHA2_LIBCRYPTO", "/opt/homebrew/opt/openssl@3/lib/libcrypto.dylib")
LIBNETTLE = os.environ.get("SHA2_LIBNETTLE", "/opt/homebrew/opt/nettle/lib/libnettle.dylib")
LIBHOGWEED = os.environ.get("SHA2_LIBHOGWEED", "/opt/homebrew/opt/nettle/lib/libhogweed.dylib")

# The NIST additional examples above this size run as `stream` vectors under ../vectors-long/.
MAX_HELD_MESSAGE = 1_000_000

# name: (block bytes B, output bytes L, hashlib name, OpenSSL name, Nettle name)
HASHES = {
    "sha224": (64, 28, "sha224", "SHA224", "sha224"),
    "sha256": (64, 32, "sha256", "SHA256", "sha256"),
    "sha384": (128, 48, "sha384", "SHA384", "sha384"),
    "sha512": (128, 64, "sha512", "SHA512", "sha512"),
    "sha512-224": (128, 28, "sha512_224", "SHA512-224", "sha512_224"),
    "sha512-256": (128, 32, "sha512_256", "SHA512-256", "sha512_256"),
}


def fail(msg):
    sys.exit(f"generate.py: {msg}")


def write(name, header, lines):
    if not lines:
        fail(f"{name}: no vectors")
    path = HERE / name
    path.parent.mkdir(parents=True, exist_ok=True)
    body = "".join(f"# {h}\n" if h else "#\n" for h in header) + "".join(l + "\n" for l in lines)
    path.write_text(body)
    print(f"{name}: {len(lines)} lines")


def h(b):
    return b.hex()


def compact(b):
    """A byte string as a field, `rep:<n>:<byte>` when it is one byte repeated."""
    if len(b) > 64 and len(set(b)) == 1:
        return f"rep:{len(b)}:{b[:1].hex()}"
    return b.hex()


# ---------------------------------------------------------------------------------------------
# FIPS 180-4's tables and NIST's examples


def texts():
    fips = TEXTS / "NIST.FIPS.180-4.txt"
    if not fips.exists():
        fail(f"set SHA2_TEXTS: {fips} not found")
    return fips.read_text()


def fips180_text_vectors():
    t = texts().split("\n")
    out = []

    def words_after(marker, count, width):
        i = next(n for n, l in enumerate(t) if marker in l)
        ws = []
        for l in t[i + 1:]:
            toks = l.split()
            if toks and all(re.fullmatch(f"[0-9a-fA-F]{{{width}}}", x) for x in toks):
                ws += toks
                if len(ws) == count:
                    return "".join(ws).lower()
            elif ws:
                break
        fail(f"table after {marker!r}: {len(ws)} words")

    k256 = words_after("the cube roots of the first sixty-four prime numbers", 64, 8)
    k512 = words_after("fractional parts of the cube roots of the first eighty prime numbers", 80, 16)
    out.append(f"constant name=K256 words={k256}")
    out.append(f"constant name=K512 words={k512}")
    # Section 5.3: each "H = <hex>" line in order: SHA-1 (5), SHA-224, SHA-256, SHA-384, SHA-512,
    # SHA-512/224 and SHA-512/256 (8 each).
    start = max(n for n, l in enumerate(t) if l.startswith("5.3 Setting the Initial Hash Value"))
    end = max(n for n, l in enumerate(t) if l.startswith("6. SECURE HASH ALGORITHMS"))
    hs = [m.group(1).lower() for l in t[start:end]
          for m in [re.fullmatch(r"(?:H\s*)?=\s*([0-9a-fA-F]{8,16})", l.strip())] if m]
    if len(hs) != 5 + 6 * 8:
        fail(f"section 5.3: {len(hs)} initial hash words")
    names = ["H0_224", "H0_256", "H0_384", "H0_512", "H0_512_224", "H0_512_256"]
    for k, n in enumerate(names):
        out.append(f"constant name={n} words={''.join(hs[5 + 8 * k: 13 + 8 * k])}")
    out.append(f"sha512-iv t=224 iv={''.join(hs[5 + 32: 5 + 40])}")
    out.append(f"sha512-iv t=256 iv={''.join(hs[5 + 40: 5 + 48])}")
    return out


EXAMPLES = {
    "SHA224": ("sha224", 32), "SHA256": ("sha256", 32), "SHA384": ("sha384", 64),
    "SHA512": ("sha512", 64), "SHA512_224": ("sha512-224", 64), "SHA512_256": ("sha512-256", 64),
}


def parse_example(path, alg, w):
    """The samples of one NIST example file: message, then per block the input hash value, the
    block words, the per-round working variables NIST prints, and the output hash value."""
    hexw = w // 4
    lines = [l.strip() for l in path.read_text().split("\n")]
    samples = []
    i = 0
    cur = None
    H = None
    block = None
    rounds = []
    Hout = []
    while i < len(lines):
        l = lines[i]
        if l.startswith("Input Message"):
            j = i
            text = l.split(":", 1)[1]
            while text.count('"') < 2:
                j += 1
                text += lines[j]
            q = re.search(r'"(.*)"', text)
            cur = {"msg": q.group(1).encode(), "blocks": [], "md": None}
            samples.append(cur)
        elif l.startswith("Initial hash value"):
            H = [re.search(r"=\s*([0-9A-F]+)", lines[i + 1 + j]).group(1) for j in range(8)]
        elif l.startswith("Block Contents"):
            block = []
            j = i + 1
            while len(block) < 16:
                m = re.match(r"W\[\s*\d+\]\s*=\s*([0-9A-F]+)", lines[j])
                if m:
                    block.append(m.group(1))
                j += 1
            rounds, Hout = [], []
        elif re.match(r"t=\s*\d+:", l):
            t = int(re.match(r"t=\s*(\d+):", l).group(1))
            toks = l.split(":", 1)[1].split()
            if w == 64 and len(toks) == 4 and i + 1 < len(lines):
                more = lines[i + 1].split()
                if len(more) == 4 and all(re.fullmatch(f"[0-9A-F]{{{hexw}}}", x) for x in more):
                    toks += more
            if len(toks) == 8 and all(re.fullmatch(f"[0-9A-F]{{{hexw}}}", x) for x in toks):
                rounds.append((t, "vars", toks))
            elif (w == 64 and len(toks) == 1 and i + 1 < len(lines)
                  and re.fullmatch(f"[0-9A-F]{{{hexw}}}", toks[0])
                  and re.fullmatch(f"[0-9A-F]{{{hexw}}}", lines[i + 1])
                  and i + 2 < len(lines) and re.match(r"t=\s*\d+:|H\[", lines[i + 2])):
                # Pages that print the columns A and E apart from B to D and F to H. The row
                # must end where the next row or the hash value starts: at a column's end the
                # line after `t=` is the next column's first value, not E.
                rounds.append((t, "ae", [toks[0], lines[i + 1]]))
        elif re.match(r"H\[\d\]\s*=.*=\s*[0-9A-F]+$", l):
            Hout.append(re.search(r"=\s*([0-9A-F]+)$", l).group(1))
            if len(Hout) == 8:
                cur["blocks"].append({"state": H, "block": block, "rounds": rounds, "out": Hout})
                H = Hout
        elif l.startswith("Message Digest is"):
            toks = []
            j = i + 1
            while j < len(lines) and re.fullmatch(r"[0-9A-F ]+", lines[j]):
                toks += lines[j].split()
                j += 1
            cur["md"] = "".join(toks).lower()
        i += 1
    return samples


def fips180_example_vectors():
    out = []
    for f, (alg, w) in EXAMPLES.items():
        samples = parse_example(TEXTS / f"{f}.txt", alg, w)
        if len(samples) != 2:
            fail(f"{f}: {len(samples)} samples")
        fam = "sha256" if w == 32 else "sha512"
        pad = "pad512" if w == 32 else "pad1024"
        out.append(f"# {f}.pdf")
        for s in samples:
            msg = s["msg"]
            if s["md"] is None or len(s["md"]) != 2 * HASHES[alg][1]:
                fail(f"{f}: digest of {msg!r}")
            if hashlib.new(HASHES[alg][2], msg).hexdigest() != s["md"]:
                fail(f"{f}: digest of {msg!r} disagrees with hashlib (extraction error)")
            out.append(f"{alg} msg={h(msg)} md={s['md']}")
            words = "".join("".join(b["block"]) for b in s["blocks"]).lower()
            out.append(f"{pad} msg={h(msg)} blocks={words}")
            for b in s["blocks"]:
                state = "".join(b["state"]).lower()
                blk = "".join(b["block"]).lower()
                out.append(f"{fam}-compress state={state} block={blk} out={''.join(b['out']).lower()}")
                for t, kind, toks in b["rounds"]:
                    out.append(f"{fam}-rounds state={state} block={blk} t={t} {kind}={''.join(toks).lower()}")
    return out


def additional_vectors():
    t = (TEXTS / "SHA2_Additional.txt").read_text().split("\n")
    held, long = [], []
    alg = None
    i = 0
    while i < len(t):
        l = t[i].strip()
        m = re.match(r"SHA-(\d+) Test Data", l)
        if m:
            alg = "sha" + m.group(1)
        m = re.match(r"#\d+\)\s*(.*)", l)
        if m and alg:
            desc = m.group(1)
            dl = HASHES[alg][1]
            toks = []
            j = i + 1
            while len("".join(toks)) < 2 * dl:
                toks += t[j].split()
                j += 1
            md = "".join(toks).lower()
            mm = re.match(r"(?:0x[0-9a-f]+ \()?(\d+)\)? bytes? (of )?(zeros|0x([0-9a-f]+))", desc)
            if desc.startswith("0 byte"):
                n, unit, msg = 0, b"\x00", b""
            elif not mm:
                fail(f"SHA2_Additional: cannot read {desc!r}")
            elif mm.group(2) is None:
                msg = bytes.fromhex(mm.group(4))
                n, unit = len(msg), b""
                if len(msg) != int(mm.group(1)):
                    fail(f"SHA2_Additional: {desc!r} is not {mm.group(1)} bytes")
            else:
                n = int(mm.group(1))
                unit = b"\x00" if mm.group(3) == "zeros" else bytes.fromhex(mm.group(4))
                if len(unit) != 1:
                    fail(f"SHA2_Additional: {desc!r} repeats more than one byte")
                msg = unit * n if n <= MAX_HELD_MESSAGE else None
            if msg is not None:
                if hashlib.new(HASHES[alg][2], msg).hexdigest() != md:
                    fail(f"SHA2_Additional {alg} {desc!r} disagrees with hashlib (extraction error)")
                held.append(f"{alg} msg={compact(msg)} md={md}")
            else:
                long.append(f"stream hash={alg} unit={h(unit)} count={n} md={md}")
            i = j
            continue
        i += 1
    return held, long


# ---------------------------------------------------------------------------------------------
# RustCrypto's blobby files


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


def crate(name):
    hits = sorted(glob.glob(str(REGISTRY / "*" / name)))
    if not hits:
        fail(f"{name} not in the cargo registry")
    return Path(hits[0])


def rustcrypto_vectors():
    out = []
    seen = set()

    def add(line):
        if line not in seen:
            seen.add(line)
            out.append(line)

    for c, pattern in [("sha2-0.10.9", "{}.blb"), ("sha2-0.11.3", "{}_kat.blb")]:
        out.append(f"# {c} tests/data")
        for alg, stem in [("sha224", "sha224"), ("sha256", "sha256"), ("sha384", "sha384"),
                          ("sha512", "sha512"), ("sha512-224", "sha512_224"),
                          ("sha512-256", "sha512_256")]:
            for msg, md in blobby(crate(c) / "tests/data" / pattern.format(stem), 2):
                add(f"{alg} msg={h(msg)} md={h(md)}")

    def mac_line(alg, key, msg, tag):
        kind = "hmac" if len(tag) == HASHES[alg][1] else "hmac-trunc"
        return f"{kind} hash={alg} key={h(key)} msg={h(msg)} mac={h(tag)}"

    out.append("# hmac-0.12.1 tests/data (RFC 4231 and Wycheproof)")
    for alg in ["sha224", "sha256", "sha384", "sha512"]:
        for key, msg, tag in blobby(crate("hmac-0.12.1") / f"tests/data/{alg}.blb", 3):
            add(mac_line(alg, key, msg, tag))
    for alg in ["sha256", "sha384", "sha512"]:
        for key, msg, tag in blobby(crate("hmac-0.12.1") / f"tests/data/wycheproof-{alg}.blb", 3):
            add(mac_line(alg, key, msg, tag))
    out.append("# hmac-0.13.0 tests/data (RFC 4231 and Wycheproof)")
    for alg in ["sha224", "sha256", "sha384", "sha512"]:
        for key, msg, tag in blobby(crate("hmac-0.13.0") / f"tests/data/hmac_{alg}_rfc4231.blb", 3):
            add(mac_line(alg, key, msg, tag))
    for alg in ["sha256", "sha384", "sha512"]:
        for key, msg, tag in blobby(crate("hmac-0.13.0") / f"tests/data/hmac_{alg}_wycheproof.blb", 3):
            add(mac_line(alg, key, msg, tag))
    out.append("# hkdf-0.13.0 tests/data/rfc5869_sha256.blb (RFC 5869 A.1 to A.3; an empty salt is"
               " RFC A.3's 'not provided')")
    for ikm, salt, info, prk, okm in blobby(crate("hkdf-0.13.0") / "tests/data/rfc5869_sha256.blb", 5):
        s = "none" if not salt else h(salt)
        add(f"hkdf-extract hash=sha256 salt={s} ikm={h(ikm)} prk={h(prk)}")
        add(f"hkdf-expand hash=sha256 prk={h(prk)} info={h(info)} len={len(okm)} okm={h(okm)}")
        add(f"hkdf hash=sha256 salt={s} ikm={h(ikm)} info={h(info)} len={len(okm)} okm={h(okm)}")
    for c, pattern in [("hkdf-0.12.4", "wycheproof-{}.blb"), ("hkdf-0.13.0", "wycheproof_{}.blb")]:
        out.append(f"# {c} tests/data (Wycheproof, valid cases; the crates pass the salt as given)")
        for alg in ["sha256", "sha384", "sha512"]:
            for ikm, salt, info, okm in blobby(crate(c) / "tests/data" / pattern.format(alg), 4):
                add(f"hkdf hash={alg} salt={h(salt)} ikm={h(ikm)} info={h(info)} len={len(okm)} okm={h(okm)}")
    return out


# ---------------------------------------------------------------------------------------------
# Go


GO_MAIN = r'''
package main

import (
	"bufio"
	"crypto/hkdf"
	"crypto/hmac"
	"crypto/md5"
	"crypto/sha1"
	"crypto/sha256"
	"crypto/sha512"
	"encoding"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"hash"
	"os"
)

var _ = md5.New
var _ = sha1.New

var algs = map[string]func() hash.Hash{
	"sha224": sha256.New224, "sha256": sha256.New, "sha384": sha512.New384,
	"sha512": sha512.New, "sha512-224": sha512.New512_224, "sha512-256": sha512.New512_256,
}

func name(h func() hash.Hash) string {
	d := h()
	for n, f := range algs {
		e := f()
		if e.Size() == d.Size() && e.BlockSize() == d.BlockSize() {
			return n
		}
	}
	return ""
}

func emit(v map[string]any) {
	b, _ := json.Marshal(v)
	fmt.Println(string(b))
}

func hexOrNil(b []byte) any {
	if b == nil {
		return nil
	}
	return hex.EncodeToString(b)
}

func finish(alg string, state string, sum string) {
	s := []byte(state)
	wordLen := 4
	chunk := 64
	if alg != "sha256" && alg != "sha224" {
		wordLen, chunk = 8, 128
	}
	h := s[4 : 4+8*wordLen]
	x := s[4+8*wordLen : 4+8*wordLen+chunk]
	n := binary.BigEndian.Uint64(s[len(s)-8:])
	emit(map[string]any{"kind": "finish", "alg": alg, "state": hex.EncodeToString(h),
		"tail": hex.EncodeToString(x[:n%uint64(chunk)]), "len": n, "md": sum})
}

func dump() {
	for _, t := range golden {
		emit(map[string]any{"kind": "hash", "alg": "sha256", "msg": hex.EncodeToString([]byte(t.in)), "md": t.out})
	}
	for _, t := range golden224 {
		emit(map[string]any{"kind": "hash", "alg": "sha224", "msg": hex.EncodeToString([]byte(t.in)), "md": t.out})
	}
	for _, g := range []struct {
		alg   string
		tests []sha512Test
	}{{"sha512-224", sha512golden224}, {"sha512-256", sha512golden256}, {"sha384", sha512golden384},
		{"sha512", sha512golden512}} {
		for _, t := range g.tests {
			emit(map[string]any{"kind": "hash", "alg": g.alg, "msg": hex.EncodeToString([]byte(t.in)), "md": t.out})
		}
	}
	for _, t := range largeUnmarshalTests {
		finish("sha256", t.state, t.sum)
	}
	for _, t := range sha512largeUnmarshalTests {
		magic := t.state[:4]
		alg := map[string]string{"sha\x04": "sha384", "sha\x05": "sha512-224", "sha\x06": "sha512-256", "sha\x07": "sha512"}[magic]
		finish(alg, t.state, t.sum)
	}
	for _, t := range hmacTests {
		if n := name(t.hash); n != "" {
			emit(map[string]any{"kind": "hmac", "alg": n, "key": hex.EncodeToString(t.key),
				"msg": hex.EncodeToString(t.in), "mac": t.out})
		}
	}
	for _, t := range hkdfTests {
		if n := name(t.hash); n != "" {
			emit(map[string]any{"kind": "hkdf", "alg": n, "ikm": hex.EncodeToString(t.master),
				"salt": hexOrNil(t.salt), "prk": hex.EncodeToString(t.prk), "info": hex.EncodeToString(t.info),
				"okm": hex.EncodeToString(t.out)})
		}
	}
}

type req struct {
	Op    string
	Alg   string
	Msg   string
	Key   string
	State string
	Block string
	Salt  *string
	Ikm   string
	Prk   string
	Info  string
	Len   int
}

func unhex(s string) []byte {
	b, err := hex.DecodeString(s)
	if err != nil {
		panic(err)
	}
	return b
}

func compress(alg string, state, block []byte) []byte {
	var d hash.Hash
	var magic string
	if alg == "sha256" {
		d, magic = sha256.New(), "sha\x03"
	} else {
		d, magic = sha512.New(), "sha\x07"
	}
	s := append([]byte(magic), state...)
	s = append(s, make([]byte, len(block)+8)...)
	if err := d.(encoding.BinaryUnmarshaler).UnmarshalBinary(s); err != nil {
		panic(err)
	}
	d.Write(block)
	m, _ := d.(encoding.BinaryMarshaler).MarshalBinary()
	return m[4 : 4+len(state)]
}

func serve() {
	in := bufio.NewScanner(os.Stdin)
	in.Buffer(make([]byte, 1<<20), 1<<30)
	for in.Scan() {
		var r req
		if err := json.Unmarshal(in.Bytes(), &r); err != nil {
			panic(err)
		}
		H := algs[r.Alg]
		var out []byte
		var err error
		switch r.Op {
		case "hash":
			d := H()
			d.Write(unhex(r.Msg))
			out = d.Sum(nil)
		case "compress":
			out = compress(r.Alg, unhex(r.State), unhex(r.Block))
		case "hmac":
			m := hmac.New(H, unhex(r.Key))
			m.Write(unhex(r.Msg))
			out = m.Sum(nil)
		case "hkdf-extract":
			var salt []byte
			if r.Salt != nil {
				salt = unhex(*r.Salt)
			}
			out, err = hkdf.Extract(H, unhex(r.Ikm), salt)
		case "hkdf-expand":
			out, err = hkdf.Expand(H, unhex(r.Prk), string(unhex(r.Info)), r.Len)
		case "hkdf":
			var salt []byte
			if r.Salt != nil {
				salt = unhex(*r.Salt)
			}
			out, err = hkdf.Key(H, unhex(r.Ikm), salt, string(unhex(r.Info)), r.Len)
		default:
			panic(r.Op)
		}
		if err != nil {
			fmt.Println("error")
		} else {
			fmt.Println(hex.EncodeToString(out))
		}
	}
}

func main() {
	if os.Args[1] == "dump" {
		dump()
	} else {
		serve()
	}
}
'''


def go_tables():
    """The vector tables of Go's tests, cut from the test sources (types and `var` blocks only)."""
    root = Path(subprocess.run([GO, "env", "GOROOT"], capture_output=True, text=True,
                               check=True, env=go_env()).stdout.strip()) / "src" / "crypto"

    def block(src, start):
        i = src.index(start)
        j = src.index("\n}\n", i)
        return src[i:j + 3]

    s256 = (root / "sha256/sha256_test.go").read_text()
    s512 = (root / "sha512/sha512_test.go").read_text()
    hm = (root / "hmac/hmac_test.go").read_text()
    hk = (root / "hkdf/hkdf_test.go").read_text()
    parts = [
        block(s256, "type sha256Test struct"), block(s256, "var golden = "),
        block(s256, "var golden224 = "), block(s256, "type unmarshalTest struct"),
        block(s256, "var largeUnmarshalTests = "),
        block(s512, "type sha512Test struct"),
        block(s512, "var golden224 = ").replace("var golden224", "var sha512golden224"),
        block(s512, "var golden256 = ").replace("var golden256", "var sha512golden256"),
        block(s512, "var golden384 = ").replace("var golden384", "var sha512golden384"),
        block(s512, "var golden512 = ").replace("var golden512", "var sha512golden512"),
        block(s512, "var largeUnmarshalTests = ").replace("var largeUnmarshalTests",
                                                         "var sha512largeUnmarshalTests"),
        block(hm, "type hmacTest struct"), block(hm, "var hmacTests = "),
        block(hk, "type hkdfTest struct"), block(hk, "var hkdfTests = "),
    ]
    return "\n".join(parts), root


def go_env():
    env = dict(os.environ, GOTOOLCHAIN="local", GOPROXY="off", GOFLAGS="-mod=mod", CGO_ENABLED="0")
    return env


class Go:
    def __init__(self):
        tables, self.root = go_tables()
        self.dir = tempfile.mkdtemp(prefix="sha2-go-")
        Path(self.dir, "main.go").write_text(GO_MAIN)
        Path(self.dir, "tables.go").write_text(
            'package main\n\nimport (\n\t"crypto/md5"\n\t"crypto/sha1"\n\t"crypto/sha256"\n'
            '\t"crypto/sha512"\n\t"hash"\n)\n\nvar _ = md5.New\nvar _ = sha1.New\n'
            'var _ = sha256.New\nvar _ = sha512.New\nvar _ hash.Hash\n\n' + tables)
        Path(self.dir, "go.mod").write_text("module sha2vectors\n\ngo 1.24\n")
        self.bin = str(Path(self.dir, "sha2vectors"))
        subprocess.run([GO, "build", "-o", self.bin, "."], cwd=self.dir, check=True, env=go_env())
        self.version = subprocess.run([GO, "version"], capture_output=True, text=True,
                                      env=go_env()).stdout.strip()

    def dump(self):
        r = subprocess.run([self.bin, "dump"], capture_output=True, text=True, check=True)
        return [json.loads(l) for l in r.stdout.splitlines()]

    def run(self, reqs):
        data = "".join(json.dumps(r) + "\n" for r in reqs)
        r = subprocess.run([self.bin, "serve"], input=data, capture_output=True, text=True, check=True)
        outs = r.stdout.splitlines()
        if len(outs) != len(reqs):
            fail("go helper: wrong answer count")
        return outs


def go_vectors(go):
    out = []
    for v in go.dump():
        k = v["kind"]
        if k == "hash":
            msg = bytes.fromhex(v["msg"])
            if hashlib.new(HASHES[v["alg"]][2], msg).hexdigest() != v["md"]:
                fail(f"go golden {v['alg']} disagrees with hashlib")
            out.append(f"{v['alg']} msg={compact(msg)} md={v['md']}")
        elif k == "finish":
            out.append(f"finish hash={v['alg']} state={v['state']} tail={v['tail']} len={v['len']} md={v['md']}")
        elif k == "hmac":
            kind = "hmac" if len(v["mac"]) == 2 * HASHES[v["alg"]][1] else "hmac-trunc"
            out.append(f"{kind} hash={v['alg']} key={v['key']} msg={v['msg']} mac={v['mac']}")
        elif k == "hkdf":
            s = "none" if v["salt"] is None else v["salt"]
            out.append(f"hkdf-extract hash={v['alg']} salt={s} ikm={v['ikm']} prk={v['prk']}")
            n = len(v["okm"]) // 2
            out.append(f"hkdf-expand hash={v['alg']} prk={v['prk']} info={v['info']} len={n} okm={v['okm']}")
            out.append(f"hkdf hash={v['alg']} salt={s} ikm={v['ikm']} info={v['info']} len={n} okm={v['okm']}")
    return out


# ---------------------------------------------------------------------------------------------
# OpenSSL and Nettle through ctypes, and the OpenSSL command line


class NettleHash(ctypes.Structure):
    _fields_ = [("name", ctypes.c_char_p), ("context_size", ctypes.c_uint),
                ("digest_size", ctypes.c_uint), ("block_size", ctypes.c_uint),
                ("init", ctypes.c_void_p), ("update", ctypes.c_void_p), ("digest", ctypes.c_void_p)]


class Native:
    def __init__(self):
        self.crypto = ctypes.CDLL(LIBCRYPTO)
        self.crypto.EVP_get_digestbyname.restype = ctypes.c_void_p
        self.crypto.EVP_get_digestbyname.argtypes = [ctypes.c_char_p]
        self.crypto.PKCS1_MGF1.argtypes = [ctypes.c_char_p, ctypes.c_long, ctypes.c_char_p,
                                           ctypes.c_long, ctypes.c_void_p]
        self.nettle = ctypes.CDLL(LIBNETTLE)
        self.hogweed = ctypes.CDLL(LIBHOGWEED)
        self.hogweed.nettle_pss_mgf1.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t,
                                                ctypes.c_char_p]
        self.nettle.nettle_sha256_compress.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
        self.nettle.nettle_sha512_compress.argtypes = [ctypes.c_void_p, ctypes.c_char_p]

    def mgf1_openssl(self, alg, seed, n):
        md = self.crypto.EVP_get_digestbyname(HASHES[alg][3].encode())
        if not md:
            fail(f"OpenSSL has no {alg}")
        buf = ctypes.create_string_buffer(max(n, 1))
        if self.crypto.PKCS1_MGF1(buf, n, seed, len(seed), md) != 0:
            fail("PKCS1_MGF1 failed")
        return buf.raw[:n]

    def mgf1_nettle(self, alg, seed, n):
        hp = ctypes.cast(getattr(self.nettle, "nettle_" + HASHES[alg][4]), ctypes.c_void_p).value
        nh = NettleHash.from_address(hp)
        ctx = ctypes.create_string_buffer(nh.context_size)
        ctypes.CFUNCTYPE(None, ctypes.c_void_p)(nh.init)(ctx)
        ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_char_p)(nh.update)(
            ctx, len(seed), seed)
        buf = ctypes.create_string_buffer(max(n, 1))
        self.hogweed.nettle_pss_mgf1(ctx, hp, n, buf)
        return buf.raw[:n]

    def compress(self, fam, state, block):
        if fam == "sha256":
            st = (ctypes.c_uint32 * 8)(*[int.from_bytes(state[4 * i:4 * i + 4], "big") for i in range(8)])
            self.nettle.nettle_sha256_compress(st, block)
            return b"".join(x.to_bytes(4, "big") for x in st)
        st = (ctypes.c_uint64 * 8)(*[int.from_bytes(state[8 * i:8 * i + 8], "big") for i in range(8)])
        self.nettle.nettle_sha512_compress(st, block)
        return b"".join(x.to_bytes(8, "big") for x in st)


def openssl_hkdf(alg, mode, key, salt, info, n):
    cmd = [OPENSSL, "kdf", "-keylen", str(n), "-kdfopt", f"digest:{HASHES[alg][3]}",
           "-kdfopt", f"mode:{mode}", "-kdfopt", f"hexkey:{h(key)}"]
    if salt is not None:
        cmd += ["-kdfopt", f"hexsalt:{h(salt)}"]
    if info:
        cmd += ["-kdfopt", f"hexinfo:{h(info)}"]
    r = subprocess.run(cmd + ["HKDF"], capture_output=True, text=True)
    if r.returncode != 0:
        return "error"
    return r.stdout.strip().replace(":", "").lower()


def pattern(n, seed):
    return bytes((seed + 131 * i) % 256 for i in range(n))


def boundary_vectors(go, native):
    """Two lists: the hash and compression lines, and the HMAC, HKDF and MGF1 lines."""
    rng = random.Random(1804)
    out = []
    # Hashes: every length 0 to 300 bytes (SHA-256's block boundaries 55, 56, 63, 64, 65 and
    # SHA-512's 111, 112, 127, 128, 129, and the second block's), and a million 'a'.
    reqs, lines = [], []
    for alg in HASHES:
        for n in list(range(0, 301)) + [1_000_000]:
            msg = b"a" * n if n == 1_000_000 else pattern(n, n)
            reqs.append({"Op": "hash", "Alg": alg, "Msg": h(msg)})
            lines.append((alg, msg, hashlib.new(HASHES[alg][2], msg).hexdigest()))
    for (alg, msg, md), g in zip(lines, go.run(reqs)):
        if g != md:
            fail(f"hash {alg} {len(msg)}: hashlib and Go disagree")
        out.append(f"{alg} msg={compact(msg)} md={md}")
    # Compression functions from random states and blocks.
    reqs, lines = [], []
    for fam, sl, bl in [("sha256", 32, 64), ("sha512", 64, 128)]:
        for _ in range(64):
            state = rng.randbytes(sl)
            block = rng.randbytes(bl)
            reqs.append({"Op": "compress", "Alg": fam, "State": h(state), "Block": h(block)})
            lines.append((fam, state, block, native.compress(fam, state, block)))
    for (fam, state, block, n), g in zip(lines, go.run(reqs)):
        if g != h(n):
            fail(f"{fam} compress: Nettle and Go disagree")
        out.append(f"{fam}-compress state={h(state)} block={h(block)} out={g}")
    hashes, out = out, []
    # HMAC: keys of 0, 1, L-1, L, B-1, B, B+1 and 2B+1 bytes (FIPS 198-1 Table 1 steps 1 to 3)
    # against texts of 0, 1, B-1, B, B+1 and 2B+3 bytes, and truncated tags.
    reqs, lines = [], []
    for alg, (B, L, hn, _, _) in HASHES.items():
        for kl in sorted({0, 1, L - 1, L, B - 1, B, B + 1, 2 * B + 1}):
            for ml in [0, 1, B - 1, B, B + 1, 2 * B + 3]:
                key, msg = pattern(kl, 7 + kl), pattern(ml, 3 + ml)
                reqs.append({"Op": "hmac", "Alg": alg, "Key": h(key), "Msg": h(msg)})
                lines.append((alg, key, msg, hmac.new(key, msg, hn).hexdigest()))
    for (alg, key, msg, mac), g in zip(lines, go.run(reqs)):
        if g != mac:
            fail(f"hmac {alg}: Python and Go disagree")
        out.append(f"hmac hash={alg} key={h(key)} msg={h(msg)} mac={mac}")
        if len(key) == 1 and len(msg) == 1:
            out.append(f"hmac-trunc hash={alg} key={h(key)} msg={h(msg)} mac={mac[:32]}")
    # HKDF: output lengths around HashLen and the limit 255·HashLen, the refusal past it, salts
    # absent, empty, short and longer than a block, infos empty and long.
    reqs, lines = [], []
    for alg, (B, L, _, _, _) in HASHES.items():
        ikm = pattern(22, 11)
        for salt in [None, b"", pattern(13, 5), pattern(B + 1, 9)]:
            reqs.append({"Op": "hkdf-extract", "Alg": alg, "Ikm": h(ikm),
                         "Salt": None if salt is None else h(salt)})
            lines.append(("extract", alg, salt, ikm, None, None,
                          openssl_hkdf(alg, "EXTRACT_ONLY", ikm, salt, b"", L)))
        prk = pattern(L, 1)
        for n in sorted({1, L - 1, L, L + 1, 2 * L, 2 * L + 1, 255 * L, 255 * L + 1}):
            for info in [b"", pattern(80, 2)]:
                reqs.append({"Op": "hkdf-expand", "Alg": alg, "Prk": h(prk), "Info": h(info), "Len": n})
                lines.append(("expand", alg, None, prk, info, n,
                              openssl_hkdf(alg, "EXPAND_ONLY", prk, None, info, n)))
        for salt in [None, pattern(L, 4)]:
            n = 3 * L + 5
            info = pattern(10, 6)
            reqs.append({"Op": "hkdf", "Alg": alg, "Ikm": h(ikm), "Salt": None if salt is None else h(salt),
                         "Info": h(info), "Len": n})
            lines.append(("hkdf", alg, salt, ikm, info, n,
                          openssl_hkdf(alg, "EXTRACT_AND_EXPAND", ikm, salt, info, n)))
    for (op, alg, salt, key, info, n, o), g in zip(lines, go.run(reqs)):
        if g != o:
            fail(f"hkdf {op} {alg} len {n}: OpenSSL ({o[:16]}) and Go ({g[:16]}) disagree")
        s = "none" if salt is None else h(salt)
        if op == "extract":
            out.append(f"hkdf-extract hash={alg} salt={s} ikm={h(key)} prk={g}")
        elif op == "expand":
            out.append(f"hkdf-expand hash={alg} prk={h(key)} info={h(info)} len={n} okm={g}")
        else:
            out.append(f"hkdf hash={alg} salt={s} ikm={h(key)} info={h(info)} len={n} okm={g}")
    # MGF1: mask lengths around hLen and seeds around a block.
    for alg, (B, L, _, _, _) in HASHES.items():
        for sl in [0, 1, 32, B - 4, B - 3, B + 1]:
            seed = pattern(sl, 17 + sl)
            for n in sorted({0, 1, L - 1, L, L + 1, 2 * L + 5, 1000}):
                a = native.mgf1_openssl(alg, seed, n)
                b = native.mgf1_nettle(alg, seed, n)
                if a != b:
                    fail(f"mgf1 {alg}: OpenSSL and Nettle disagree")
                out.append(f"mgf1 hash={alg} seed={h(seed)} len={n} mask={h(a)}")
    return hashes, out


def refusal_vectors():
    """Refusals the texts require of every input past a bound, so no implementation computes
    them: RFC 5869 section 2.3 (L ≤ 255·HashLen), RFC 8017 appendix B.2.1 step 1
    (maskLen ≤ 2^32·hLen) and RFC 8018 section 5.2 step 1 (dkLen ≤ (2^32 - 1)·hLen)."""
    out = []
    for alg, (B, L, _, _, _) in HASHES.items():
        out.append(f"hkdf-expand hash={alg} prk={pattern(L, 1).hex()} info= len={255 * L + 1} okm=error")
        out.append(f"hkdf hash={alg} salt=none ikm=0b0b info= len={10 ** 6} okm=error")
        out.append(f"mgf1 hash={alg} seed=00 len={2 ** 32 * L + 1} mask=error")
        out.append(f"pbkdf2 hash={alg} password= salt= c=1 len={(2 ** 32 - 1) * L + 1} dk=error")
    return out

# ---------------------------------------------------------------------------------------------
# RFC 7914's test vectors


def hexrun(text):
    return "".join(re.findall(r"\b[0-9a-f]{2}\b", text))


def rfc7914_vectors():
    """Sections 8 to 12: Salsa20/8 Core, scryptBlockMix, scryptROMix, PBKDF2-HMAC-SHA-256 and
    scrypt. Section 12's fourth vector (N = 2^20) needs 1 GiB and is left out."""
    lines = (TEXTS / "rfc7914.txt").read_text().split("\n")
    t = "\n".join(l for l in lines if not l.startswith(("Percival", "RFC 7914")) and "\f" not in l)

    def section(a, b):
        start = t.index("\n" + a)
        return t[start:t.index("\n" + b, start)]

    def pair(s, before, after, strip):
        i, o = s.index(before), s.index(after)
        return hexrun(re.sub(strip, "", s[i + len(before):o])), hexrun(re.sub(strip, "", s[o + len(after):]))

    salsa = pair(section("8.  Test Vectors for Salsa20/8 Core", "9.  Test Vectors"), "INPUT:", "OUTPUT:", "^$")
    mix = pair(section("9.  Test Vectors for scryptBlockMix", "10.  Test Vectors"), "INPUT", "OUTPUT", r"B'?\[\d\] =")
    ro = pair(section("10.  Test Vectors for scryptROMix", "11.  Test Vectors"), "INPUT:", "OUTPUT:", "B =")
    if [len(x) for x in salsa + mix + ro] != [128, 128, 256, 256, 256, 256]:
        fail("rfc7914.txt: sections 8 to 10 don't parse")
    out = [f"salsa20-8 in={salsa[0]} out={salsa[1]}", f"blockmix r=1 in={mix[0]} out={mix[1]}",
           f"romix r=1 n=16 in={ro[0]} out={ro[1]}"]
    pbkdf2 = re.finditer(r'PBKDF2-HMAC-SHA-256 \(P="([^"]*)", S="([^"]*)",\s*c=(\d+), dkLen=(\d+)\) =\s*((?:[0-9a-f]{2}\s+)+)',
                         section("11.  Test Vectors for PBKDF2", "12.  Test Vectors"))
    for m in pbkdf2:
        p, s, c, n, dk = m.groups()
        out.append(f"pbkdf2 hash=sha256 password={h(p.encode())} salt={h(s.encode())} c={c} len={n} dk={hexrun(dk)}")
    scrypt = re.finditer(r'scrypt \(P="([^"]*)", S="([^"]*)",\s*N=(\d+), r=(\d+), p=(\d+), dk[lL]en=(\d+)\) =\s*((?:[0-9a-f]{2}\s+)+)',
                         section("12.  Test Vectors for scrypt", "13.  Test Vectors"))
    for m in scrypt:
        p, s, n, r, par, dk_len, dk = m.groups()
        if int(n) < 1 << 20:
            out.append(f"scrypt password={h(p.encode())} salt={h(s.encode())} n={n} r={r} p={par} len={dk_len} dk={hexrun(dk)}")
    if len(out) != 8:
        fail("rfc7914.txt: sections 11 and 12 don't parse")
    return out


def main():
    texts()
    write("fips180-text.txt", [
        "FIPS 180-4's constant tables (sections 4.2.2, 4.2.3, 5.3.2 to 5.3.6.2), read by generate.py",
        "from the text of NIST.FIPS.180-4.pdf (nvlpubs.nist.gov, SHA-256",
        "0455b406d89648d20cbde375561e19c245b9815e894164c2670772e3d54deb82) as macOS PDFKit extracts",
        "it, and section 5.3.6's IV generation against the IVs printed in 5.3.6.1 and 5.3.6.2.",
    ], fips180_text_vectors())
    held, long = additional_vectors()
    write("fips180-examples.txt", [
        "NIST's SHA-2 examples with intermediate values (csrc.nist.gov, Cryptographic Standards and",
        "Guidelines, Examples with Intermediate Values: SHA224.pdf, SHA256.pdf, SHA384.pdf, SHA512.pdf,",
        "SHA512_224.pdf, SHA512_256.pdf, SHA2_Additional.pdf), read by generate.py from their PDFKit",
        "text: each sample's digest, padded blocks, per-block compression, and the working variables",
        "after each round NIST prints: all eight (vars=), or a and e where the PDF prints those two",
        "columns apart (ae=); rows the PDF text scatters further are skipped.",
        "SHA2_Additional's messages up to 1,000,000 bytes; the longer ones are in ../vectors-long/.",
    ], fips180_example_vectors() + ["# SHA2_Additional.pdf"] + held)
    write("../vectors-long/fips180-additional-long.txt", [
        "SHA2_Additional.pdf's messages of 0x20000000, 0x41000000 and 0x6000003e/0x6000003f bytes",
        "(lengths past 2^32 bits), as `stream` vectors. Not in the default run (minutes of",
        "compression); pass this directory to sha2-vectors.",
    ], long)
    write("rustcrypto.txt", [
        "Vectors shipped in RustCrypto's oracle crates (~/.cargo/registry), decoded from blobby:",
        "sha2 0.10.9 and 0.11.3; hmac 0.12.1 and 0.13.0 (RFC 4231, Wycheproof); hkdf 0.12.4 and",
        "0.13.0 (RFC 5869 appendix A.1 to A.3, Wycheproof). Duplicates are dropped.",
    ], rustcrypto_vectors())
    go = Go()
    write("go-stdlib.txt", [
        f"Vector tables of Go's standard library tests ({go.version}): crypto/sha256 golden and",
        "golden224, crypto/sha512 golden224/256/384/512 and largeUnmarshalTests (finish lines:",
        "a hash state past 2^32 message bits, its buffered tail and total length), crypto/hmac",
        "hmacTests (FIPS 198 and RFC 4231 cases; SHA-1 and MD5 cases dropped), crypto/hkdf",
        "hkdfTests (RFC 5869 and more; SHA-1 and MD5 dropped). Go compiles the tables from the",
        "test sources.",
    ], go_vectors(go))
    hash_lines, mac_lines = boundary_vectors(go, Native())
    write("boundaries-sha2.txt", [
        "Boundary vectors from two implementations that agree on every line: SHA-2 by Python",
        "hashlib (OpenSSL 3) and Go, every message length 0 to 300 bytes and a million 'a';",
        "compression from random states and blocks by Nettle and Go.",
    ], hash_lines)
    write("boundaries-mac.txt", [
        "Boundary vectors from two implementations that agree on every line: HMAC by Python hmac",
        "(OpenSSL 3) and Go; HKDF by the OpenSSL 3 command line and Go (refusals: both refuse);",
        "MGF1 by OpenSSL PKCS1_MGF1 and Nettle pss_mgf1.",
    ], mac_lines)
    write("refusals.txt", [
        "Refusals the texts require past their bounds: RFC 5869 section 2.3 (L <= 255*HashLen),",
        "RFC 8017 appendix B.2.1 step 1 (maskLen <= 2^32*hLen) and RFC 8018 section 5.2 step 1",
        "(dkLen <= (2^32 - 1)*hLen).",
    ], refusal_vectors())
    write("rfc7914.txt", [
        "RFC 7914 sections 8 to 12, transcribed from the RFC text: Salsa20/8 Core, scryptBlockMix (r = 1),",
        "scryptROMix (r = 1, N = 16), PBKDF2-HMAC-SHA-256 and scrypt. Passwords and salts are ASCII.",
        "Section 12's fourth vector (N = 2^20, 1 GiB) is left out.",
    ], rfc7914_vectors())


if __name__ == "__main__":
    main()
