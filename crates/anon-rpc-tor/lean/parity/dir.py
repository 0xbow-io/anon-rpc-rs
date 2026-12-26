"""Writes the head and lex lines of parity/vectors.txt to standard output.

Run from the package directory: python3 -I parity/dir.py > dir.txt

The vectors are the dirclient fuzz corpus and the cases below for `head`, and for `lex` the
directory fuzz corpora's inputs of at most 1 KiB, read as the fuzz targets read them (lossy
UTF-8), excerpts of the 2026-12-19 directory fixtures, and the cases below.
"""

import pathlib
import subprocess

CRATE = pathlib.Path(__file__).resolve().parents[2]
CORPUS = CRATE / "fuzz" / "corpus"
FIXTURES = CRATE / "fixtures" / "dir-2026-12-19"
LEX_LEN_MAX = 1024
EXCERPT_LEN = 6144

OK = b"HTTP/1.0 200 OK\r\n"

HEADS = [
    b"",
    b"\r",
    b"\r\n",
    b"\rX",
    b"\n\r\nHTTP/1.0 200 OK\r\n\r\n",
    b"H",
    b"HTTP/1",
    b"HTTP/1.",
    b"HTTP/1.0",
    b"HTTP/1.2",
    b"HTTP/1.00",
    b"HTTP/2",
    b"HTTP/1.0\r\n",
    b"HTTP/1.2 200 OK\r\n\r\n",
    b"HTTP/2 200 OK\r\n\r\n",
    b"HTTP/1.0  200 OK\r\n\r\n",
    b"HTTP/1.0 20",
    b"HTTP/1.0 200",
    b"HTTP/1.0 20X OK\r\n\r\n",
    b"HTTP/1.0 2000 OK\r\n\r\n",
    b"HTTP/1.0 200X\r\n\r\n",
    b"HTTP/1.1 200\r\n\r\n",
    b"HTTP/1.1 200\n\n",
    b"HTTP/1.1 999 X\r\n\r\n",
    b"HTTP/1.1 000 X\r\n\r\n",
    b"HTTP/1.0 404 Not found\r\n\r\nbody",
    b"HTTP/1.0 200 OK\r",
    b"HTTP/1.0 200 OK\rX",
    b"HTTP/1.0 200 \x80\xff\tok \r\n\r\n",
    b"HTTP/1.0 200 O\x7fK\r\n\r\n",
    b"HTTP/1.0 200 O\x00K\r\n\r\n",
    OK,
    OK + b"\r",
    OK + b"\rX",
    OK + b"X",
    OK + b"X:",
    OK + b"X: a\r\n",
    OK + b"X: a\r\n\r\n",
    OK + b"X: a\n\n",
    OK + b": a\r\n\r\n",
    OK + b"X : a\r\n\r\n",
    OK + b"X\x01: a\r\n\r\n",
    OK + b"X: a\r\n b\r\n\r\n",
    OK + b"X: a\r\n\tb\r\n\r\n",
    OK + b"X: a\rb\r\n\r\n",
    OK + b"X: a\x7fb\r\n\r\n",
    OK + b"X: a\x00b\r\n\r\n",
    OK + b"X: \t a \t\r\n\r\n",
    OK + b"X:\r\n\r\n",
    OK + b"Content-Encoding: deflate\r\n\r\n",
    OK + b"Content-Encoding: identity\r\n\r\n",
    OK + b"Content-Encoding: x-zstd\r\n\r\n",
    OK + b"Content-Encoding: gzip\r\n\r\n",
    OK + b"Content-Encoding: DEFLATE\r\n\r\n",
    OK + b"Content-Encoding: deflate, identity\r\n\r\n",
    OK + b"Content-Encoding:   deflate \t\r\n\r\n",
    OK + b"Content-Encoding:\r\n\r\n",
    OK + b"content-encoding: deflate\r\n\r\n",
    OK + b"Content-Encoding: deflate\r\nContent-Encoding: x-zstd\r\n\r\n",
    OK + b"X: a\r\nContent-Encoding: x-zstd\r\nY: b\r\n\r\nrest",
    OK + b"X: a\r\n" * 32 + b"\r\n",
    OK + b"X: a\r\n" * 32,
    OK + b"X: a\r\n" * 33,
    OK + b"X: a\r\n" * 33 + b"\r\n",
    OK + b"X: " + b"a" * (16384 - len(OK) - 3),
    OK + b"X: " + b"a" * (16384 - len(OK) - 4),
    OK + b"X: " + b"a" * (16384 - len(OK) - 3) + b"\r\n\r\n",
]

LEXES = [
    "",
    "\n",
    "kw",
    "kw\n",
    "kw a b\n",
    "kw\ta  b\t\n",
    "kw \n",
    " kw\n",
    "\tkw\n",
    "kw\x00a\n",
    "\x00\n",
    "kw a\x00b\n",
    "kw\r\n",
    "kw a\r\nnext\n",
    "a\n\nb\n",
    "a\nb",
    "opt kw a\n",
    "-----BEGIN X-----\n",
    "-kw\n",
    "k_w \x01\x7f\n",
    "k\u00e9 a\n",
    "\u00e9\n",
    "k" * 255 + "\n",
    "k" * 255 + " a\n",
    "k" * 256 + "\n",
    "k" * 300 + " a\n",
    "k" * 255 + "\u00e9\n",
    "k" * 254 + "\u00e9 a\n",
    "k" * 253 + "\u00e9 a\n",
    "kw\n-----BEGIN A-----\nQUJD\n-----END A-----\n",
    "kw\n-----BEGIN A-----\nQUJD\n-----END A-----",
    "kw\n-----BEGIN A-----\nQUJD\n-----END A-----\nnext 1\n",
    "kw a\n-----BEGIN A B-----\nQUJD\nREVG\n-----END A B-----\nnext\n",
    "kw\n-----BEGIN -----\n-----END -----\n",
    "kw\n-----BEGIN A-----\n-----END A-----\n",
    "kw\n-----BEGIN A-----\n\n\n-----END A-----\n",
    "kw\n-----BEGIN A-----\nQUJD\n-----END B-----\n",
    "kw\n-----BEGIN A-----\nQUJD\n-----END A----\n",
    "kw\n-----BEGIN A-----\nQUJD\n-----FINISH A-----\n",
    "kw\n-----BEGIN A-----\nQUJD\n",
    "kw\n-----BEGIN A-----\nQUJD",
    "kw\n-----BEGIN A-----",
    "kw\n-----BEGIN A----\nQUJD\n-----END A-----\n",
    "kw\n-----BEGINA-----\n",
    "kw\n-\n",
    "kw\n-",
    "kw\n-----BEGIN A-----\nQU-JD\n-----END A-----\n",
    "kw\n-----BEGIN A-----\r\nQUJD\r\n-----END A-----\r\n",
    "kw\n-----BEGIN A-----\nQUJD\n-----END A-----\n-----BEGIN A-----\n",
    "kw\n-----BEGIN \u00e9-----\nQUJD\n-----END \u00e9-----\n",
]


def lossy(data):
    return data.decode("utf-8", errors="replace")


def corpus(name, len_max=None):
    for path in sorted((CORPUS / name).iterdir()):
        data = path.read_bytes()
        if len_max is None or len(data) <= len_max:
            yield data


def fixture(name):
    return subprocess.run(
        ["zstd", "-dc", str(FIXTURES / name)], check=True, capture_output=True
    ).stdout.decode("utf-8")


def lines_from(text, start, length):
    """The whole lines of `text` that start in [start, start + length)."""
    begin = 0 if start == 0 else text.index("\n", start) + 1
    end = text.find("\n", begin + length)
    return text[begin:] if end < 0 else text[begin : end + 1]


def excerpts():
    for name in ("authority-certs.zst", "microdescs.zst", "consensus-microdesc.zst"):
        text = fixture(name)
        for start in (0, len(text) // 2, max(len(text) - EXCERPT_LEN, 0)):
            yield lines_from(text, start, EXCERPT_LEN)


def main():
    vectors = []
    for data in HEADS + list(corpus("dirclient")):
        vectors.append("head " + data.hex())
    texts = LEXES + list(excerpts())
    for name in ("dir_microdesc", "dir_authcert", "dir_consensus"):
        texts += [lossy(data) for data in corpus(name, LEX_LEN_MAX)]
    for text in texts:
        vectors.append("lex " + text.encode("utf-8").hex())
    unique = list(dict.fromkeys(vectors))
    print("\n".join(unique))


main()
