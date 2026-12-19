#!/usr/bin/env python3
"""Writes hex.txt: known answers for ct-hex's decode, padded decode, encode and digit values,
computed from the alphabet written out below, an oracle that shares no code with the crate
(Python's own bytes.fromhex skips whitespace, so it is not used).

Each line is `op args expected`; inputs are byte strings written as hex ("-" for empty), so any
byte, a space or a non-ASCII one included, can be an input:
  nib  X e l          the value of byte X as a digit of either case (e) and of lowercase only
                      (l), "-" for none
  dec  A IN OUT       decode of IN with alphabet A (E either case, L lowercase): the bytes OUT,
                      or "odd", or "bad:N" for the first byte outside the alphabet at index N
  pad  A IN OUT       the padded decode (an odd count read with a leading 0): bytes or "bad:N"
  enc  C IN OUT       encode of bytes IN in case C (L or U): the digits OUT, as text
Inputs are edge cases and a fixed pseudo-random sample (seed 1), so the file is reproducible:
`python3 generate_hex.py > hex.txt`.
"""
import random

LOWER = "0123456789abcdef"
UPPER = "0123456789ABCDEF"


def value(byte, either):
    c = chr(byte)
    if c in LOWER:
        return LOWER.index(c)
    if either and c in UPPER:
        return UPPER.index(c)
    return None


def first_bad(digits, either):
    for i, b in enumerate(digits):
        if value(b, either) is None:
            return i
    return None


def decode(digits, either):
    if len(digits) % 2:
        return "odd"
    bad = first_bad(digits, either)
    if bad is not None:
        return f"bad:{bad}"
    out = bytes(value(digits[i], either) * 16 + value(digits[i + 1], either)
                for i in range(0, len(digits), 2))
    return out.hex() or "-"


def padded(digits, either):
    bad = first_bad(digits, either)
    if bad is not None:
        return f"bad:{bad}"
    if len(digits) % 2:
        digits = b"0" + digits
    return decode(digits, either)


def encode(data, upper):
    alphabet = UPPER if upper else LOWER
    return "".join(alphabet[b >> 4] + alphabet[b & 15] for b in data) or "-"


def text(data):
    return data.hex() or "-"


def main():
    rng = random.Random(1)
    out = []
    for b in range(256):
        e, l = value(b, True), value(b, False)
        out.append(f"nib {b:02x} {'-' if e is None else e} {'-' if l is None else l}")
    inputs = [b"", b"0", b"00", b"0g", b"g0", b"ff", b"FF", b"fF", b"abc", b"0123456789abcdef",
              b"0123456789ABCDEF", b"AbCdEf09", b"00 ff", b" 00", b"00\n", b"0x00", b"/:@G`g",
              "ffé0".encode(), b"\x00\x00", b"\xff\xfe", bytes(64), b"z" * 64]
    secret = rng.randbytes(32)
    inputs += [encode(secret, False).encode(), encode(secret, True).encode()]
    for n in (1, 2, 3, 7, 8, 15, 16, 31, 32, 33, 64, 65, 200):
        inputs.append(bytes(rng.choice(b"0123456789abcdefABCDEF") for _ in range(n)))
    for n in (2, 16, 64):
        good = bytearray(rng.choice(b"0123456789abcdef") for _ in range(n))
        for i in (0, n // 2, n - 1):
            for bad in (0x2f, 0x3a, 0x40, 0x47, 0x60, 0x67, 0x80, 0xff):
                broken = bytearray(good)
                broken[i] = bad
                inputs.append(bytes(broken))
    for data in inputs:
        for a, either in (("E", True), ("L", False)):
            out.append(f"dec {a} {text(data)} {decode(data, either)}")
            out.append(f"pad {a} {text(data)} {padded(data, either)}")
    blobs = [b"", b"\x00", b"\x09", b"\x0a", b"\xff", bytes(range(256)), secret]
    blobs += [rng.randbytes(n) for n in (1, 3, 31, 33, 100)]
    for data in blobs:
        out.append(f"enc L {text(data)} {encode(data, False)}")
        out.append(f"enc U {text(data)} {encode(data, True)}")
    print("\n".join(out))


main()
