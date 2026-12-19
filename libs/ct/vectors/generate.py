#!/usr/bin/env python3
"""Writes choice.txt: known answers for ct-choice's comparisons and selections, computed with
Python's unbounded integers, an oracle that shares no code with the crate.

Each line is `op width a b [choice] expected`, numbers in hex:
  eq  w a b e         e = 1 when a == b (unsigned w-bit words; signed words compare as their bits)
  lt  w a b e         e = 1 when a < b, unsigned
  sel w a b c e       e = b when c = 1, else a
  eqs - A B e         byte strings A and B in hex ("-" for empty), e = 1 when equal
Inputs are each width's edge values and a fixed pseudo-random sample (seed 1), so the file is
reproducible: `python3 generate.py > choice.txt`.
"""
import random

WIDTHS = [8, 16, 32, 64, 128]
SAMPLES = 24

def edges(w):
    m = (1 << w) - 1
    h = 1 << (w - 1)
    return sorted({0, 1, 2, h - 1, h, h + 1, m - 1, m})

def main():
    rng = random.Random(1)
    out = []
    for w in WIDTHS:
        m = (1 << w) - 1
        values = edges(w) + [rng.getrandbits(w) for _ in range(SAMPLES)]
        pairs = [(a, b) for a in edges(w) for b in edges(w)]
        pairs += [(rng.choice(values), rng.choice(values)) for _ in range(SAMPLES)]
        pairs += [(v, v) for v in values[-SAMPLES:]]
        for a, b in pairs:
            out.append(f"eq {w} {a:x} {b:x} {int(a == b)}")
            if w <= 64:
                out.append(f"lt {w} {a:x} {b:x} {int(a < b)}")
            for c in (0, 1):
                out.append(f"sel {w} {a:x} {b:x} {c} {(b if c else a) & m:x}")
    strings = [b"", b"\x00", b"\x01", bytes(16), bytes([0xff] * 16), bytes(range(32))]
    strings += [rng.randbytes(n) for n in (1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64)]
    for a in strings:
        variants = [a]
        if a:
            for i in (0, len(a) // 2, len(a) - 1):
                for bit in (0, 7):
                    b = bytearray(a)
                    b[i] ^= 1 << bit
                    variants.append(bytes(b))
            variants.append(a[:-1])
        variants.append(a + b"\x00")
        for b in variants:
            ha = a.hex() or "-"
            hb = b.hex() or "-"
            out.append(f"eqs - {ha} {hb} {int(a == b)}")
    print("\n".join(out))

main()
