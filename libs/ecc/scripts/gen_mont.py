#!/usr/bin/env python3
"""Writes ecc-field's four- and six-limb Montgomery arithmetic, crates/field/src/mont4.rs and
mont6.rs.

The functions are `mont::mul`'s, `mont::square`'s and `mont::sub_mod`'s algorithms for N = 4 and
N = 6 written out as straight-line code, one `let` per limb step. LLVM keeps the generic loops
rolled at six limbs, and the rolled loop costs P-384's multiplication about 15% more instructions
on aarch64 than the straight-line form. At four limbs it unrolls them, and P-256's ECDH takes
1.13 million instructions on aarch64 through the loops against 1.02 million straight-line. A Rust
macro can't count limbs, and Aeneas extracts straight-line code as it is. The modulus stays a
parameter, so the code serves any field of that limb count, and the callers inline it where the
modulus is a constant.

- `mul`: the 2N-limb product by rows of multiply-accumulates, then N Montgomery reduction rounds
  on it (separated operand scanning, Koç, Acar and Kaliski 1996), then one conditional
  subtraction.
- `square`: the N (N - 1) / 2 cross products once, doubled by a shift, plus the N squares, then
  the same reduction.
- `sub`: `a - b`, plus `p` where that borrowed. Each subtraction is written as the addition of the
  complement with a carry in of 1: aarch64 LLVM turns that into one `adcs` chain, and a borrow
  chain into a compare and a flag move per limb.

Usage: gen_mont.py [--check]
"""
import pathlib
import sys

LIMB_COUNTS = (4, 6)
LIMBS = 0
SRC = pathlib.Path(__file__).resolve().parent.parent / "crates/field/src"


class Body:
    def __init__(self):
        self.lines = []
        self.count = 0

    def fresh(self):
        self.count += 1
        return "x%d" % self.count

    def emit(self, line):
        self.lines.append("    " + line)

    def adc(self, a, b, carry):
        out, c = self.fresh(), self.fresh()
        self.emit("let (%s, %s) = adc(%s, %s, %s);" % (out, c, a, b, carry))
        return out, c

    def carry_of_adc(self, a, b, carry):
        c = self.fresh()
        self.emit("let (_, %s) = adc(%s, %s, %s);" % (c, a, b, carry))
        return c

    def carry_of_mac(self, a, b, c, carry):
        hi = self.fresh()
        self.emit("let (_, %s) = mac(%s, %s, %s, %s);" % (hi, a, b, c, carry))
        return hi

    def mac(self, a, b, c, carry):
        lo, hi = self.fresh(), self.fresh()
        self.emit("let (%s, %s) = mac(%s, %s, %s, %s);" % (lo, hi, a, b, c, carry))
        return lo, hi


def reduce(body, wide):
    """`LIMBS` Montgomery rounds on the double-length `wide`, then the conditional subtraction of `p`."""
    w = list(wide)
    high = "0"
    for i in range(LIMBS):
        q = body.fresh()
        body.emit("let %s = %s.wrapping_mul(inv);" % (q, w[i]))
        carry = body.carry_of_mac(w[i], q, "p[0]", "0")
        for j in range(1, LIMBS):
            w[i + j], carry = body.mac(w[i + j], q, "p[%d]" % j, carry)
        w[i + LIMBS], high = body.adc(w[i + LIMBS], carry, high)
    value = w[LIMBS:]
    # `value + high 2^(64 LIMBS)` is below 2p; subtract p, by adding its complement, where that doesn't
    # borrow.
    difference = []
    carry = "1"
    for j in range(LIMBS):
        limb, carry = body.adc(value[j], "!p[%d]" % j, carry)
        difference.append(limb)
    carry = body.carry_of_adc(high, "u64::MAX", carry)
    keep = body.fresh()
    body.emit("let %s = mask_of_bit(%s);" % (keep, carry))
    body.emit(
        "select(&[%s], &[%s], %s)" % (", ".join(value), ", ".join(difference), keep)
    )


def product(body):
    w = ["0"] * (2 * LIMBS)
    for i in range(LIMBS):
        carry = "0"
        for j in range(LIMBS):
            w[i + j], carry = body.mac(w[i + j], "a[%d]" % i, "b[%d]" % j, carry)
        w[i + LIMBS] = carry
    return w


def square_product(body):
    w = ["0"] * (2 * LIMBS)
    for i in range(LIMBS - 1):
        carry = "0"
        for j in range(i + 1, LIMBS):
            w[i + j], carry = body.mac(w[i + j], "a[%d]" % i, "a[%d]" % j, carry)
        w[i + LIMBS] = carry
    assert w[0] == "0" and w[2 * LIMBS - 1] == "0"
    doubled = ["0"]
    for k in range(1, 2 * LIMBS - 1):
        limb = body.fresh()
        if k == 1:
            body.emit("let %s = %s << 1;" % (limb, w[1]))
        else:
            body.emit("let %s = (%s << 1) | (%s >> 63);" % (limb, w[k], w[k - 1]))
        doubled.append(limb)
    top = body.fresh()
    body.emit("let %s = %s >> 63;" % (top, w[2 * LIMBS - 2]))
    doubled.append(top)
    carry = "0"
    for i in range(LIMBS - 1):
        doubled[2 * i], high = body.mac(doubled[2 * i], "a[%d]" % i, "a[%d]" % i, carry)
        doubled[2 * i + 1], carry = body.adc(doubled[2 * i + 1], high, "0")
    last = LIMBS - 1
    doubled[2 * last], high = body.mac(doubled[2 * last], "a[%d]" % last, "a[%d]" % last, carry)
    limb = body.fresh()
    body.emit("let %s = %s.wrapping_add(%s);" % (limb, doubled[2 * last + 1], high))
    doubled[2 * last + 1] = limb
    return doubled


def mul():
    body = Body()
    reduce(body, product(body))
    return body.lines


def square():
    body = Body()
    reduce(body, square_product(body))
    return body.lines


def sub():
    body = Body()
    difference = []
    carry = "1"
    for j in range(LIMBS):
        limb, carry = body.adc("a[%d]" % j, "!b[%d]" % j, carry)
        difference.append(limb)
    # A carry out of 0 is a borrow: add p back.
    correction = body.fresh()
    body.emit("let %s = mask_of_bit(%s ^ 1);" % (correction, carry))
    out = []
    carry = "0"
    for j in range(LIMBS - 1):
        limb, carry = body.adc(difference[j], "p[%d] & %s" % (j, correction), carry)
        out.append(limb)
    # The sum wraps past 2^(64 LIMBS) exactly when `p` was added, so its carry out is dropped.
    limb = body.fresh()
    body.emit("let (%s, _) = adc(%s, p[%d] & %s, %s);" % (limb, difference[-1], LIMBS - 1, correction, carry))
    out.append(limb)
    body.emit("[%s]" % ", ".join(out))
    return body.lines


# The callers pass a constant modulus; only inlined into them does LLVM fold its limbs into the
# multiplications, which the measured instruction counts depend on.
INLINE = """#[expect(
    clippy::inline_always,
    reason = "the modulus is a constant only inlined into the caller"
)]
#[inline(always)]"""
SIMILAR = """#[expect(
    clippy::similar_names,
    reason = "generated straight-line code names each limb step by a counter"
)]"""
# clippy.toml's bound on a function's lines.
LINES_MAX = 70
TOO_MANY_LINES = """#[expect(
    clippy::too_many_lines,
    reason = "one straight-line sequence of limb steps, with no branch or loop"
)]"""


WORDS = {4: "four", 6: "six"}


def render():
    n = LIMBS
    header = [
        "// @generated by libs/ecc/scripts/gen_mont.py; do not edit by hand.",
        "",
        "use crate::limbs::{adc, mac, mask_of_bit, select};",
        "",
    ]
    functions = [
        (
            "pub(crate) const fn mul(a: &[u64; %d], b: &[u64; %d], p: &[u64; %d], inv: u64) -> [u64; %d] {" % (n, n, n, n),
            mul(),
        ),
        (
            "pub(crate) const fn square(a: &[u64; %d], p: &[u64; %d], inv: u64) -> [u64; %d] {" % (n, n, n),
            square(),
        ),
        (
            "pub(crate) const fn sub(a: &[u64; %d], b: &[u64; %d], p: &[u64; %d]) -> [u64; %d] {" % (n, n, n, n),
            sub(),
        ),
    ]
    lines = list(header)
    for signature, body in functions:
        similar = [SIMILAR, TOO_MANY_LINES] if len(body) > LINES_MAX else []
        lines += [INLINE] + similar + ["#[rustfmt::skip]", signature] + body + ["}", ""]
    return "\n".join(lines).rstrip("\n") + "\n"


def main():
    global LIMBS
    check = sys.argv[1:] == ["--check"]
    if sys.argv[1:] and not check:
        sys.exit(__doc__)
    for limbs in LIMB_COUNTS:
        LIMBS = limbs
        out = SRC / ("mont%d.rs" % limbs)
        text = render()
        if check:
            if out.read_text() != text:
                sys.exit("%s is stale: run scripts/gen_mont.py" % out)
            continue
        out.write_text(text)


if __name__ == "__main__":
    main()
