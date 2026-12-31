#!/usr/bin/env python3
"""Writes crates/field/lean/EccField/Proofs/SafegcdHullData.lean, the data of the Lean proof
of safegcd's 590-step and 885-step bounds: Bernstein's stable hulls and the certificates that the kernel checks.

The proof ports the rational form of Bernstein's 2023 hull-light proof, which HOL Light checks as
DIVSTEP_ENDTOEND_BITS_SIMPLE (Divstep/divstep_bounds.ml). Its two stable hulls, `H0` for
`delta = -1/2` and `H1` for `delta = 1/2`, are the vertex tables of
<https://cr.yp.to/2023/hull-light-20230416.sage> (public domain), lines 1611 to 1774, which this
script reads as data. The kernel checks every fact about them, so a wrong table fails the proof.

Each hull becomes its list of edge constraints `a x + b y <= c` over the integers. Each inclusion
`M H / s^k ⊆ H'` that the proof needs gets one certificate per constraint of `H'`: the two
adjacent constraints of `H` whose Farkas combination implies it, found at the vertex of `H` where
the constraint is tightest. The Lean checker recomputes the combination's multipliers and checks
their signs, so the certificate is two indices.

Usage: gen_safegcd_hull.py <hull-light-20230416.sage> [<output .lean>]
"""
import hashlib
import math
import pathlib
import re
import sys
from fractions import Fraction as F

SAGE_SHA256 = "88574b89d3d5c24f8998ceda31adb573c3ce64fe90986b63745a1fe6166e7014"
OUT = (pathlib.Path(__file__).resolve().parent.parent
       / "crates/field/lean/EccField/Proofs/SafegcdHullData.lean")

# The per-step contraction `s` of hull-light's default (rational) mode.
S = F(30902639, 41749730)
# hull-light's constants, recomputed below and asserted equal.
STRETCH = F(2753, 4096)
LATTICE = F(3047, 2048)
OUTER = (F(8193, 8192), F(379, 512))
PRECISION = 8192


def table(lines, lo, hi):
    pts = []
    for line in lines[lo - 1:hi]:
        m = re.match(r'\s*\((-?\d+(?:/\d+)?),(-?\d+(?:/\d+)?)\), # (\d+)', line)
        if m:
            pts.append((F(m.group(1)), F(m.group(2))))
    return pts


def primitive(v):
    den = math.lcm(*(x.denominator for x in v))
    ints = [int(x * den) for x in v]
    g = math.gcd(*ints)
    return tuple(x // g for x in ints)


def constraints(hull):
    """Edge constraints (a, b, c), a x + b y <= c, of a counterclockwise vertex list."""
    out = []
    for i in range(len(hull)):
        (a0, a1), (b0, b1) = hull[i], hull[(i + 1) % len(hull)]
        out.append(primitive([b1 - a1, a0 - b0, b1 * a0 - b0 * a1]))
    return out


def mat_int(m):
    den = math.lcm(*(x.denominator for row in m for x in row))
    return [[int(x * den) for x in row] for row in m], den


def mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def inv(a):
    d = a[0][0] * a[1][1] - a[0][1] * a[1][0]
    return [[a[1][1] / d, -a[0][1] / d], [-a[1][0] / d, a[0][0] / d]]


def scale(k, a):
    return [[k * x for x in row] for row in a]


def farkas(old, m, den, sp, new):
    """The certificate of `old ⊆ new` under `(m / den) / s^sp`, as the Lean checker checks it."""
    sn, sd = S.numerator, S.denominator
    cert = []
    for d, e, f in new:
        A = sd**sp * (d * m[0][0] + e * m[1][0])
        B = sd**sp * (d * m[0][1] + e * m[1][1])
        C = f * den * sn**sp
        found = None
        for j in range(len(old)):
            (a1, b1, c1), (a2, b2, c2) = old[j], old[(j + 1) % len(old)]
            mu = a1 * b2 - a2 * b1
            l1 = A * b2 - B * a2
            l2 = a1 * B - b1 * A
            if mu > 0 and l1 >= 0 and l2 >= 0 and l1 * c1 + l2 * c2 <= mu * C:
                found = (j, (j + 1) % len(old))
                break
        assert found is not None, "no certificate"
        cert.append(found)
    return cert


def lean_cs(cs):
    return "[" + ",\n  ".join("(%d, %d, %d)" % c for c in cs) + "]"


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    raw = pathlib.Path(sys.argv[1]).read_bytes()
    if hashlib.sha256(raw).hexdigest() != SAGE_SHA256:
        sys.exit("hull-light-20230416.sage does not have the expected SHA-256")
    lines = raw.decode().splitlines()
    out = pathlib.Path(sys.argv[2]) if len(sys.argv) > 2 else OUT
    h0 = table(lines, 1611, 1692)
    h1 = table(lines, 1693, 1774)
    assert len(h0) == 80 and len(h1) == 80
    c0, c1 = constraints(h0), constraints(h1)
    tri = constraints([(F(0), F(0)), (F(1), F(0)), (F(1), F(1))])
    ox, oy = OUTER
    box = [primitive([F(1), F(0), ox]), primitive([F(-1), F(0), ox]),
           primitive([F(0), F(1), oy]), primitive([F(0), F(-1), oy])]

    # The constants, as hull-light derives them from H1.
    lims = [F(c, a * ux + b * uy) for ux, uy in [(1, 0), (1, 1)] for a, b, c in c1 if a * ux + b * uy > 0]
    assert STRETCH == F(math.floor(PRECISION * min(lims)), PRECISION)
    assert ox == F(math.ceil(PRECISION * max(x for x, _ in h1)), PRECISION)
    assert oy == F(math.ceil(PRECISION * max(y for _, y in h1)), PRECISION)

    up0 = [[F(1), F(0)], [F(0), F(1, 2)]]
    up1 = [[F(1), F(0)], [F(1, 2), F(1, 2)]]
    down = [[F(0), F(1)], [F(-1, 2), F(1, 2)]]
    k33 = F(33, 32)
    du2 = inv(mul(mul(down, up0), up0))
    incs = [
        ("t0", up0, 1, "H0", c0, "H1", c1),
        ("t1", up1, 1, "H0", c0, "H1", c1),
        ("t3", down, 1, "H1", c1, "H1", c1),
        ("t5", mul(down, up0), 2, "H1", c1, "H0", c0),
        ("tm2", mul(mul(mul(up0, down), up0), up0), 4, "H1", c1, "H0", c0),
        ("tm1", mul(mul(mul(up1, down), up0), up0), 4, "H1", c1, "H0", c0),
        ("tm4", scale(k33, mul(du2, mul(mul(mul(mul(up0, down), up0), up0), up0))), 2, "H1", c1, "H1", c1),
        ("tm3", scale(k33, mul(du2, mul(mul(mul(mul(up1, down), up0), up0), up0))), 2, "H1", c1, "H1", c1),
        ("init", scale(STRETCH, [[F(1), F(0)], [F(0), F(1)]]), 0, "tri", tri, "H1", c1),
        ("outer", [[F(1), F(0)], [F(0), F(1)]], 0, "H1", c1, "box", box),
    ]
    body = []
    for name, m, sp, oname, old, nname, new in incs:
        mi, den = mat_int(m)
        cert = farkas(old, mi, den, sp, new)
        body.append(
            f"/-- `{oname}` maps into `{nname}` under `[{mi[0][0]} {mi[0][1]}; {mi[1][0]} {mi[1][1]}] / "
            f"({den} s^{sp})`. -/\n"
            f"def {name} : Inc := ⟨{mi[0][0]}, {mi[0][1]}, {mi[1][0]}, {mi[1][1]}, {den}, {sp}, "
            f"{oname}, {nname},\n  {cert}⟩")

    text = f"""/-
Generated by libs/ecc/scripts/gen_safegcd_hull.py from hull-light-20230416.sage (sha256
{SAGE_SHA256[:32]}
{SAGE_SHA256[32:]}): Bernstein's stable hulls and the inclusion certificates of the
safegcd bound's proof, which `SafegcdHull.lean` checks in the kernel. Do not edit.
-/
namespace ecc_field.Hull

/-- Constraints `a x + b y ≤ c`, one per edge of a convex polygon. -/
abbrev Cs := List (Int × Int × Int)

/-- An inclusion to check: `[m00 m01; m10 m11] / (den s^sp)` maps `old` into `new`, with one
certificate per constraint of `new`, the indices of two adjacent constraints of `old`. -/
structure Inc where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int
  den : Int
  sp : Nat
  old : Cs
  new : Cs
  cert : List (Nat × Nat)

/-- The stable hull of `delta = -1/2`: hull-light's `H0`, 80 edges. -/
def H0 : Cs := {lean_cs(c0)}

/-- The stable hull of `delta = 1/2`: hull-light's `H1`, 80 edges. -/
def H1 : Cs := {lean_cs(c1)}

/-- The starting triangle `0 ≤ y ≤ x ≤ 1`. -/
def tri : Cs := {lean_cs(tri)}

/-- The box `|x| ≤ {ox}`, `|y| ≤ {oy}` around `H1`. -/
def box : Cs := {lean_cs(box)}

{chr(10).join(body)}

end ecc_field.Hull
"""
    out.write_text(text)
    print("wrote", out)


if __name__ == "__main__":
    main()
