#!/usr/bin/env python3
"""Writes the rounding, hint-decoding and NTT-table vector files beside this script.

The expected values come from formulations other than FIPS 204's pseudocode, so a transcription
error in the Lean specification shows as a mismatch:

  - Decompose, UseHint and Power2Round follow the CRYSTALS-Dilithium reference implementation's
    `rounding.c` (round 3, as ML-DSA keeps it): Decompose by the multiply-and-shift quotient
    estimate with the `a1 = 0` wrap for `r1 = (q - 1)/(2 gamma2)`, UseHint by its `& 15` and
    `43 <-> 0` wraps, Power2Round by `(a + 2^(d-1) - 1) >> d`.
  - The hint decoder follows the reference implementation's `unpack_sig`, instrumented to report
    which check rejected; the encoder follows its `pack_sig`.
  - The zetas table is FIPS 204 Appendix B, typed from the standard's PDF and checked here
    against pow(1753, BitRev8(k), q).

`rounding-boundaries.txt` lists every input within 3 of each rounding boundary of Decompose
(`r1 * 2 gamma2 +- gamma2`), of the corner case `r+ - r0 = q - 1` (inputs above
`q - 1 - gamma2`), and of Power2Round's boundaries near 0 and q - 1, plus 2,000 random inputs.
`rounding-exhaustive.txt` gives fingerprints of Decompose, UseHint(1, r) and Power2Round over all
of Z_q, which the Lean runner recomputes from the specification.

Run with an isolated Python, from any directory:
  python3 -I libs/ml-dsa/lean/vectors/generate.py
"""

import random
from pathlib import Path

HERE = Path(__file__).resolve().parent
Q = 8380417
D = 13
GAMMA2 = {"88": (Q - 1) // 88, "32": (Q - 1) // 32}
PARAMS = {"44": (4, 80), "65": (6, 55), "87": (8, 75)}  # (k, omega)

# FIPS 204 Appendix B, zetas[0..255].
ZETAS = """
0, 4808194, 3765607, 3761513, 5178923, 5496691, 5234739, 5178987,
7778734, 3542485, 2682288, 2129892, 3764867, 7375178, 557458, 7159240,
5010068, 4317364, 2663378, 6705802, 4855975, 7946292, 676590, 7044481,
5152541, 1714295, 2453983, 1460718, 7737789, 4795319, 2815639, 2283733,
3602218, 3182878, 2740543, 4793971, 5269599, 2101410, 3704823, 1159875,
394148, 928749, 1095468, 4874037, 2071829, 4361428, 3241972, 2156050,
3415069, 1759347, 7562881, 4805951, 3756790, 6444618, 6663429, 4430364,
5483103, 3192354, 556856, 3870317, 2917338, 1853806, 3345963, 1858416,
3073009, 1277625, 5744944, 3852015, 4183372, 5157610, 5258977, 8106357,
2508980, 2028118, 1937570, 4564692, 2811291, 5396636, 7270901, 4158088,
1528066, 482649, 1148858, 5418153, 7814814, 169688, 2462444, 5046034,
4213992, 4892034, 1987814, 5183169, 1736313, 235407, 5130263, 3258457,
5801164, 1787943, 5989328, 6125690, 3482206, 4197502, 7080401, 6018354,
7062739, 2461387, 3035980, 621164, 3901472, 7153756, 2925816, 3374250,
1356448, 5604662, 2683270, 5601629, 4912752, 2312838, 7727142, 7921254,
348812, 8052569, 1011223, 6026202, 4561790, 6458164, 6143691, 1744507,
1753, 6444997, 5720892, 6924527, 2660408, 6600190, 8321269, 2772600,
1182243, 87208, 636927, 4415111, 4423672, 6084020, 5095502, 4663471,
8352605, 822541, 1009365, 5926272, 6400920, 1596822, 4423473, 4620952,
6695264, 4969849, 2678278, 4611469, 4829411, 635956, 8129971, 5925040,
4234153, 6607829, 2192938, 6653329, 2387513, 4768667, 8111961, 5199961,
3747250, 2296099, 1239911, 4541938, 3195676, 2642980, 1254190, 8368000,
2998219, 141835, 8291116, 2513018, 7025525, 613238, 7070156, 6161950,
7921677, 6458423, 4040196, 4908348, 2039144, 6500539, 7561656, 6201452,
6757063, 2105286, 6006015, 6346610, 586241, 7200804, 527981, 5637006,
6903432, 1994046, 2491325, 6987258, 507927, 7192532, 7655613, 6545891,
5346675, 8041997, 2647994, 3009748, 5767564, 4148469, 749577, 4357667,
3980599, 2569011, 6764887, 1723229, 1665318, 2028038, 1163598, 5011144,
3994671, 8368538, 7009900, 3020393, 3363542, 214880, 545376, 7609976,
3105558, 7277073, 508145, 7826699, 860144, 3430436, 140244, 6866265,
6195333, 3123762, 2358373, 6187330, 5365997, 6663603, 2926054, 7987710,
8077412, 3531229, 4405932, 4606686, 1900052, 7598542, 1054478, 7648983
"""


def ref_decompose(a, g):
    """rounding.c decompose(): returns (a1, a0) for 0 <= a < q."""
    a1 = (a + 127) >> 7
    if g == "32":
        a1 = (a1 * 1025 + (1 << 21)) >> 22
        a1 &= 15
    else:
        a1 = (a1 * 11275 + (1 << 23)) >> 24
        a1 ^= ((43 - a1) >> 31) & a1  # Python's >> on a negative int is arithmetic, as in C
    a0 = a - a1 * 2 * GAMMA2[g]
    a0 -= (((Q - 1) // 2 - a0) >> 31) & Q
    return a1, a0


def ref_use_hint(a, hint, g):
    """rounding.c use_hint()."""
    a1, a0 = ref_decompose(a, g)
    if hint == 0:
        return a1
    if g == "32":
        return (a1 + 1) & 15 if a0 > 0 else (a1 - 1) & 15
    if a0 > 0:
        return 0 if a1 == 43 else a1 + 1
    return 43 if a1 == 0 else a1 - 1


def ref_power2round(a):
    """rounding.c power2round()."""
    a1 = (a + (1 << (D - 1)) - 1) >> D
    return a1, a - (a1 << D)


MOD61 = (1 << 61) - 1
BASE = 1000003


def fingerprint(values):
    acc = 0
    for v in values:
        acc = (acc * BASE + v) % MOD61
    return acc


def rounding():
    rng = random.Random(204)
    lines = []
    for g, gamma2 in GAMMA2.items():
        alpha = 2 * gamma2
        rs = set()
        for m in range((Q - 1) // alpha + 1):
            for c in (m * alpha - gamma2, m * alpha + gamma2, m * alpha):
                rs.update(r for r in range(c - 3, c + 4) if 0 <= r < Q)
        rs.update(range(Q - 1 - gamma2 - 3, Q - 1 - gamma2 + 4))
        rs.update(range(Q - 4, Q))
        rs.update(rng.randrange(Q) for _ in range(1000))
        for r in sorted(rs):
            a1, a0 = ref_decompose(r, g)
            lines.append(f"decompose {g} {r} {a1} {a0} {ref_use_hint(r, 1, g)}")
    rs = set(range(0, 8)) | set(range(Q - 8, Q)) | set(rng.randrange(Q) for _ in range(1000))
    for m in range(Q // (1 << D) + 1):
        c = m * (1 << D) + (1 << (D - 1))
        rs.update(r for r in range(c - 2, c + 3) if 0 <= r < Q)
    for r in sorted(rs):
        a1, a0 = ref_power2round(r)
        lines.append(f"power2round {r} {a1} {a0}")
    with open(HERE / "rounding-boundaries.txt", "w") as f:
        f.write("# Rounding boundaries from the reference implementation's rounding.c (see\n")
        f.write("# generate.py).\n")
        f.write("# decompose gamma2 r r1 r0 usehint1 (gamma2 is (q-1)/88 or (q-1)/32);\n")
        f.write("# power2round r r1 r0\n")
        f.write("\n".join(lines) + "\n")
    out = []
    for g in GAMMA2:
        pairs = (ref_decompose(r, g) for r in range(Q))
        out.append(f"decompose {g} " + str(fingerprint(
            (a1 + 64) * (1 << 24) + (a0 + (1 << 23)) for a1, a0 in pairs)))
        out.append(f"usehint1 {g} " + str(fingerprint(ref_use_hint(r, 1, g) for r in range(Q))))
    out.append("power2round - " + str(fingerprint(
        a1 * (1 << 24) + (a0 + (1 << 23)) for a1, a0 in map(ref_power2round, range(Q)))))
    with open(HERE / "rounding-exhaustive.txt", "w") as f:
        f.write("# Fingerprints over every r in [0, q) of the reference implementation's\n")
        f.write("# rounding.c (see generate.py): acc = (acc * 1000003 + v(r)) mod (2^61 - 1),\n")
        f.write("# from acc = 0, where\n")
        f.write("# decompose: v = (r1 + 64) * 2^24 + (r0 + 2^23); usehint1: v = UseHint(1, r);\n")
        f.write("# power2round: v = r1 * 2^24 + (r0 + 2^23). Fields: function gamma2 fingerprint\n")
        f.write("\n".join(out) + "\n")


def ref_pack_hint(h, k, omega):
    """packing.c pack_sig, hint part: h is a list of k sets of positions."""
    y, idx = [0] * (omega + k), 0
    for i in range(k):
        for j in sorted(h[i]):
            y[idx] = j
            idx += 1
        y[omega + i] = idx
    return y


def ref_unpack_hint(y, k, omega):
    """packing.c unpack_sig, hint part, reporting the rejecting check.

    Returns ("ok", positions) or ("reject", reason): `count` is the count byte check (FIPS 204
    Algorithm 21 line 4), `order` the strictly-increasing check (line 9), `tail` the leftover
    check (line 17)."""
    h, kk = [], 0
    for i in range(k):
        if y[omega + i] < kk or y[omega + i] > omega:
            return "reject", "count"
        pos = []
        for j in range(kk, y[omega + i]):
            if j > kk and y[j] <= y[j - 1]:
                return "reject", "order"
            pos.append(y[j])
        h.append(pos)
        kk = y[omega + i]
    for j in range(kk, omega):
        if y[j]:
            return "reject", "tail"
    return "ok", h


def random_hint(rng, k, omega, n):
    cells = rng.sample(range(k * 256), n)
    h = [set() for _ in range(k)]
    for c in cells:
        h[c // 256].add(c % 256)
    return h


def hints():
    rng = random.Random(21)
    lines, counts = [], {}
    for p, (k, omega) in PARAMS.items():
        cases = []
        empty = [set() for _ in range(k)]
        cases.append(ref_pack_hint(empty, k, omega))
        for n in [1, 2, omega // 2, omega - 1, omega]:
            for _ in range(3):
                cases.append(ref_pack_hint(random_hint(rng, k, omega, n), k, omega))
        # Positions 0 and 255, and a decrease across a polynomial boundary, which is valid.
        edge = [set() for _ in range(k)]
        edge[0] = {0, 200, 255}
        edge[1] = {5}
        edge[k - 1] = {0, 255}
        cases.append(ref_pack_hint(edge, k, omega))
        # Line 4: a count below the previous one, a count above omega, a count of 255.
        for _ in range(3):
            y = ref_pack_hint(random_hint(rng, k, omega, rng.randrange(2, omega)), k, omega)
            i = next(i for i in range(k) if y[omega + i] > 0)
            if i + 1 < k:
                y[omega + i + 1] = y[omega + i] - 1
                cases.append(y)
        for bad in [omega + 1, 255]:
            y = ref_pack_hint(random_hint(rng, k, omega, 3), k, omega)
            y[omega + k - 1] = bad
            cases.append(y)
        y = ref_pack_hint(empty, k, omega)
        y[omega] = omega + 1
        cases.append(y)
        # Line 9: a repeated position and a decreasing one within a polynomial.
        for swap in [False, True]:
            for _ in range(3):
                h = random_hint(rng, k, omega, rng.randrange(4, omega))
                y = ref_pack_hint(h, k, omega)
                i = next(i for i in range(k) if len(h[i]) >= 2)
                start = y[omega + i - 1] if i > 0 else 0
                if swap:
                    y[start], y[start + 1] = y[start + 1], y[start]
                else:
                    y[start + 1] = y[start]
                cases.append(y)
        # Line 17: a nonzero byte after the last position.
        for n in [0, 0, 1, 2, omega // 2, omega // 2, omega - 2, omega - 1]:
            y = ref_pack_hint(random_hint(rng, k, omega, n), k, omega)
            y[rng.randrange(n, omega)] = rng.randrange(1, 256)
            cases.append(y)
        y = ref_pack_hint(random_hint(rng, k, omega, 3), k, omega)
        y[omega - 1] = 1
        cases.append(y)
        # Random byte strings, and random counts over random positions.
        for _ in range(40):
            cases.append([rng.randrange(256) for _ in range(omega + k)])
        for _ in range(40):
            y = [rng.randrange(256) for _ in range(omega)] + sorted(
                rng.randrange(omega + 1) for _ in range(k))
            cases.append(y)
        for y in cases:
            verdict, val = ref_unpack_hint(y, k, omega)
            counts[(p, verdict, val if verdict == "reject" else "ok")] = counts.get(
                (p, verdict, val if verdict == "reject" else "ok"), 0) + 1
            if verdict == "ok":
                enc = ",".join(f"{i}.{j}" for i in range(k) for j in val[i]) or "-"
                lines.append(f"{p} {bytes(y).hex()} ok {enc}")
            else:
                lines.append(f"{p} {bytes(y).hex()} reject {val}")
    with open(HERE / "hint-unpack.txt", "w") as f:
        f.write("# HintBitUnpack cases, decoded by the reference implementation's unpack_sig\n")
        f.write("# (see generate.py). Fields: set y verdict detail. `ok` lists the decoded\n")
        f.write("# positions as poly.coefficient; `reject` names the check: count (Algorithm 21\n")
        f.write("# line 4), order (line 9) or tail (line 17). Counts per set and verdict:\n")
        for key in sorted(counts):
            f.write(f"#   {key[0]} {key[2]}: {counts[key]}\n")
        f.write("\n".join(lines) + "\n")


def bitrev8(m):
    return int(f"{m:08b}"[::-1], 2)


def zetas():
    table = [int(x) for x in ZETAS.replace("\n", " ").split(",")]
    assert len(table) == 256
    for k in range(1, 256):
        assert table[k] == pow(1753, bitrev8(k), Q), k
    with open(HERE / "fips204-zetas.txt", "w") as f:
        f.write("# FIPS 204 Appendix B, zetas[k] = 1753^BitRev8(k) mod q for k = 1, ..., 255\n")
        f.write("# (zetas[0] = 0 is unused). Fields: k zetas[k]\n")
        for k in range(1, 256):
            f.write(f"{k} {table[k]}\n")


if __name__ == "__main__":
    zetas()
    hints()
    rounding()
