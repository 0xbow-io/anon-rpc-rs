#!/usr/bin/env python3
"""Writes the Lean proofs of ecc-field's four- and six-limb straight-line arithmetic,
crates/field/lean/EccField/Proofs/Mont{4,6}{Mul,Square,Sub}.lean, from the extracted code in
EccField/Funs.lean.

`src/mont4.rs` and `src/mont6.rs` (written by gen_mont.py) are one `let` per limb step, about 170
in the six-limb multiplication. Each proof steps through the extraction one binding at a time,
names every intermediate word, and proves the value identity of the whole function with one
`linear_combination` of the steps' equations. This script finds that combination's coefficients:
starting from the identity, it eliminates the words in reverse order of their definition, each with
the one equation that defines it, and checks that nothing is left. The closing arguments (the bound
below 2p and the conditional subtraction) are lemmas in MontBase.lean, for any limb count.

Usage: gen_mont6_proofs.py [<Funs.lean> <output directory>]

With no arguments it reads the committed extraction and rewrites the committed proofs. The Lean
check (crates/field/lean/check.sh) passes a fresh extraction and its work directory, and
compares what this writes there with the committed files.
"""
import pathlib
import re
import sys

LEAN = pathlib.Path(__file__).resolve().parent.parent / "crates/field/lean/EccField"
FUNS = LEAN / "Funs.lean"
PROOFS = LEAN / "Proofs"
W = 2**64

# The limb count of the functions being written; `render` sets it for each.
N = 6

# --- polynomials over named words, integer coefficients ----------------------------------------


class Poly:
    def __init__(self, terms=None):
        self.t = {k: v for k, v in (terms or {}).items() if v != 0}

    @staticmethod
    def var(name):
        return Poly({(name,): 1})

    @staticmethod
    def const(c):
        return Poly({(): c})

    def __add__(self, o):
        r = dict(self.t)
        for k, v in o.t.items():
            r[k] = r.get(k, 0) + v
        return Poly(r)

    def __neg__(self):
        return Poly({k: -v for k, v in self.t.items()})

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        if isinstance(o, int):
            return Poly({k: v * o for k, v in self.t.items()})
        r = {}
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                k = tuple(sorted(k1 + k2))
                r[k] = r.get(k, 0) + v1 * v2
        return Poly(r)

    def coeff_of(self, name):
        """The coefficient of `name` in a polynomial linear in it."""
        r = {}
        for k, v in self.t.items():
            if name in k:
                assert k.count(name) == 1, "not linear in " + name
                rest = list(k)
                rest.remove(name)
                r[tuple(rest)] = v
        return Poly(r)

    def exact_div(self, c):
        for v in self.t.values():
            assert v % c == 0, "inexact division"
        return Poly({k: v // c for k, v in self.t.items()})

    def is_zero(self):
        return not self.t

    def lean(self):
        """The polynomial as a Lean integer expression."""
        parts = []
        for k, v in sorted(self.t.items()):
            atoms = " * ".join("(%s.val : ℤ)" % a for a in k)
            coef = lean_const(v)
            parts.append(coef if not atoms else (atoms if v == 1 else "%s * %s" % (coef, atoms)))
        return " + ".join(parts) if parts else "0"


def lean_const(v):
    if v < 0:
        return "(-%s)" % lean_const(-v)
    if v > 1 and v & (v - 1) == 0:
        return "(2:ℤ)^%d" % (v.bit_length() - 1)
    return "(%d:ℤ)" % v


def weighted(names, start=0):
    """`Σ names[k] 2^(64 (start + k))` as a polynomial."""
    p = Poly()
    for k, n in enumerate(names):
        p = p + Poly.var(n) * (W ** (start + k))
    return p


def nat_sum(names):
    """`Σ names[k] 2^(64 k)` as a Lean natural-number expression."""
    return " + ".join(
        ("%s.val" % n) if k == 0 else ("2^%d * %s.val" % (64 * k, n)) for k, n in enumerate(names)
    )


# --- the extraction ------------------------------------------------------------------------------


def body(name):
    text = FUNS.read_text()
    start = text.index("def %s\n" % name)
    end = text.index("\n/--", start)
    lines = text[start:end].split(":= do\n", 1)[1].splitlines()
    out, tail = [], ""
    for line in lines:
        line = line.strip()
        if line.startswith("let "):
            out.append(line)
        else:
            tail += " " + line
    return out, tail.strip()


RE = [
    ("read", r"let (\w+) ← Array\.index_usize (\w+) (\d+)#usize$"),
    ("carry", r"let \((\w+), (\w+)\) ← limbs\.(mac|adc) (.+)$"),
    ("wmul", r"let (\w+) ← lift \(core\.num\.U64\.wrapping_mul (\w+) (\w+)\)$"),
    ("wadd", r"let (\w+) ← lift \(core\.num\.U64\.wrapping_add (\w+) (\w+)\)$"),
    ("not", r"let (\w+) ← lift \(~~~ ?(\w+)\)$"),
    ("shl", r"let (\w+) ← (\w+) <<< 1#i32$"),
    ("shr", r"let (\w+) ← (\w+) >>> 63#i32$"),
    ("or", r"let (\w+) ← lift \((\w+) \|\|\| (\w+)\)$"),
    ("and", r"let (\w+) ← lift \((\w+) &&& (\w+)\)$"),
    ("xor1", r"let (\w+) ← lift \((\w+) \^\^\^ 1#u64\)$"),
    ("mask", r"let (\w+) ← limbs\.mask_of_bit (\w+)$"),
]


def parse(name):
    lines, tail = body(name)
    ops = []
    for line in lines:
        for kind, pat in RE:
            m = re.match(pat, line)
            if m:
                g = list(m.groups())
                if kind == "carry":
                    lo, hi, fn, args = g
                    if hi == "_":
                        hi = "c_" + lo
                    if lo == "_":
                        lo = "d_" + hi
                    ops.append((fn, lo, hi, args.split()))
                else:
                    ops.append((kind, *g))
                break
        else:
            raise SystemExit("unparsed line in %s: %s" % (name, line))
    m = re.match(r"limbs\.select \(Array\.make %d#usize \[ (.*) \]\) \(Array\.make %d#usize \[ (.*) \]\) (\w+)$" % (N, N), tail)
    if m:
        return ops, ("select", m.group(1).split(", "), m.group(2).split(", "), m.group(3))
    m = re.match(r"ok \(Array\.make %d#usize \[ (.*) \]\)$" % N, tail)
    assert m, tail
    return ops, ("ok", m.group(1).split(", "))


def arg_poly(a):
    if a == "0#u64":
        return Poly()
    if a == "1#u64":
        return Poly.const(1)
    if a == "core.num.U64.MAX":
        return Poly.const(W - 1)
    return Poly.var(a)


# --- the proof -----------------------------------------------------------------------------------


class Proof:
    def __init__(self, ops):
        self.ops = ops
        self.reads = {}
        self.eqs = []  # (name of the hypothesis, polynomial lhs - rhs, words it defines)
        for op in ops:
            if op[0] == "read":
                self.reads.setdefault(op[2], {})[int(op[3])] = op[1]

    def limbs(self, arr):
        return [self.reads[arr][k] for k in range(N)]

    def combination(self, goal, eqs):
        """The coefficients that make `goal` (lhs - rhs) a combination of `eqs`."""
        residual = goal
        coeffs = []
        for hyp, poly, defines in reversed(eqs):
            for v in defines:
                c = residual.coeff_of(v)
                if not c.is_zero():
                    c = c.exact_div(poly.coeff_of(v).t[()])
                    residual = residual - poly * c
                    coeffs.append((hyp, c))
                    break
        assert residual.is_zero(), "no combination; residual %s" % residual.t
        return " + ".join(
            hyp if c.t == {(): 1} else "(%s) * %s" % (c.lean(), hyp) for hyp, c in reversed(coeffs)
        )


def steps(ops, tail, p_name):
    out = []
    for op in ops:
        kind = op[0]
        if kind == "read":
            out.append("step as ⟨%s, h_%s⟩" % (op[1], op[1]))
        elif kind == "mac":
            out.append("step as ⟨%s, %s, e_%s⟩" % (op[1], op[2], op[1]))
        elif kind == "adc":
            out.append("step as ⟨%s, %s, e_%s, b_%s⟩" % (op[1], op[2], op[1], op[2]))
        elif kind in ("wmul", "wadd", "not"):
            out.append("step as ⟨%s, h_%s⟩" % (op[1], op[1]))
        elif kind in ("shl", "shr", "or", "and", "xor1"):
            out.append("step as ⟨%s, h_%s, _⟩" % (op[1], op[1]))
        elif kind == "mask":
            v, bit = op[1], op[2]
            src = next(o for o in ops if o[0] == "xor1" and o[1] == bit) if bit.startswith("i") else None
            if src is not None:
                out.append("have bit_%s : %s.val ≤ 1 := by rw [h_%s, xor_one_bit _ b_%s]; exact Nat.sub_le 1 _"
                           % (bit, bit, bit, src[2]))
            else:
                out.append("have bit_%s : %s.val ≤ 1 := b_%s" % (bit, bit, bit))
            out.append("step with mask_of_bit_spec %s bit_%s as ⟨%s, m1_%s, m2_%s⟩" % (bit, bit, v, v, v))
    if tail[0] == "select":
        out.append("step with select_spec _ _ %s m1_%s as ⟨r, hr⟩" % (tail[3], tail[3]))
    return out


HEADER = """/-
`%s` of `src/mont%d.rs`, proven on the extracted code for every input. Written by
`scripts/gen_mont6_proofs.py` from `EccField/Funs.lean`; do not edit. The proof steps through the
extraction, then proves the function's value identity with one `linear_combination` whose
coefficients the script found.
-/
import EccField.Proofs.MontBase

open Aeneas Aeneas.Std Result

namespace ecc_field

set_option exponentiation.threshold 1024
"""


def reads_eqs(pr, arrs):
    out = []
    for arr in arrs:
        names = pr.limbs(arr)
        rw = ", ".join("← r_%s" % n for n in names)
        out.append("have v_%s : val %s = %s := by rw [val_%s, %s]" % (arr, arr, nat_sum(names), WORD[N], rw))
    return out


def read_facts(pr):
    out = []
    for arr, ks in pr.reads.items():
        for k, n in ks.items():
            out.append("have r_%s : %s.val = (%s.val.getD %d 0#u64).val := read_limb%s %s %d (by decide) %s h_%s"
                       % (n, n, arr, k, "" if N == 6 else str(N), arr, k, n, n))
    return out


def reduction(pr, ops, p, inv):
    """The reduction rounds' facts: dropped words are zero, the inverse at the low limb."""
    out = []
    p0 = pr.reads[p][0]
    out.append("have hinv0 : (%s.val * %s.val + 1) %% 2^64 = 0 := by rw [r_%s]; exact neg_inv_word %s %s (by decide) hinv"
               % (p0, inv, p0, p, inv))
    qs, ds = [], []
    for op in ops:
        if op[0] == "wmul":
            qs.append(op[1])
        if op[0] == "mac" and op[1].startswith("d_"):
            d, hi, (x, q, pr0, _c) = op[1], op[2], op[3]
            ds.append(d)
            out.append("have z_%s : %s.val = 0 := dropped_zero %s %s %s %s %s %s hinv0 h_%s e_%s"
                       % (d, d, d, hi, x, q, pr0, inv, q, d))
    return out, qs, ds


def carry_eqs(ops, upto=None, after=None):
    eqs = []
    active = after is None
    for op in ops:
        if not active:
            if op[1] == after:
                active = True
            continue
        if op[0] in ("mac", "adc"):
            lo, hi, args = op[1], op[2], op[3]
            rhs = arg_poly(args[0]) + (arg_poly(args[1]) * arg_poly(args[2]) if op[0] == "mac"
                                       else arg_poly(args[1])) + arg_poly(args[2 if op[0] == "adc" else 3])
            eqs.append(("e_" + lo, Poly.var(lo) + Poly.var(hi) * W - rhs, [lo, hi]))
        if upto is not None and op[1] == upto:
            break
    return eqs


def square_dbl(ops):
    """The doubling's equations: each word shifted left by one with the bit pushed out."""
    shr_of = {op[2]: op[1] for op in ops if op[0] == "shr"}
    shl = {op[1]: op[2] for op in ops if op[0] == "shl"}
    haves, eqs = [], []
    used = set()
    for op in ops:
        if op[0] == "or":
            v, s, t = op[1], op[2], op[3]
            x = shl[s]
            used.add(s)
            tx = shr_of[x]
            haves.append("have dbl_%s : %s.val + 2^64 * %s.val = 2 * %s.val + %s.val := by "
                         "rw [h_%s, UScalar.val_or, h_%s, h_%s, h_%s]; exact shl_or _ _ (u64_lt _) (u64_lt _)"
                         % (v, v, tx, x, t, v, s, t, tx))
            eqs.append(("dbl_" + v, Poly.var(v) + Poly.var(tx) * W - Poly.var(x) * 2 - Poly.var(t), [v, tx]))
    for op in ops:
        if op[0] == "shl" and op[1] not in used:
            v, x = op[1], op[2]
            tx = shr_of[x]
            haves.append("have dbl_%s : %s.val + 2^64 * %s.val = 2 * %s.val := by "
                         "rw [h_%s, h_%s]; exact shl_one _ (u64_lt _)" % (v, v, tx, x, v, tx))
            eqs.append(("dbl_" + v, Poly.var(v) + Poly.var(tx) * W - Poly.var(x) * 2, [v, tx]))
    return haves, eqs


def order(ops, eqs):
    """Equations in the order of the words they define."""
    pos = {}
    for i, op in enumerate(ops):
        for n in op[1:3]:
            if isinstance(n, str):
                pos.setdefault(n, i)
    return sorted(eqs, key=lambda e: pos[e[2][0]])


def final_chain(pr, ops, tl, top, p):
    """The conditional subtraction: the complement chain's identity and the top carry."""
    adcs = [op for op in ops if op[0] == "adc"]
    chain = [op for op in adcs if op[3][0] in tl or op[3][0] == top]
    sl = [op[1] for op in chain if op[3][0] in tl]
    c = [op for op in chain if op[3][0] in tl][-1][2]
    last = chain[-1]
    nots = [op for op in ops if op[0] == "not"]
    eqs = []
    for op in nots:
        eqs.append(("n_" + op[1], Poly.var(op[1]) + Poly.var(op[2]) + Poly.const(1) - Poly.const(W), [op[1]]))
    eqs += [e for e in carry_eqs(ops) if e[0] in {"e_" + op[1] for op in chain if op[3][0] in tl}]
    pp = weighted(pr.limbs(p))
    goal = weighted(sl) + Poly.var(c) * W**N + pp - weighted(tl) - Poly.const(W**N)
    comb = Proof.combination(pr, goal, order(ops, eqs))
    nfacts = ["have n_%s : %s.val + %s.val + 1 = 2^64 := by rw [h_%s]; exact not_val %s"
              % (op[1], op[1], op[2], op[1], op[2]) for op in nots]
    s3 = ("have s3 : %s + 2^%d * %s.val + val %s = %s + 2^%d := by\n"
          "    rw [v_%s]\n    zify at %s ⊢\n    linear_combination %s"
          % (nat_sum(sl), 64 * N, c, p, nat_sum(tl), 64 * N, p,
             " ".join(e[0] for e in eqs), comb))
    h169 = ("have h169 : %s.val + 2^64 * %s.val = %s.val + 18446744073709551615 + %s.val := by\n"
            "    simpa only [u64_max_val, u64_rmax] using e_%s"
            % (last[1], last[2], top, c, last[1]))
    return nfacts + [s3, h169], sl, c, last


def gen_mul(name, square):
    ops, tail = parse("mont%d.%s" % (N, name))
    pr = Proof(ops)
    a, b = ("a", "a") if square else ("a", "b")
    p, inv = "p", "inv"
    _, tl, sl_, m = tail
    top = next(op for op in ops if op[0] == "adc" and op[3][1] == "core.num.U64.MAX")[3][0]
    lines = steps(ops, tail, p)
    lines += read_facts(pr)
    lines += reads_eqs(pr, sorted(set([a, b, p])))
    red, qs, ds = reduction(pr, ops, p, inv)
    lines += red
    A = weighted(pr.limbs(a))
    B = weighted(pr.limbs(b))
    P = weighted(pr.limbs(p))
    T = weighted(tl) + Poly.var(top) * W**N
    D = weighted(ds)
    Q = weighted(qs)
    eqs = carry_eqs(ops)
    final_names = {"e_" + op[1] for op in ops if op[0] == "adc" and (op[3][0] in tl or op[3][0] == top)}
    eqs = [e for e in eqs if e[0] not in final_names]
    if square:
        haves, deqs = square_dbl(ops)
        lines += haves
        iw = next(i for i, op in enumerate(ops) if op[0] == "wadd")
        v, x, y = ops[iw][1], ops[iw][2], ops[iw][3]
        last_shr = max(i for i, op in enumerate(ops) if op[0] == "shr")
        lows = [op[1] for op in ops[last_shr + 1:iw] if op[0] in ("mac", "adc")]
        prod_eqs = order(ops, carry_eqs(ops[:iw]) + deqs)
        g1 = A * A - (weighted(lows) + (Poly.var(x) + Poly.var(y)) * W**(2 * N - 1))
        comb1 = pr.combination(g1, prod_eqs)
        lines.append("have isq : (%s) * (%s) = %s + 2^%d * (%s.val + %s.val) := by\n    zify at %s ⊢\n    linear_combination %s"
                     % (nat_sum(pr.limbs(a)), nat_sum(pr.limbs(a)), nat_sum(lows), 64 * (2 * N - 1), x, y,
                        " ".join(e[0] for e in prod_eqs), comb1))
        lines.append("have nw : %s.val + %s.val < 2^64 := by\n"
                     "    have hA : val %s < 2^%d := by have := val_lt %s; simpa using this\n"
                     "    have := Nat.mul_lt_mul'' hA hA\n"
                     "    rw [v_%s, isq] at this\n"
                     "    exact nowrap _ _ %d (this.trans_eq (by norm_num))" % (x, y, a, 64 * N, a, a, 64 * (2 * N - 1)))
        lines.append("have w_%s : %s.val = %s.val + %s.val := by rw [h_%s]; exact wrapping_add_small _ _ nw"
                     % (v, v, x, y, v))
        eqs = order(ops, eqs + deqs + [("w_" + v, Poly.var(v) - Poly.var(x) - Poly.var(y), [v])])
    else:
        eqs = order(ops, eqs)
    goal = A * B + Q * P - (T * W**N + D)
    comb = pr.combination(goal, eqs)
    lines.append("have ident : (%s) * (%s) + (%s) * (%s) = 2^%d * (%s + 2^%d * %s.val) + (%s) := by\n"
                 "    zify at %s ⊢\n    linear_combination %s"
                 % (nat_sum(pr.limbs(a)), nat_sum(pr.limbs(b)), nat_sum(qs), nat_sum(pr.limbs(p)),
                    64 * N, nat_sum(tl), 64 * N, top, nat_sum(ds), " ".join(e[0] for e in eqs), comb))
    fin, sl, c, last = final_chain(pr, ops, tl, top, p)
    lines += fin
    zs = ", ".join("z_%s" % d for d in ds)
    vs = ", ".join("← v_%s" % n for n in dict.fromkeys([a, b, p]))
    sum_lt = "(sum%d_lt%s)" % (N, " _" * N)
    lines.append("""have hP : val p < 2^%d := by
    have := val_lt p; simpa using this
  simp only [%s, mul_zero, add_zero] at ident
  rw [%s] at ident
  have hT := below_two_p (val %s) (val %s) (val p) _ _ %s %s %s ident.symm
  rw [val_make%d, val_make%d] at hr
  have hrv := final_reduce (val p) _ _ _ _ _ _ _ %s hP hT %s
    %s b_%s s3 (u64_lt _) h169 m2_%s hr
  refine ⟨by rw [hrv]; exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) ha), ?_⟩
  rw [hrv]
  exact mont_congr _ _ _ _ _ _ ident.symm""" % (
        64 * N, zs, vs, a, b, "ha", "(ha.trans hP)" if square else "(by have := val_lt b; simpa using this)", sum_lt, N, N, m, sum_lt, sum_lt, c, m))
    return lines, inv


def gen_sub():
    ops, tail = parse("mont%d.sub" % N)
    pr = Proof(ops)
    lines = steps(ops, tail, "p")
    lines += read_facts(pr)
    lines += reads_eqs(pr, ["a", "b", "p"])
    adcs = [op for op in ops if op[0] == "adc"]
    first, second = adcs[:N], adcs[N:]
    nots = [op for op in ops if op[0] == "not"]
    ands = [op for op in ops if op[0] == "and"]
    xor = next(op for op in ops if op[0] == "xor1")
    mask = next(op for op in ops if op[0] == "mask")[1]
    dl = [op[1] for op in first]
    c1 = first[-1][2]
    el = [op[1] for op in second]
    c2 = second[-1][2]
    lines += ["have n_%s : %s.val + %s.val + 1 = 2^64 := by rw [h_%s]; exact not_val %s"
              % (op[1], op[1], op[2], op[1], op[2]) for op in nots]
    lines += ["have a_%s : %s.val = if %s.val = 0 then 0 else %s.val := by rw [h_%s]; exact and_mask_right %s %s m1_%s"
              % (op[1], op[1], mask, op[2], op[1], op[2], mask, mask) for op in ands]
    eqs1 = [("n_" + op[1], Poly.var(op[1]) + Poly.var(op[2]) + Poly.const(1) - Poly.const(W), [op[1]]) for op in nots]
    eqs1 += [e for e in carry_eqs(ops) if e[0] in {"e_" + op[1] for op in first}]
    g1 = weighted(dl) + Poly.var(c1) * W**N + weighted(pr.limbs("b")) - weighted(pr.limbs("a")) - Poly.const(W**N)
    comb1 = pr.combination(g1, order(ops, eqs1))
    lines.append("have s1 : %s + 2^%d * %s.val + val b = val a + 2^%d := by\n    rw [v_a, v_b]\n"
                 "    zify at %s ⊢\n    linear_combination %s"
                 % (nat_sum(dl), 64 * N, c1, 64 * N,
                    " ".join(e[0] for e in eqs1), comb1))
    eqs2 = [e for e in carry_eqs(ops) if e[0] in {"e_" + op[1] for op in second}]
    g2 = weighted(el) + Poly.var(c2) * W**N - weighted(dl) - weighted([op[1] for op in ands])
    comb2 = pr.combination(g2, order(ops, eqs2))
    lines.append("have s2 : %s + 2^%d * %s.val = %s + (%s) := by\n    zify at %s ⊢\n    linear_combination %s"
                 % (nat_sum(el), 64 * N, c2, nat_sum(dl), nat_sum([op[1] for op in ands]),
                    " ".join(e[0] for e in eqs2), comb2))
    arw = ", ".join("a_%s" % op[1] for op in ands)
    lines.append("""have hcorr : %s = if %s.val = 0 then 0 else val p := by
    rw [v_p]
    by_cases hm0 : %s.val = 0
    · simp only [%s, hm0, ↓reduceIte]; ring
    · simp only [%s, hm0, ↓reduceIte]""" % (
        nat_sum([op[1] for op in ands]), mask, mask, arw, arw))
    sum_lt = "(sum%d_lt%s)" % (N, " _" * N)
    lines.append("""have hP : val p < 2^%d := by
    have := val_lt p; simpa using this
  rw [val_make%d]
  exact final_sub (val a) (val b) (val p) _ _ _ _ _ _ %s ha hb hP %s
    %s b_%s b_%s
    s1 s2 (by rw [m2_%s]; exact bit_flip _ _ b_%s (by rw [h_%s]; exact xor_one_bit _ b_%s)) hcorr
    rfl""" % (64 * N, N, mask, sum_lt, sum_lt, c1, c2, mask, xor[2], xor[1], xor[2]))
    return lines


# The lemma that writes an array's value as the sum of its limbs, by limb count.
WORD = {4: "four", 6: "six"}


def render():
    """The generated modules, by file name: three for each limb count."""
    global N
    files = {}
    for n in (4, 6):
        N = n
        mul, _ = gen_mul("mul", False)
        sq, _ = gen_mul("square", True)
        sub = gen_sub()
        arr = "Array Std.U64 %d#usize" % n
        specs = [
            ("mul", "(a b p : %s) (inv : Std.U64) (hinv : NegInv (val p) inv)\n"
                    "    (ha : val a < val p)" % arr,
             "mont%d.mul a b p inv ⦃ r => val r < val p ∧ val r * 2^%d %% val p = val a * val b %% val p ⦄"
             % (n, 64 * n),
             "`mont%d::mul`: `a b R^-1 mod p` for `a` below `p` and every `b`." % n, mul),
            ("square", "(a p : %s) (inv : Std.U64) (hinv : NegInv (val p) inv)\n"
                       "    (ha : val a < val p)" % arr,
             "mont%d.square a p inv ⦃ r => val r < val p ∧ val r * 2^%d %% val p = val a * val a %% val p ⦄"
             % (n, 64 * n),
             "`mont%d::square`: `a^2 R^-1 mod p` for `a` below `p`." % n, sq),
            ("sub", "(a b p : %s) (ha : val a < val p) (hb : val b < val p)" % arr,
             "mont%d.sub a b p ⦃ r => val r = (val a + val p - val b) %% val p ⦄" % n,
             "`mont%d::sub`: `a - b mod p` for `a` and `b` below `p`." % n, sub),
        ]
        for name, args, post, doc, lines in specs:
            files["Mont%d%s.lean" % (n, name.capitalize())] = "\n".join([
                HEADER % ("mont%d::%s" % (n, name), n),
                "set_option maxRecDepth 16384 in\nset_option maxHeartbeats 4000000 in\n/-- %s -/\n"
                "theorem mont%d_%s_spec %s :\n    %s := by\n  unfold mont%d.%s\n%s\n"
                % (doc, n, name, args, post, n, name, "\n".join("  " + l for l in lines)),
                "end ecc_field\n"])
    return files


def main():
    global FUNS
    out = PROOFS
    if len(sys.argv) == 3:
        FUNS, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    elif sys.argv[1:]:
        sys.exit(__doc__)
    for name, text in render().items():
        (out / name).write_text(text)


if __name__ == "__main__":
    main()
