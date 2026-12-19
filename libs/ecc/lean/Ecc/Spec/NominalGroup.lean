import Ecc.Spec.P384

/-!
# Nominal groups for hybrid KEMs

The nominal group interface of `draft-irtf-cfrg-hybrid-kems-12` §4.2 and its P-256 and P-384
instances in `draft-irtf-cfrg-concrete-hybrid-kems-04` §3.1.1. The concrete draft cites
`draft-irtf-cfrg-hybrid-kems-12` as `[HYBRID-KEMS]`. MLKEM1024-P384 (concrete draft §4.3) uses
`P384.nominalGroup` as its `Group_T`.

Elements are SEC 1 uncompressed point encodings of `Nelem` octets, scalars are integers, seeds
and shared secrets are octet strings.
-/

namespace Ecc.Spec

/-- `draft-irtf-cfrg-hybrid-kems-12` §4.2 Nominal Groups: a basis element `g`, the map `Exp`, and
`RandomScalar` and `ElementToSharedSecret`, with fixed lengths `Nseed`, `Nscalar`, `Nelem` and
`Nss`. `Exp` returns an error (`none`) on a byte string that is not a valid element, which makes
a hybrid KEM over the group explicitly rejecting (§4.2); `RandomScalar` never returns zero, and
returns `none` where the concrete draft's algorithm raises an exception. -/
structure NominalGroup where
  /-- The length in bytes of a seed, the input to `randomScalar`. -/
  Nseed : Nat
  /-- The length in bytes of a scalar. -/
  Nscalar : Nat
  /-- The length in bytes of a serialized group element. -/
  Nelem : Nat
  /-- The length in bytes of a shared secret produced by `elementToSharedSecret`. -/
  Nss : Nat
  /-- The basis element `g`, serialized. -/
  g : Bytes
  /-- `Exp(p, x) -> q`. -/
  exp : Bytes → Nat → Option Bytes
  /-- `RandomScalar(seed) -> k`. -/
  randomScalar : Bytes → Option Nat
  /-- `ElementToSharedSecret(p) -> ss`. -/
  elementToSharedSecret : Bytes → Option Bytes

namespace NominalGroup

/-- `draft-irtf-cfrg-concrete-hybrid-kems-04` §3.1.1's `RandomScalar(seed)` by rejection
sampling, transcribed from its pseudocode:

```
def RandomScalar(seed):
  start = 0
  end = Nscalar
  sk = OS2IP(seed[start : end])
  while sk == 0 || sk >= order:
    start = end
    end = end + Nscalar
    if end > len(seed):
      raise Exception("Rejection sampling failed")
    sk = OS2IP(seed[start : end])
  return sk
```

`chunk` is `seed[start : end]` and `rest` is `seed[end :]`; the next window `seed[end : end +
Nscalar]` exists exactly when `rest` has `Nscalar` octets. The first window is Python's slice,
which is shorter than `Nscalar` octets when the seed is. The loop never ends for `Nscalar = 0`;
here that case is the exception. -/
def rejectionSample (order Nscalar : Nat) (seed : Bytes) : Option Nat :=
  if Nscalar = 0 then none else go (seed.take Nscalar) (seed.drop Nscalar)
where
  go (chunk rest : Bytes) : Option Nat :=
    let sk := octetsToInteger chunk
    if sk = 0 ∨ sk ≥ order then
      if _h : rest.length < Nscalar ∨ Nscalar = 0 then none
      else go (rest.take Nscalar) (rest.drop Nscalar)
    else some sk
  termination_by rest.length
  decreasing_by simp only [List.length_drop]; omega

/-- The P-256 and P-384 nominal group of `draft-irtf-cfrg-concrete-hybrid-kems-04` §3.1.1 over
the curve `C`:
* elements are SEC 1 (v2.0 §2.3.3) uncompressed encodings, `Nelem = 2 Nss + 1` octets, and an
  element is valid when it decodes by §2.3.4 (`Curve.decodePoint?`); the length check keeps
  compressed encodings and `00` out;
* `g` is the standard base point (SP 800-186 §3.2.1);
* `Exp(p, x)` is scalar multiplication `xP` by the group law (SP 800-186), with an error for an
  invalid `p` (`hybrid-kems-12` §4.2) and for `xP = O`, which has no `Nelem`-octet encoding
  (§4.2: zero must not be a private key, and `O`'s encoding "departs from the fixed-size model");
* `RandomScalar` is `rejectionSample` with the curve order `n`;
* `ElementToSharedSecret(p)` is the x-coordinate of `p` by SEC 1's Field-Element-to-Octet-String
  (§2.3.5), `Nss` octets.

`Nseed` is the draft's per-curve constant. -/
def ofCurve (C : Curve) (Nseed : Nat) : NominalGroup :=
  let Nss := C.fieldLen
  let Nelem := 2 * Nss + 1
  let decode (e : Bytes) : Option (Point C.F) :=
    if e.length = Nelem then C.decodePoint? e else none
  { Nseed := Nseed
    Nscalar := Fp.byteLen C.n
    Nelem := Nelem
    Nss := Nss
    g := C.encodePoint false C.g
    exp := fun e x =>
      match decode e with
      | none => none
      | some P =>
        match C.smul x P with
        | .infinity => none
        | Q => some (C.encodePoint false Q)
    randomScalar := rejectionSample C.n (Fp.byteLen C.n)
    elementToSharedSecret := fun e =>
      match decode e with
      | some (.affine x _) => some (Fp.toOctets x)
      | _ => none }

end NominalGroup

namespace P384

/-- The P-384 nominal group of `draft-irtf-cfrg-concrete-hybrid-kems-04` §3.1.1, with its group
constants `Nseed = 48`, `Nscalar = 48`, `Nelem = 97` and `Nss = 48`. -/
def nominalGroup : NominalGroup := NominalGroup.ofCurve curve 48

end P384

end Ecc.Spec
