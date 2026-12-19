/-
The X25519 theorems of the 64-bit proofs for the wasm32 build, written out. `Carried.lean` carries
each proof over, and this file states what it proved, so the statements below are read and
checked as any other: every code name in them is `x25519.wasm32`'s, the extraction for
`wasm32-unknown-unknown`, and every specification name is the one the 64-bit theorems use.
`batch_of` spells out what the compound relation `BatchOf` says on wasm32.
-/
import X25519.Wasm32.Proofs.Carried

open Aeneas Aeneas.Std Result

namespace x25519.wasm32.CarryOver

open Ecc25519 Ecc25519.Edwards Ecc.Spec
open _root_.ecc_25519 (octets montU toPt Ch)

/-! ## X25519 -/

/-- **X25519** (RFC 7748 §5): for all 32-octet `k` and `u`, `x25519::x25519` returns the octets
of `X25519(k, u)`. -/
theorem x25519_spec (k u : Array Std.U8 32#usize) :
    x25519 k u ⦃ out => octets out = Ecc.Spec.X25519.x25519 (octets k) (octets u) ⦄ :=
  x25519.wasm32.x25519_spec k u

/-- `x25519_base` is the u-coordinate of `[k]G`, `k` the clamped scalar, on Curve25519. -/
theorem x25519_base_spec (k : Array Std.U8 32#usize) :
    x25519_base k ⦃ out => leNat out = (montU (toPt (Ed25519.curve.smul
      (Ecc.Spec.X25519.decodeScalar25519 (octets k)) Ed25519.curve.g))).val ⦄ :=
  x25519.wasm32.x25519_base_spec k

/-- `x25519_base` is RFC 7748's `X25519(k, 9)`. -/
theorem x25519_base_rfc_spec (k : Array Std.U8 32#usize) :
    x25519_base k ⦃ out => octets out = Ecc.Spec.X25519.x25519Base (octets k) ⦄ :=
  x25519.wasm32.x25519_base_rfc_spec k

/-- What the batch's theorems say of its output: for each point, what one call of `x25519`
returns for it, which is RFC 7748 §5's `X25519`. -/
theorem batch_of (k : Array Std.U8 32#usize) (points out : List (Array Std.U8 32#usize)) :
    BatchOf k points out ↔
      out.length = points.length ∧
      (∀ j < points.length, x25519 k (points[j]!) ⦃ o => o = out[j]! ⦄) ∧
      out.map octets = Ecc.Spec.X25519.x25519Batch (octets k) (points.map octets) :=
  Iff.rfl

/-- `x25519_batch_in_place`: every slot gets what `x25519` returns for the point it held. -/
theorem x25519_batch_in_place_spec (k : Array Std.U8 32#usize)
    (points : Slice (Array Std.U8 32#usize)) :
    batch.x25519_batch_in_place k points ⦃ out => BatchOf k points.val out.val ⦄ :=
  x25519.wasm32.x25519_batch_in_place_spec k points

/-- **`x25519_batch`**: with as many output slots as points, every slot gets what `x25519`
returns for its point; otherwise the lengths are reported and nothing is written. -/
theorem x25519_batch_spec (k : Array Std.U8 32#usize)
    (points out : Slice (Array Std.U8 32#usize)) :
    batch.x25519_batch k points out ⦃ r =>
      if points.val.length = out.val.length then
        r.1 = core.result.Result.Ok () ∧ BatchOf k points.val r.2.val
      else r = (core.result.Result.Err
        { points := Slice.len points, outputs := Slice.len out }, out) ⦄ :=
  x25519.wasm32.x25519_batch_spec k points out

/-- **`x25519_batch_array`**: every element is what `x25519` returns for the point in its
place. -/
theorem x25519_batch_array_spec {N : Std.Usize} (k : Array Std.U8 32#usize)
    (points : Array (Array Std.U8 32#usize) N) :
    batch.x25519_batch_array k points ⦃ out => BatchOf k points.val out.val ⦄ :=
  x25519.wasm32.x25519_batch_array_spec k points

/-- `is_contributory`: set exactly when the shared secret is not all zero octets, the check of
RFC 7748 §6.1. -/
theorem is_contributory_spec (shared : Array Std.U8 32#usize) :
    is_contributory shared ⦃ c => Ch c (∃ k < 32, (shared.val.getD k 0#u8).val ≠ 0) ⦄ :=
  x25519.wasm32.is_contributory_spec shared

end x25519.wasm32.CarryOver
