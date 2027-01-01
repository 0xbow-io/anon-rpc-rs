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

/-! ## Unclamped X25519 -/

section Unclamped

open Ecc.Spec.Montgomery

/-- **`x25519_integer`**: RFC 7748 §5's ladder over all 256 bits of `k`, taken as they are. -/
theorem x25519_integer_spec (k u : Array Std.U8 32#usize) :
    unclamped.x25519_integer k u ⦃ out => octets out = encodeUCoordinate 255
      (Montgomery.ladder Ecc.Spec.X25519.a24 256 (leNat k)
        (Fp.ofNat (decodeUCoordinate 255 (octets u)))) ⦄ :=
  x25519.wasm32.x25519_integer_spec k u

/-- **`x25519_unclamped`**: RFC 7748 §5's ladder over the 253 bits of `n mod L`. -/
theorem x25519_unclamped_spec
    (k : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (n : Nat)
    (hk : _root_.ecc_25519.wasm32.scalar.SRepr k n) (u : Array Std.U8 32#usize) :
    unclamped.x25519_unclamped k u ⦃ out => octets out = encodeUCoordinate 255
      (Montgomery.ladder Ecc.Spec.X25519.a24 253 (n % Ecc.Spec.Ed25519.L)
        (Fp.ofNat (decodeUCoordinate 255 (octets u)))) ⦄ :=
  x25519.wasm32.x25519_unclamped_spec k n hk u

/-- **`x25519_base_unclamped`** is the u-coordinate of `[n mod L]G`. -/
theorem x25519_base_unclamped_spec
    (k : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (n : Nat)
    (hk : _root_.ecc_25519.wasm32.scalar.SRepr k n) :
    unclamped.x25519_base_unclamped k ⦃ out => leNat out = (montU (toPt (Ed25519.curve.smul
      (n % Ecc.Spec.Ed25519.L) Ed25519.curve.g))).val ⦄ :=
  x25519.wasm32.x25519_base_unclamped_spec k n hk

/-- **`cofactor_integer`** is the 32 octets of `8 (n mod L)`. -/
theorem cofactor_integer_spec
    (k : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (n : Nat)
    (hk : _root_.ecc_25519.wasm32.scalar.SRepr k n) :
    unclamped.cofactor_integer k ⦃ out => leNat out = 8 * (n % Ecc.Spec.Ed25519.L) ⦄ :=
  x25519.wasm32.cofactor_integer_spec k n hk

/-- **`ClampedChain::new`** keeps `x / 8`, `x` the clamped private key. -/
theorem clamped_chain_new_spec (x : Array Std.U8 32#usize) :
    unclamped.ClampedChain.new x ⦃ c =>
      _root_.ecc_25519.wasm32.scalar.SRepr c (Ecc.Spec.X25519.decodeScalar25519 (octets x) / 8) ⦄ :=
  x25519.wasm32.clamped_chain_new_spec x

/-- **`ClampedChain::blind`** multiplies the scalar it keeps by the clamped factor, modulo `L`. -/
theorem clamped_chain_blind_spec
    (c : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (m : Nat)
    (hc : _root_.ecc_25519.wasm32.scalar.SRepr c m) (f : Array Std.U8 32#usize) :
    unclamped.ClampedChain.blind c f ⦃ r =>
      _root_.ecc_25519.wasm32.scalar.SRepr r (m * Ecc.Spec.X25519.decodeScalar25519 (octets f)) ⦄ :=
  x25519.wasm32.clamped_chain_blind_spec c m hc f

/-- **`ClampedChain::x25519`** is RFC 7748 §5's ladder over 256 bits of `8 (m mod L)`. -/
theorem clamped_chain_x25519_spec
    (c : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (m : Nat)
    (hc : _root_.ecc_25519.wasm32.scalar.SRepr c m) (u : Array Std.U8 32#usize) :
    unclamped.ClampedChain.x25519 c u ⦃ out => octets out = encodeUCoordinate 255
      (Montgomery.ladder Ecc.Spec.X25519.a24 256 (8 * (m % Ecc.Spec.Ed25519.L))
        (Fp.ofNat (decodeUCoordinate 255 (octets u)))) ⦄ :=
  x25519.wasm32.clamped_chain_x25519_spec c m hc u

/-- Dropping a `ClampedChain` leaves the scalar zero. -/
theorem clamped_chain_drop_spec
    (c : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) :
    unclamped.ClampedChain.Insts.CoreOpsDropDrop.drop c ⦃ r =>
      _root_.ecc_25519.wasm32.scalar.SRepr r 0 ⦄ :=
  x25519.wasm32.clamped_chain_drop_spec c

/-- **`x25519_integer` in the group**: `u([k]P)`. -/
theorem x25519_integer_group (k u : Array Std.U8 32#usize) (P : _root_.ecc_25519.CPt)
    (hu : octets u = encodeUCoordinate 255 (_root_.x25519.uF P.1)) :
    unclamped.x25519_integer k u ⦃ out =>
      octets out = encodeUCoordinate 255 (_root_.x25519.uF ((leNat k) • P).1) ⦄ :=
  x25519.wasm32.x25519_integer_group k u P hu

/-- **`x25519_unclamped` in the group**: `u([n mod L]P)`. -/
theorem x25519_unclamped_group
    (k : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (n : Nat)
    (hk : _root_.ecc_25519.wasm32.scalar.SRepr k n) (u : Array Std.U8 32#usize) (P : _root_.ecc_25519.CPt)
    (hu : octets u = encodeUCoordinate 255 (_root_.x25519.uF P.1)) :
    unclamped.x25519_unclamped k u ⦃ out =>
      octets out = encodeUCoordinate 255 (_root_.x25519.uF ((n % Ecc.Spec.Ed25519.L) • P).1) ⦄ :=
  x25519.wasm32.x25519_unclamped_group k n hk u P hu

/-- **`x25519_base_unclamped` in the group**: `u([n mod L]B)`. -/
theorem x25519_base_unclamped_group
    (k : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (n : Nat)
    (hk : _root_.ecc_25519.wasm32.scalar.SRepr k n) :
    unclamped.x25519_base_unclamped k ⦃ out =>
      octets out = encodeUCoordinate 255 (_root_.x25519.uF ((n % Ecc.Spec.Ed25519.L) • _root_.ecc_25519.Bc).1) ⦄ :=
  x25519.wasm32.x25519_base_unclamped_group k n hk

/-- **`ClampedChain::x25519` in the group**: `u([8 m]P)`. -/
theorem clamped_chain_group
    (c : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (m : Nat)
    (hc : _root_.ecc_25519.wasm32.scalar.SRepr c m) (u : Array Std.U8 32#usize) (P : _root_.ecc_25519.CPt)
    (hu : octets u = encodeUCoordinate 255 (_root_.x25519.uF P.1)) :
    unclamped.ClampedChain.x25519 c u ⦃ out =>
      octets out = encodeUCoordinate 255 (_root_.x25519.uF ((8 * m) • P).1) ⦄ :=
  x25519.wasm32.clamped_chain_group c m hc u P hu

/-- **The collapse**: with the scalar `x / 8 · b₁ ⋯ bⱼ` that `new` and `blind` keep,
`ClampedChain::x25519` returns what the chain of `x25519` calls returns, for every point of
Edwards25519. -/
theorem clamped_chain_matches_chain
    (c : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize)
    (x : Array Std.U8 32#usize) (fs : List (Array Std.U8 32#usize))
    (hc : _root_.ecc_25519.wasm32.scalar.SRepr c
      (Ecc.Spec.X25519.decodeScalar25519 (octets x) / 8 * _root_.x25519.clampedProd fs))
    (u : Array Std.U8 32#usize) (P : _root_.ecc_25519.CPt)
    (hu : octets u = encodeUCoordinate 255 (_root_.x25519.uF P.1)) :
    unclamped.ClampedChain.x25519 c u ⦃ out => octets out =
      fs.foldl (fun acc f => Ecc.Spec.X25519.x25519 (octets f) acc)
        (Ecc.Spec.X25519.x25519 (octets x) (octets u)) ⦄ :=
  x25519.wasm32.clamped_chain_matches_chain c x fs hc u P hu

/-- `ClampedChain::new` starts the chain with no factors. -/
theorem clamped_chain_new_chain (x : Array Std.U8 32#usize) :
    unclamped.ClampedChain.new x ⦃ c => _root_.ecc_25519.wasm32.scalar.SRepr c
      (Ecc.Spec.X25519.decodeScalar25519 (octets x) / 8 * _root_.x25519.clampedProd []) ⦄ :=
  x25519.wasm32.clamped_chain_new_chain x

/-- `ClampedChain::blind` appends a factor to the chain. -/
theorem clamped_chain_blind_chain
    (c : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize)
    (x f : Array Std.U8 32#usize) (fs : List (Array Std.U8 32#usize))
    (hc : _root_.ecc_25519.wasm32.scalar.SRepr c
      (Ecc.Spec.X25519.decodeScalar25519 (octets x) / 8 * _root_.x25519.clampedProd fs)) :
    unclamped.ClampedChain.blind c f ⦃ r => _root_.ecc_25519.wasm32.scalar.SRepr r
      (Ecc.Spec.X25519.decodeScalar25519 (octets x) / 8 *
        _root_.x25519.clampedProd (fs.concat f)) ⦄ :=
  x25519.wasm32.clamped_chain_blind_chain c x f fs hc

end Unclamped

end x25519.wasm32.CarryOver
