/-
What `src/unclamped.rs` computes in the group of Edwards25519. For `u` the octets of the
u-coordinate of a point `P` (`u(P) = (1 + y) / (1 − y)`, RFC 7748 §4.1), `x25519_integer` returns
the octets of `u([k]P)` for the integer `k` of its 32 octets, bit 255 included, and
`x25519_unclamped` those of `u([n mod L]P)`; `x25519_base_unclamped` is `u([n mod L]B)`.

`ClampedChain` collapses a chain of `x25519` calls. With `x` the private key and `b₁ … bⱼ` the
blinding factors, `X25519(bⱼ, … X25519(b₁, X25519(x, u)))` is `u([x' b₁' ⋯ bⱼ']P)`, each primed
value clamped (`decodeScalar25519`), and the chain's single ladder by
`8 (x' / 8 · b₁' ⋯ bⱼ' mod L)` gives the same point, since `x'` is a multiple of 8 and `[8 L]` is
zero on Edwards25519 (`Ecc25519.smul_8L`). The theorems are over the points of Edwards25519; on
an input that is no such point's u-coordinate, a point of the quadratic twist, the two may
differ, as the twist's group order is not `8 L`.
-/
import X25519.Proofs.UnclampedX25519
import Ecc25519.Proofs.EdwardsOrder

open Aeneas Aeneas.Std Result

namespace x25519

open _root_.ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc25519.Ladder Ecc.Spec Ecc.Spec.Montgomery Ecc25519.BaseData

/-- From the octets of `u(P)`, RFC 7748 §5's ladder over `B` bits of `K` gives the octets of
`u([K mod 2^B]P)`. -/
theorem ladder_group (B K : Nat) (P : CPt) :
    encodeUCoordinate 255 (Montgomery.ladder Ecc.Spec.X25519.a24 B K
      (Fp.ofNat (decodeUCoordinate 255 (encodeUCoordinate 255 (uF P.1))))) =
    encodeUCoordinate 255 (uF ((K % 2 ^ B) • P).1) := by
  rw [decodeU_encodeU]
  congr 1
  apply zOf_injective
  rw [zOf_uF, zOf_ladder, a24_value, uF_val, zOf_ofNat,
    show (((montU P.1).val : Nat) : ZMod Ecc.Spec.X25519.p) = montU P.1 from
      ZMod.natCast_zmod_val (montU P.1)]
  exact rfcLadder_montU d_a24 P B K

/-- **`x25519_integer` in the group**: `u([k]P)`, for the integer `k` of all 256 bits. -/
theorem x25519_integer_group (k u : Array Std.U8 32#usize) (P : CPt)
    (hu : octets u = encodeUCoordinate 255 (uF P.1)) :
    unclamped.x25519_integer k u ⦃ out =>
      octets out = encodeUCoordinate 255 (uF ((leNat k) • P).1) ⦄ := by
  apply WP.spec_mono (x25519_integer_spec k u)
  intro out h
  rw [h, hu, ladder_group, Nat.mod_eq_of_lt (leNat_lt32 k)]

/-- **`x25519_unclamped` in the group**: `u([n mod L]P)`. -/
theorem x25519_unclamped_group
    (k : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (n : Nat)
    (hk : scalar.SRepr k n) (u : Array Std.U8 32#usize) (P : CPt)
    (hu : octets u = encodeUCoordinate 255 (uF P.1)) :
    unclamped.x25519_unclamped k u ⦃ out =>
      octets out = encodeUCoordinate 255 (uF ((n % Ecc.Spec.Ed25519.L) • P).1) ⦄ := by
  apply WP.spec_mono (x25519_unclamped_spec k n hk u)
  intro out h
  rw [h, hu, ladder_group, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ L_pos) L_lt_253)]

/-- **`x25519_base_unclamped` in the group**: `u([n mod L]B)`. -/
theorem x25519_base_unclamped_group
    (k : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (n : Nat)
    (hk : scalar.SRepr k n) :
    unclamped.x25519_base_unclamped k ⦃ out =>
      octets out = encodeUCoordinate 255 (uF ((n % Ecc.Spec.Ed25519.L) • Bc).1) ⦄ := by
  apply WP.spec_mono (x25519_base_unclamped_spec k n hk)
  intro out hout
  have hQ : toPt (Ed25519.curve.smul (n % Ecc.Spec.Ed25519.L) Ed25519.curve.g) =
      ((n % Ecc.Spec.Ed25519.L) • Bc).1 := by
    rw [smul_spec _ (Bpt_eq ▸ onE_B), ← Bpt_eq, CPt.nsmul_val]
    rfl
  rw [hQ, ← uF_val] at hout
  exact encodeUCoordinate_eq out _ hout

/-! ## The collapsed chain -/

theorem smul_8L_cpt (P : CPt) : (8 * Ecc.Spec.Ed25519.L) • P = 0 :=
  Subtype.ext (by rw [CPt.nsmul_val, CPt.zero_val]; exact smul_8L P.2)

/-- `[8 (A mod L)]P = [8 A]P` on Edwards25519. -/
theorem cofactor_mod (A : Nat) (P : CPt) :
    (8 * (A % Ecc.Spec.Ed25519.L)) • P = (8 * A) • P := by
  conv_rhs => rw [← Nat.mod_add_div A Ecc.Spec.Ed25519.L]
  rw [mul_add, add_nsmul,
    show 8 * (Ecc.Spec.Ed25519.L * (A / Ecc.Spec.Ed25519.L)) =
      (A / Ecc.Spec.Ed25519.L) * (8 * Ecc.Spec.Ed25519.L) by ring,
    ← smul_smul (A / Ecc.Spec.Ed25519.L) (8 * Ecc.Spec.Ed25519.L) P, smul_8L_cpt, nsmul_zero,
    add_zero]

/-- **`ClampedChain::x25519` in the group**: `u([8 m]P)` for the scalar `m mod L` it keeps. -/
theorem clamped_chain_group
    (c : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize) (m : Nat)
    (hc : scalar.SRepr c m) (u : Array Std.U8 32#usize) (P : CPt)
    (hu : octets u = encodeUCoordinate 255 (uF P.1)) :
    unclamped.ClampedChain.x25519 c u ⦃ out =>
      octets out = encodeUCoordinate 255 (uF ((8 * m) • P).1) ⦄ := by
  apply WP.spec_mono (clamped_chain_x25519_spec c m hc u)
  intro out h
  have hlt : 8 * (m % Ecc.Spec.Ed25519.L) < 2 ^ 256 := by
    have h1 := Nat.mod_lt m L_pos
    have h2 := L_lt_253
    have h3 : (2 : Nat) ^ 256 = 8 * 2 ^ 253 := by norm_num
    omega
  rw [h, hu, ladder_group, Nat.mod_eq_of_lt hlt, cofactor_mod]

/-- A clamped scalar is a multiple of 8. -/
theorem decode_mod8 (x : Array Std.U8 32#usize) :
    Ecc.Spec.X25519.decodeScalar25519 (octets x) % 8 = 0 := by
  obtain ⟨kc, -, hdec, -, h0, h1, h2⟩ := scalar.eq_ok_of_spec (clamp_spec x)
  rw [hdec]
  unfold bit at h0 h1 h2
  norm_num at h0 h1 h2
  omega

/-- The clamped value of each factor. -/
def clampedProd (fs : List (Array Std.U8 32#usize)) : Nat :=
  (fs.map fun f => Ecc.Spec.X25519.decodeScalar25519 (octets f)).prod

theorem fold_group (fs : List (Array Std.U8 32#usize)) (n : Nat) (P : CPt) :
    fs.foldl (fun acc f => Ecc.Spec.X25519.x25519 (octets f) acc)
        (encodeUCoordinate 255 (uF (n • P).1)) =
      encodeUCoordinate 255 (uF ((n * clampedProd fs) • P).1) := by
  induction fs generalizing n with
  | nil => simp [clampedProd]
  | cons f fs ih =>
    rw [List.foldl_cons, x25519_group (octets f) (by simp [octets]) (n • P), smul_smul, ih]
    unfold clampedProd
    rw [List.map_cons, List.prod_cons, mul_comm _ n, mul_assoc]

/-- **The collapse**: with the scalar `x / 8 · b₁ ⋯ bⱼ` that `ClampedChain::new` and `blind`
keep, `ClampedChain::x25519` returns what the chain of `x25519` calls by `x`, `b₁`, …, `bⱼ`
returns, for every point of Edwards25519. -/
theorem clamped_chain_matches_chain
    (c : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize)
    (x : Array Std.U8 32#usize) (fs : List (Array Std.U8 32#usize))
    (hc : scalar.SRepr c (Ecc.Spec.X25519.decodeScalar25519 (octets x) / 8 * clampedProd fs))
    (u : Array Std.U8 32#usize) (P : CPt) (hu : octets u = encodeUCoordinate 255 (uF P.1)) :
    unclamped.ClampedChain.x25519 c u ⦃ out => octets out =
      fs.foldl (fun acc f => Ecc.Spec.X25519.x25519 (octets f) acc)
        (Ecc.Spec.X25519.x25519 (octets x) (octets u)) ⦄ := by
  apply WP.spec_mono (clamped_chain_group c _ hc u P hu)
  intro out h
  rw [h, hu, x25519_group (octets x) (by simp [octets]) P, fold_group, ← mul_assoc,
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (decode_mod8 x))]

/-- `ClampedChain::new` starts the chain with no factors. -/
theorem clamped_chain_new_chain (x : Array Std.U8 32#usize) :
    unclamped.ClampedChain.new x ⦃ c => scalar.SRepr c
      (Ecc.Spec.X25519.decodeScalar25519 (octets x) / 8 * clampedProd []) ⦄ := by
  apply WP.spec_mono (clamped_chain_new_spec x)
  intro c hc
  simpa [clampedProd] using hc

theorem clampedProd_append (fs : List (Array Std.U8 32#usize)) (f : Array Std.U8 32#usize) :
    clampedProd (fs.concat f) = clampedProd fs * Ecc.Spec.X25519.decodeScalar25519 (octets f) := by
  simp [clampedProd]

/-- `ClampedChain::blind` appends a factor to the chain. -/
theorem clamped_chain_blind_chain
    (c : _root_.ecc_field.element.Fe _root_.ecc_25519.scalar.Order 4#usize)
    (x f : Array Std.U8 32#usize) (fs : List (Array Std.U8 32#usize))
    (hc : scalar.SRepr c (Ecc.Spec.X25519.decodeScalar25519 (octets x) / 8 * clampedProd fs)) :
    unclamped.ClampedChain.blind c f ⦃ r => scalar.SRepr r
      (Ecc.Spec.X25519.decodeScalar25519 (octets x) / 8 * clampedProd (fs.concat f)) ⦄ := by
  rw [clampedProd_append, ← mul_assoc]
  exact clamped_chain_blind_spec c _ hc f

end x25519
