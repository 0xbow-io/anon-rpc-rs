/-
Point encoding in `src/edwards.rs` on the 64-bit backend: `affine` divides by `Z`, and
`compress` writes RFC 8032 §5.1.2's encoding, `y` in 255 little-endian bits with the parity of `x`
in bit 255.
-/
import Ecc25519.Proofs.EdwardsPoint
import Ecc25519.Proofs.Octets

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc.Spec

theorem leNat_top (a : Array Std.U8 32#usize) :
    leNat a = scalar.digitSum 256 (fun j => (a.val.getD j 0#u8).val) 31 +
      2 ^ 248 * (a.val.getD 31 0#u8).val := by
  rw [scalar.leNat_eq, show (32#usize).val = 31 + 1 from rfl, scalar.digitSum_succ]
  ring

theorem leNat_set_top (a : Array Std.U8 32#usize) (i : Std.Usize) (hi : i.val = 31)
    (v : Std.U8) : leNat (Std.Array.set a i v) = scalar.digitSum 256 (fun j => (a.val.getD j 0#u8).val) 31 +
      2 ^ 248 * v.val := by
  rw [leNat_top]
  have hl : 31 < a.val.length := by rw [a.property]; decide
  simp only [Array.set_val_eq, hi,
    scalar.getD_set_u8 _ _ _ _ hl, if_true]
  congr 1

theorem affine_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : ProjRepr a P) :
    edwards.EdwardsPoint.affine a ⦃ r => Elem r.1 P.x ∧ Elem r.2 P.y ⦄ := by
  obtain ⟨-, Z, hZ, hx, hy, hz⟩ := ha
  unfold edwards.EdwardsPoint.affine
  step with fe_invert hz as ⟨zi, hzi⟩
  step with fe_mul hx hzi as ⟨x, hxx⟩
  step with fe_mul hy hzi as ⟨y, hyy⟩
  refine ⟨?_, ?_⟩
  · convert hxx using 1; field_simp
  · convert hyy using 1; field_simp

/-- `compress`: the little-endian value of the octets is `y + 2^255 (x mod 2)`. -/
theorem compress_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : ProjRepr a P) :
    edwards.EdwardsPoint.compress a ⦃ out => leNat out = P.y.val + 2 ^ 255 * (P.x.val % 2) ⦄ := by
  unfold edwards.EdwardsPoint.compress
  step with affine_spec ha as ⟨x, y, hx, hy⟩
  step with fe_to_bytes_spec hy as ⟨ob, hout⟩
  step with fe_is_negative hx as ⟨c, hc⟩
  step with ch_mask_spec as ⟨m, hm⟩
  simp only [lift, bind_ok]
  have hbit : (m &&& 1#u64).val = P.x.val % 2 := by
    rw [UScalar.val_and, hm]
    rcases mask_cases hc.1 with h0 | h1
    · rw [h0]
      have : ¬ P.x.val % 2 = 1 := fun h => (hc.2.mpr h) h0
      simp; omega
    · rw [h1]
      have : P.x.val % 2 = 1 := hc.2.mp (by rw [h1]; norm_num)
      rw [this]; decide
  have hfb : field.FIELD_BYTES = 32#usize := by unfold field.FIELD_BYTES; rfl
  simp only [hfb]
  step*
  have hi4 : i4.val = 31 := by rw [i4_post]
  have hl : 31 < ob.val.length := by rw [ob.property]; decide
  have h5 : i5 = ob.val.getD 31 0#u8 := by
    rw [i5_post, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by first | exact hl | (rw [hi4]; exact hl))]
    simp [hi4]
  have hy : P.y.val < 2 ^ 255 := lt_trans (ZMod.val_lt _) (by unfold p; norm_num)
  have htop := leNat_top ob
  have hD := scalar.digitSum_lt (b := 256) (f := fun j => (ob.val.getD j 0#u8).val)
    (fun j => by have := (ob.val.getD j 0#u8).hBounds; scalar_tac) 31
  have h5lt : i5.val < 2 ^ 7 := by
    rw [h5]
    have : (256 : Nat) ^ 31 = 2 ^ 248 := by norm_num
    omega
  have hb1 : (m &&& 1#u64).val ≤ 1 := by rw [hbit]; omega
  have h3 : i3.val = (m &&& 1#u64).val * 2 ^ 7 := by
    have hc8 : (UScalar.cast UScalarTy.U8 (m &&& 1#u64)).val = (m &&& 1#u64).val := by
      rw [UScalar.cast_val_eq, show UScalarTy.U8.numBits = 8 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    rw [i3_post, hc8, Nat.shiftLeft_eq]
    rcases (by omega : (m &&& 1#u64).val = 0 ∨ (m &&& 1#u64).val = 1) with h | h <;>
      rw [h] <;> simp [U8.size, U8.numBits]
  have hor : (i5 ||| i3).val = i5.val + (m &&& 1#u64).val * 2 ^ 7 := by
    rw [UScalar.val_or, h3, or_disjoint _ _ _ h5lt]
  rw [out_post, leNat_set_top _ _ hi4, hor, ← hout, htop, ← h5, hbit]
  ring


/-- A point of the specification's curve as a point over `F`. -/
def toPt (Q : Ed25519.Point) : Pt := ⟨Ecc25519.toZ Q.x, Ecc25519.toZ Q.y⟩

theorem val_toZ (a : Fp p) : (Ecc25519.toZ a).val = a.val := by
  unfold Ecc25519.toZ
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]

/-- RFC 8032 §5.1.2's encoding of the octets whose value `compress` states. -/
theorem encodePoint_eq (out : Array Std.U8 32#usize) (Q : Ed25519.Point)
    (h : leNat out = Q.y.val + 2 ^ 255 * (Q.x.val % 2)) :
    octets out = Ed25519.encodePoint Q := by
  unfold Ed25519.encodePoint Ed25519.leOctets
  apply List.ext_getElem
  · simp [octets, Ed25519.octets]
  · intro i h1 h2
    simp only [octets, List.getElem_map, List.getElem_range]
    have hi : i < out.val.length := by simpa [octets] using h1
    rw [w8_eq_ofNat, ← h, show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [pow_mul]; norm_num,
      leNat_eq, leL_byte _ _ hi, getElem!_pos out.val i hi]

theorem compress_encode {a : edwards.EdwardsPoint} {Q : Ed25519.Point} (ha : ProjRepr a (toPt Q)) :
    edwards.EdwardsPoint.compress a ⦃ out => octets out = Ed25519.encodePoint Q ⦄ := by
  apply WP.spec_mono (compress_spec ha)
  intro out h
  apply encodePoint_eq
  rw [h]
  simp only [toPt]
  rw [val_toZ Q.y, val_toZ Q.x]

end ecc_25519
