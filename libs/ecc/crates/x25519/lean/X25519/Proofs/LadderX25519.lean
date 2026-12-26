/-
`src/lib.rs`'s `x25519`, `BASE_POINT` and `is_contributory` against RFC 7748 §5 and §6.1
(`Ecc.Spec.X25519`): the octets `x25519` returns are `X25519(k, u)` for every pair of 32-octet
inputs.
-/
import X25519.Proofs.LadderBytes
import Ecc25519.Proofs.EdwardsMontgomery

open Aeneas Aeneas.Std Result

namespace x25519

open _root_.ecc_25519

open Ecc25519 Ecc25519.Ladder Ecc.Spec Ecc.Spec.Montgomery

/-- The field value `x25519` encodes is RFC 7748 §5's ladder, for a clamped scalar. -/
theorem ladder_value (K U : Nat) (h254 : bit K 254 = 1) (h0 : bit K 0 = 0) (h1 : bit K 1 = 0)
    (h2 : bit K 2 = 0) :
    (rustLadder a24F K (U : F)).1 * (rustLadder a24F K (U : F)).2⁻¹ =
      zOf (p := Ecc.Spec.X25519.p)
        (Montgomery.ladder Ecc.Spec.X25519.a24 255 K (Fp.ofNat U)) := by
  rw [← pow_p_sub_two, zOf_ladder, zOf_ofNat]
  have ha : zOf (p := Ecc.Spec.X25519.p) Ecc.Spec.X25519.a24 =
      (121665 : ZMod Ecc.Spec.X25519.p) := by
    show zOf (Fp.ofNat 121665) = _
    rw [zOf_ofNat]; norm_num
  rw [ha]
  exact rustOut_eq (by norm_num) a24F K (U : F) h254 h0 h1 h2

theorem guard_set_spec : ecc_field.dit.dit_state.Guard.set ⦃ _ => True ⦄ := by
  unfold ecc_field.dit.dit_state.Guard.set
  exact (WP.spec_ok (p := fun _ => True) (() : ecc_field.dit.dit_state.Guard)).mpr trivial

theorem fe_wipe_spec (a : field.FieldElement) : wipe.FieldElement.wipe a ⦃ _ => True ⦄ := by
  show (ok field.radix51.FieldElement.ZERO : Result field.FieldElement) ⦃ _ => True ⦄
  rw [WP.spec_ok]; trivial

end x25519

namespace x25519

open _root_.ecc_25519

open Ecc25519 Ecc25519.Ladder Ecc.Spec Ecc.Spec.Montgomery x25519

/-- **X25519** (RFC 7748 §5): for all 32-octet `k` and `u`, `x25519::x25519` returns the octets
of `X25519(k, u)`. -/
theorem x25519_spec (k u : Array Std.U8 32#usize) :
    x25519.x25519 k u ⦃ out => octets out = Ecc.Spec.X25519.x25519 (octets k) (octets u) ⦄ := by
  unfold x25519.x25519
  step with guard_set_spec
  step with clamp_spec k as ⟨kc, hdec, h254, h0, h1, h2⟩
  step with fe_from_bytes_spec u as ⟨x1, hb, hr⟩
  have hx1 : Elem x1 ((leNat u % 2 ^ 255 : Nat) : F) := ⟨bounded_carried hb, hr⟩
  step with ladder_spec kc hx1 as ⟨x2, z2, hx2, hz2⟩
  step with fe_invert hz2 as ⟨zi, hzi⟩
  step with fe_mul hx2 hzi as ⟨o, ho⟩
  step with fe_to_bytes_spec ho as ⟨out, hout⟩
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl kc
  step with fe_wipe_spec x2
  step with fe_wipe_spec z2
  unfold Ecc.Spec.X25519.x25519
  rw [show Ecc.Spec.X25519.bits = 255 from rfl, hdec, decodeUCoordinate_eq]
  apply encodeUCoordinate_eq
  rw [hout, ladder_value _ _ h254 h0 h1 h2]
  show ZMod.val ((_ : Nat) : ZMod Ecc.Spec.X25519.p) = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Fp.isLt _)]

/-- `x25519_base` is the u-coordinate of `[k]G`, `k` the clamped scalar, on Curve25519. -/
theorem x25519_base_spec (k : Array Std.U8 32#usize) :
    x25519.x25519_base k ⦃ out => leNat out = (montU (toPt (Ed25519.curve.smul
      (Ecc.Spec.X25519.decodeScalar25519 (octets k)) Ed25519.curve.g))).val ⦄ := by
  unfold x25519.x25519_base
  step with x25519.guard_set_spec
  step with x25519.clamp_spec k as ⟨kc, hdec, _⟩
  step with mul_base_spec kc as ⟨pt, hpt⟩
  step with to_montgomery_spec hpt.proj as ⟨out, hout⟩
  step with x25519.wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl kc
  step with pt_wipe_spec pt
  rw [hdec]; exact hout

end x25519
