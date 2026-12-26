/-
The public scalar operations of `src/scalar.rs` on the 64-bit backend, against arithmetic modulo
the group order `L` (RFC 8032 §5.1): reductions of 32 and 64 octets, the canonical decoding and
the encoding. A scalar is ecc-field's element `Fe<4, Order>` with `Order`'s modulus `L`, so its
specifications are ecc-field's `Repr`.
-/
import Ecc25519.Proofs.ScalarReduce
import Ecc25519.Proofs.Choice
import EccField.Proofs.Element

open Aeneas Aeneas.Std Result

namespace ecc_25519.scalar

open _root_.ecc_field (val Valid IsMask)

/-- `Order`'s `FieldParams` as ecc-field's. -/
abbrev orderInst := ecc_25519.ecc_field.element.FieldParams.toEccField
  scalar.Order.Insts.Ecc_fieldElementFieldParams4

theorem val_L_arr : val scalar.L = Ecc.Spec.Ed25519.L := by
  rw [_root_.ecc_field.val_four, L_eq]; simp [scalar.L]

theorem eq_ok_of_spec {α : Type} {m : Result α} {post : α → Prop} (h : m ⦃ v => post v ⦄) :
    ∃ v, m = ok v ∧ post v := by
  cases m with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem order_modulus_exists : ∃ m, orderInst.MODULUS = ok m ∧ m.p = scalar.L ∧ Valid m := by
  have h := _root_.ecc_field.new_spec scalar.L (by decide) (by decide)
    (by rw [val_L_arr, L_eq]) (by rw [val_L_arr, L_eq]; norm_num)
    (by rw [val_L_arr, L_eq]; norm_num)
  obtain ⟨m, hm, hp, hv⟩ := eq_ok_of_spec h
  refine ⟨m, ?_, hp, hv⟩
  show scalar.Order.Insts.Ecc_fieldElementFieldParams4.MODULUS = ok m
  unfold scalar.Order.Insts.Ecc_fieldElementFieldParams4.MODULUS
  exact hm

/-- The modulus `Order`'s `MODULUS` evaluates to. -/
noncomputable def orderM : _root_.ecc_field.modulus.Modulus 4#usize :=
  Classical.choose order_modulus_exists

theorem orderM_spec : orderInst.MODULUS = ok orderM ∧ orderM.p = scalar.L ∧ Valid orderM :=
  Classical.choose_spec order_modulus_exists

theorem val_orderM : val orderM.p = Ecc.Spec.Ed25519.L := by rw [orderM_spec.2.1, val_L_arr]

instance orderM_neZero : NeZero (val orderM.p) := ⟨by rw [val_orderM, L_eq]; norm_num⟩

/-- The scalar `s` stands for the residue of `k` modulo `L`. -/
def SRepr (s : _root_.ecc_field.element.Fe scalar.Order 4#usize) (k : Nat) : Prop :=
  _root_.ecc_field.Repr orderM s (Ecc.Spec.Fp.ofNat k)

theorem to_scalar_spec (x : Array Std.U64 4#usize) (hx : val x < Ecc.Spec.Ed25519.L) :
    scalar.to_scalar x ⦃ s => SRepr s (val x) ⦄ := by
  unfold scalar.to_scalar ecc_field.element.Fe.from_canonical
  have h := _root_.ecc_field.fe_from_canonical_spec orderInst orderM orderM_spec.1 orderM_spec.2.2 x
  step with h as ⟨f, c, hm, hc, hr⟩
  have hx' : val x < val orderM.p := by rw [val_orderM]; exact hx
  simp only [hx', if_true] at hr
  exact hr

/-- `from_wide_bytes`: RFC 8032's reduction of 64 octets modulo `L`. -/
theorem from_wide_bytes_spec (bytes : Array Std.U8 64#usize) :
    scalar.from_wide_bytes bytes ⦃ s => SRepr s (Ecc25519.leNat bytes % Ecc.Spec.Ed25519.L) ⦄ := by
  unfold scalar.from_wide_bytes
  step with reduce_512_spec bytes as ⟨a, ha⟩
  apply WP.spec_mono (to_scalar_spec a (by rw [ha]; exact Nat.mod_lt _ (by rw [L_eq]; norm_num)))
  intro s hs; rwa [ha] at hs

/-- `reduce_wide_bytes`: the encoding of 64 octets reduced modulo `L`. -/
theorem reduce_wide_bytes_spec (bytes : Array Std.U8 64#usize) :
    scalar.reduce_wide_bytes bytes ⦃ out =>
      Ecc25519.leNat out = Ecc25519.leNat bytes % Ecc.Spec.Ed25519.L ⦄ := by
  unfold scalar.reduce_wide_bytes
  step with reduce_512_spec bytes as ⟨a, ha⟩
  apply WP.spec_mono (le_bytes_spec a)
  intro o ho; rw [ho, ha]

/-- `from_bytes_reduced`: 32 octets reduced modulo `L`. -/
theorem from_bytes_reduced_spec (bytes : Array Std.U8 32#usize) :
    scalar.from_bytes_reduced bytes ⦃ s =>
      SRepr s (Ecc25519.leNat bytes % Ecc.Spec.Ed25519.L) ⦄ := by
  unfold scalar.from_bytes_reduced
  step with le_limbs_spec 0#usize bytes (by simp) as ⟨v, hv⟩
  step as ⟨i0, h0⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have hv5 : val (Array.make 5#usize [i0, i1, i2, i3, 0#u64] (by simp)) = val v := by
    rw [val_make5, _root_.ecc_field.val_four, h0, h1, h2, h3, _root_.ecc_field.getElem_eq_getD,
      _root_.ecc_field.getElem_eq_getD, _root_.ecc_field.getElem_eq_getD,
      _root_.ecc_field.getElem_eq_getD]
    simp
  have hlt : val v < 2 ^ 256 := by rw [hv]; exact Nat.mod_lt _ (by norm_num)
  step with reduce_259_spec _ (by rw [hv5]; omega) as ⟨a, ha⟩
  have hb : Ecc25519.leNat bytes < 2 ^ 256 := by have := leNat_lt bytes; simpa using this
  apply WP.spec_mono (to_scalar_spec a (by rw [ha]; exact Nat.mod_lt _ (by rw [L_eq]; norm_num)))
  intro s hs
  rwa [ha, hv5, hv, Nat.mul_zero, pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt hb] at hs

/-- `to_bytes`: the residue in `[0, L)` as 32 little-endian octets. -/
theorem to_bytes_spec (s : _root_.ecc_field.element.Fe scalar.Order 4#usize) (k : Nat)
    (hs : SRepr s k) :
    scalar.to_bytes s ⦃ out => Ecc25519.leNat out = k % Ecc.Spec.Ed25519.L ⦄ := by
  unfold scalar.to_bytes ecc_field.element.Fe.to_canonical
  have h := _root_.ecc_field.fe_to_canonical_spec orderInst orderM orderM_spec.1 orderM_spec.2.2
    s _ hs
  step with h as ⟨v, hv⟩
  apply WP.spec_mono (le_bytes_spec v)
  intro o ho
  rw [ho, hv]
  show (k % val orderM.p) = _
  rw [val_orderM]

/-- `from_canonical_bytes`: the scalar of 32 octets and whether their value is below `L`, the
check RFC 8032 §5.1.7 makes of `S`. -/
theorem from_canonical_bytes_spec (bytes : Array Std.U8 32#usize) :
    scalar.from_canonical_bytes bytes ⦃ r => Ch r.2 (Ecc25519.leNat bytes < Ecc.Spec.Ed25519.L) ∧
      (Ecc25519.leNat bytes < Ecc.Spec.Ed25519.L → SRepr r.1 (Ecc25519.leNat bytes)) ⦄ := by
  unfold scalar.from_canonical_bytes ecc_field.element.Fe.from_canonical
  step with le_limbs_spec 0#usize bytes (by simp) as ⟨v, hv⟩
  have hb : Ecc25519.leNat bytes < 2 ^ 256 := by have := leNat_lt bytes; simpa using this
  have hv' : val v = Ecc25519.leNat bytes := by
    rw [hv, Nat.mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hb]
  apply WP.spec_mono (_root_.ecc_field.fe_from_canonical_spec orderInst orderM orderM_spec.1
    orderM_spec.2.2 v)
  rintro r ⟨hm, hc, hr⟩
  rw [hv', val_orderM] at hc
  refine ⟨⟨hm, hc⟩, fun hlt => ?_⟩
  have hx' : val v < val orderM.p := by rw [val_orderM, hv']; exact hlt
  simp only [hx', if_true] at hr
  unfold SRepr; rw [← hv']; exact hr

end ecc_25519.scalar
