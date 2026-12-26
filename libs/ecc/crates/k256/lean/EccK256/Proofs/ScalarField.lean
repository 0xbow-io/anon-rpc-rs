/-
secp256k1's scalar field `F_n` (`src/field.rs`) against the specification's `Fp Secp256k1.n`.

`EccField.Proofs` proves the shared Montgomery field for any valid modulus, with an element's
value in `Fp (val m.p)`. Here `MODULUS` evaluates to a valid modulus whose value is `n`, so an
element stands for a value of the specification's own field (`ReprQ`), and every operation the
crate calls is the specification's operation on it. `invert` is the specification's inverse
because `n` is prime.
-/
import EccK256.Proofs.BaseField
import EccField.Proofs.Bytes

open Aeneas Aeneas.Std Result WP
open Ecc.Spec

namespace ecc_k256

/-- The element `x` stands for `e` of the specification's `F_q`: its limbs hold `e R mod q`. -/
def ReprQ {F : Type} (q : Nat) (x : _root_.ecc_field.element.Fe F 4#usize) (e : Fp q) : Prop :=
  _root_.ecc_field.val x.limbs = e.val * _root_.ecc_field.R 4#usize % q

/-! ## From a valid modulus of value `q` to `Fp q` -/

section Transfer

variable {F : Type} (inst : ecc_field.element.FieldParams F 4#usize)
  (m : _root_.ecc_field.modulus.Modulus 4#usize) (hm : inst.MODULUS = ok m)
  (hv : _root_.ecc_field.Valid m) {q : Nat} [NeZero q] (hq : _root_.ecc_field.val m.p = q)

include hv in
theorem neZero_of_valid : NeZero (_root_.ecc_field.val m.p) := ⟨by have := hv.hp3; omega⟩

section
variable [NeZero (_root_.ecc_field.val m.p)]

/-- `e` as an element of `Fp (val m.p)`, the field `EccField`'s theorems speak of. Defined by
its value rather than as a structure, so that comparing it with `e` never unfolds `val m.p`. -/
def castQ (e : Fp q) : Fp (_root_.ecc_field.val m.p) := Fp.ofNat e.val

include hq in
theorem castQ_val (e : Fp q) : (castQ m e).val = e.val := by
  unfold castQ Fp.ofNat
  show e.val % _root_.ecc_field.val m.p = e.val
  rw [hq]
  exact Nat.mod_eq_of_lt e.isLt

include hq in
theorem reprQ_iff (x : _root_.ecc_field.element.Fe F 4#usize) (e : Fp q) :
    ReprQ q x e ↔ _root_.ecc_field.Repr m x (castQ m e) := by
  unfold ReprQ _root_.ecc_field.Repr
  rw [castQ_val m hq, hq]

include hq in
theorem castQ_add (a b : Fp q) : castQ m (a + b) = castQ m a + castQ m b := by
  apply _root_.ecc_field.fp_ext
  rw [castQ_val m hq, _root_.ecc_field.fp_add_val, _root_.ecc_field.fp_add_val, castQ_val m hq, castQ_val m hq,
    hq]

include hq in
theorem castQ_mul (a b : Fp q) : castQ m (a * b) = castQ m a * castQ m b := by
  apply _root_.ecc_field.fp_ext
  rw [castQ_val m hq, _root_.ecc_field.fp_mul_val, _root_.ecc_field.fp_mul_val, castQ_val m hq, castQ_val m hq,
    hq]

include hq in
theorem castQ_pow (a : Fp q) (e : Nat) : castQ m (Fp.pow a e) = Fp.pow (castQ m a) e := by
  apply _root_.ecc_field.fp_ext
  rw [castQ_val m hq, _root_.ecc_field.fp_pow_val, _root_.ecc_field.fp_pow_val, castQ_val m hq, hq]

include hq in
theorem castQ_neg (a : Fp q) : castQ m (-a) = -castQ m a := by
  apply _root_.ecc_field.fp_ext
  rw [castQ_val m hq, _root_.ecc_field.fp_neg_val, _root_.ecc_field.fp_neg_val, castQ_val m hq, hq]

include hq in
theorem castQ_sub (a b : Fp q) : castQ m (a - b) = castQ m a - castQ m b := by
  apply _root_.ecc_field.fp_ext
  rw [castQ_val m hq, _root_.ecc_field.fp_sub_val (p := q), _root_.ecc_field.fp_sub_val, castQ_val m hq,
    castQ_val m hq, hq]

include hq in
theorem castQ_eq_iff (a b : Fp q) : castQ m a = castQ m b ↔ a = b := by
  constructor
  · intro h
    apply _root_.ecc_field.fp_ext
    have := congrArg Fp.val h
    rwa [castQ_val m hq, castQ_val m hq] at this
  · rintro rfl; rfl

include hq in
theorem castQ_zero : castQ m (0 : Fp q) = 0 := by
  apply _root_.ecc_field.fp_ext
  rw [castQ_val m hq]
  show 0 % q = 0 % _root_.ecc_field.val m.p
  simp

include hq in
theorem castQ_ofNat (v : Nat) : castQ m (Fp.ofNat v : Fp q) = Fp.ofNat v := by
  apply _root_.ecc_field.fp_ext
  rw [castQ_val m hq]
  show v % q = v % _root_.ecc_field.val m.p
  rw [hq]

include hq in
theorem ofOctets_castQ (b : Bytes) :
    Fp.ofOctets? (p := _root_.ecc_field.val m.p) b = (Fp.ofOctets? (p := q) b).map (castQ m) := by
  unfold Fp.ofOctets?
  simp only
  by_cases h : octetsToInteger b < q
  · have h' : octetsToInteger b < _root_.ecc_field.val m.p := hq ▸ h
    rw [dite_eq_left h, dite_eq_left h']
    show some _ = some (castQ m _)
    congr 1
    apply _root_.ecc_field.fp_ext
    rw [castQ_val m hq]
  · have h' : ¬octetsToInteger b < _root_.ecc_field.val m.p := hq ▸ h
    rw [dite_eq_right h, dite_eq_right h']
    rfl

end

include hm hv hq in
theorem add_q (x y : _root_.ecc_field.element.Fe F 4#usize) (a b : Fp q) (hx : ReprQ q x a)
    (hy : ReprQ q y b) : ecc_field.element.Fe.add inst x y ⦃ z => ReprQ q z (a + b) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx hy
  unfold ecc_field.element.Fe.add
  apply spec_mono (_root_.ecc_field.fe_add_spec inst.toEccField m hm hv x y _ _ hx hy)
  intro z hz
  rwa [reprQ_iff m hq, castQ_add m hq]

include hm hv hq in
theorem sub_q (x y : _root_.ecc_field.element.Fe F 4#usize) (a b : Fp q) (hx : ReprQ q x a)
    (hy : ReprQ q y b) : ecc_field.element.Fe.sub inst x y ⦃ z => ReprQ q z (a - b) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx hy
  unfold ecc_field.element.Fe.sub
  apply spec_mono (_root_.ecc_field.fe_sub_spec inst.toEccField m hm hv x y _ _ hx hy)
  intro z hz
  rwa [reprQ_iff m hq, castQ_sub m hq]

include hm hv hq in
theorem neg_q (x : _root_.ecc_field.element.Fe F 4#usize) (a : Fp q) (hx : ReprQ q x a) :
    ecc_field.element.Fe.neg inst x ⦃ z => ReprQ q z (-a) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx
  unfold ecc_field.element.Fe.neg
  apply spec_mono (_root_.ecc_field.fe_neg_spec inst.toEccField m hm hv x _ hx)
  intro z hz
  rwa [reprQ_iff m hq, castQ_neg m hq]

include hm hv hq in
theorem mul_q (x y : _root_.ecc_field.element.Fe F 4#usize) (a b : Fp q) (hx : ReprQ q x a)
    (hy : ReprQ q y b) : ecc_field.element.Fe.mul inst x y ⦃ z => ReprQ q z (a * b) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx hy
  unfold ecc_field.element.Fe.mul
  apply spec_mono (_root_.ecc_field.fe_mul_spec inst.toEccField m hm hv x y _ _ hx hy)
  intro z hz
  rwa [reprQ_iff m hq, castQ_mul m hq]

include hm hv hq in
theorem select_q (x y : _root_.ecc_field.element.Fe F 4#usize) (a b : Fp q) (hx : ReprQ q x a)
    (hy : ReprQ q y b) (c : _root_.ct_choice.choice.Choice) (hc : _root_.ecc_field.IsMask c) :
    ecc_field.element.Fe.select inst x y c ⦃ z => ReprQ q z (if c.val = 0 then a else b) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx hy
  unfold ecc_field.element.Fe.select
  apply spec_mono (_root_.ecc_field.fe_select_spec inst.toEccField m x y _ _ hx hy c hc)
  intro z hz
  rw [reprQ_iff m hq]
  split <;> simp_all

include hm hv hq in
theorem is_zero_q (x : _root_.ecc_field.element.Fe F 4#usize) (a : Fp q) (hx : ReprQ q x a) :
    ecc_field.element.Fe.is_zero inst x ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a = 0) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx
  unfold ecc_field.element.Fe.is_zero
  apply spec_mono (_root_.ecc_field.fe_is_zero_spec inst.toEccField m hv x _ hx)
  rintro c ⟨hc, hz⟩
  refine ⟨hc, ?_⟩
  rw [hz, ← castQ_zero m hq, castQ_eq_iff m hq]

include hm hv hq in
theorem ct_eq_q (x y : _root_.ecc_field.element.Fe F 4#usize) (a b : Fp q) (hx : ReprQ q x a)
    (hy : ReprQ q y b) :
    ecc_field.element.Fe.ct_eq inst x y ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a = b) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx hy
  unfold ecc_field.element.Fe.ct_eq
  apply spec_mono (_root_.ecc_field.fe_ct_eq_spec inst.toEccField m hv x y _ _ hx hy)
  rintro c ⟨hc, hz⟩
  exact ⟨hc, by rw [hz, castQ_eq_iff m hq]⟩

include hm hv hq in
theorem to_canonical_q (x : _root_.ecc_field.element.Fe F 4#usize) (a : Fp q) (hx : ReprQ q x a) :
    ecc_field.element.Fe.to_canonical inst x ⦃ v => _root_.ecc_field.val v = a.val ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx
  unfold ecc_field.element.Fe.to_canonical
  apply spec_mono (_root_.ecc_field.fe_to_canonical_spec inst.toEccField m hm hv x _ hx)
  intro v hv'
  rwa [castQ_val m hq] at hv'

include hm hv hq in
theorem from_canonical_const_q (value : Array Std.U64 4#usize)
    (hval : _root_.ecc_field.val value < q) :
    ecc_field.element.Fe.from_canonical_const inst value
      ⦃ x => ReprQ q x (Fp.ofNat (_root_.ecc_field.val value)) ⦄ := by
  have := neZero_of_valid m hv
  unfold ecc_field.element.Fe.from_canonical_const
  apply spec_mono (_root_.ecc_field.fe_from_canonical_const_spec inst.toEccField m hm hv value
    (hq ▸ hval))
  intro x hx
  rwa [reprQ_iff m hq, castQ_ofNat m hq]

include hm hv hq in
theorem from_limbs_reduced_q (value : Array Std.U64 4#usize) :
    ecc_field.element.Fe.from_limbs_reduced inst value
      ⦃ x => ReprQ q x (Fp.ofNat (_root_.ecc_field.val value)) ⦄ := by
  have := neZero_of_valid m hv
  unfold ecc_field.element.Fe.from_limbs_reduced
  apply spec_mono (_root_.ecc_field.fe_from_limbs_reduced_spec inst.toEccField m hm hv value)
  intro x hx
  rwa [reprQ_iff m hq, castQ_ofNat m hq]

include hm hv hq in
theorem from_canonical_q (value : Array Std.U64 4#usize) :
    ecc_field.element.Fe.from_canonical inst value ⦃ r => _root_.ecc_field.IsMask r.2 ∧
      (r.2.val ≠ 0 ↔ _root_.ecc_field.val value < q) ∧
      ReprQ q r.1 (if _root_.ecc_field.val value < q then Fp.ofNat (_root_.ecc_field.val value)
        else 0) ⦄ := by
  have := neZero_of_valid m hv
  unfold ecc_field.element.Fe.from_canonical
  apply spec_mono (_root_.ecc_field.fe_from_canonical_spec inst.toEccField m hm hv value)
  rintro r ⟨hc, hlt, hr⟩
  refine ⟨hc, hq ▸ hlt, ?_⟩
  rw [reprQ_iff m hq]
  by_cases h : _root_.ecc_field.val value < q
  · have h' : _root_.ecc_field.val value < _root_.ecc_field.val m.p := hq ▸ h
    rw [ite_eq_left h, castQ_ofNat m hq]
    rwa [ite_eq_left h'] at hr
  · have h' : ¬_root_.ecc_field.val value < _root_.ecc_field.val m.p := hq ▸ h
    rw [ite_eq_right h, castQ_zero m hq]
    rwa [ite_eq_right h'] at hr

include hm hv hq in
theorem write_be_bytes_q (x : _root_.ecc_field.element.Fe F 4#usize) (a : Fp q) (hx : ReprQ q x a)
    (out : Slice Std.U8) (hlen : out.val.length = 32) :
    ecc_field.element.Fe.write_be_bytes inst x out
      ⦃ s => _root_.ecc_field.toBytes s = integerToOctets a.val 32 ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx
  unfold ecc_field.element.Fe.write_be_bytes
  apply spec_mono (_root_.ecc_field.fe_write_be_bytes_spec inst.toEccField m hm hv x _ hx out hlen)
  intro t ht
  rwa [castQ_val m hq] at ht

include hm hv hq in
theorem from_be_bytes_q (bytes : Slice Std.U8) (hlen : bytes.val.length = 32) :
    ecc_field.element.Fe.from_be_bytes inst bytes ⦃ r => _root_.ecc_field.IsMask r.2 ∧
      match Fp.ofOctets? (p := q) (_root_.ecc_field.toBytes bytes) with
      | some e => r.2.val ≠ 0 ∧ ReprQ q r.1 e
      | none => r.2.val = 0 ⦄ := by
  have := neZero_of_valid m hv
  unfold ecc_field.element.Fe.from_be_bytes
  apply spec_mono (_root_.ecc_field.fe_from_be_bytes_ofOctets inst.toEccField m hm hv bytes hlen)
  rintro r ⟨hc, hr⟩
  refine ⟨hc, ?_⟩
  rw [ofOctets_castQ m hq] at hr
  cases h : Fp.ofOctets? (p := q) (_root_.ecc_field.toBytes bytes) with
  | none => rw [h] at hr; exact hr
  | some e =>
    rw [h] at hr
    exact ⟨hr.1, (reprQ_iff m hq r.1 e).mpr hr.2⟩

include hm hv hq in
theorem invert_q (hprime : q.Prime) (hq2 : 2 < q) (x : _root_.ecc_field.element.Fe F 4#usize)
    (a : Fp q) (hx : ReprQ q x a) :
    ecc_field.element.Fe.invert inst x ⦃ z => ReprQ q z (Fp.inv a) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx
  unfold ecc_field.element.Fe.invert
  apply spec_mono (_root_.ecc_field.fe_invert_spec inst.toEccField m hm hv (hq ▸ hprime) x _ hx)
  intro z hz
  rw [reprQ_iff m hq]
  convert hz using 1
  apply _root_.ecc_field.fp_ext
  rw [castQ_val m hq, _root_.ecc_field.fp_inv_val hprime (by omega),
    _root_.ecc_field.fp_inv_val (hq ▸ hprime) (by omega), castQ_val m hq, hq]

include hm hv hq in
theorem zero_q : ecc_field.element.Fe.ZERO inst ⦃ x => ReprQ q x 0 ⦄ := by
  have := neZero_of_valid m hv
  show _root_.ecc_field.element.Fe.ZERO inst.toEccField ⦃ x => ReprQ q x 0 ⦄
  rw [_root_.ecc_field.zero_eq, spec_ok, reprQ_iff m hq, castQ_zero m hq]
  exact _root_.ecc_field.zero_repr m

end Transfer

/-! ## The modulus -/

theorem val_N : _root_.ecc_field.val field.N = Secp256k1.n := by
  unfold field.N; decide +kernel

/-- `ScalarField::MODULUS` is a valid modulus of value `n`. -/
theorem scalar_modulus : ∃ m, field.ScalarField.Insts.Ecc_fieldElementFieldParams4.MODULUS = ok m ∧
    _root_.ecc_field.Valid m ∧ _root_.ecc_field.val m.p = Secp256k1.n := by
  have h := _root_.ecc_field.new_spec field.N (by decide) (by decide)
    (by rw [val_N]; decide) (by rw [val_N]; decide) (by rw [val_N]; decide)
  obtain ⟨m, hm, hp, hv⟩ := eq_ok_of_spec h
  refine ⟨m, ?_, hv, by rw [hp, val_N]⟩
  unfold field.ScalarField.Insts.Ecc_fieldElementFieldParams4.MODULUS
  exact hm

/-- A scalar standing for `e ∈ F_n`. -/
abbrev ReprS (x : _root_.ecc_field.element.Fe field.ScalarField 4#usize) (e : Secp256k1.Fn) : Prop :=
  ReprQ Secp256k1.n x e

end ecc_k256
