/-
P-384's base field `F_p` and scalar field `F_n` (`src/field.rs`) against the specification's
`Fp P384.p` and `Fp P384.n`.

`EccField.Proofs` proves the shared Montgomery field for any valid modulus, with an element's
value in `Fp (val m.p)`. Here each `MODULUS` evaluates to a valid modulus whose value is `p` or
`n`, so an element stands for a value of the specification's own field (`ReprQ`), and every
operation the crate calls is the specification's operation on it. The two addition chains of
`field.rs` are proved by their exponents: `invert` raises to `p - 2`, which is the
specification's inverse because `p` is prime (`p_prime`), and `sqrt` raises to `(p + 1)/4` and
compares the square with its input, as the specification's `Fp.sqrt?` does.
-/
import EccP384.Funs
import EccP384.Proofs.Primes
import EccField.Proofs.Bytes

open Aeneas Aeneas.Std Result WP
open Ecc.Spec

namespace ecc_p384

/-- A computation that meets a postcondition returns normally: a `Result` is a value, a failure
or divergence, and only a value meets one. -/
theorem eq_ok_of_spec {α : Type} {m : Result α} {post : α → Prop} (h : m ⦃ v => post v ⦄) :
    ∃ v, m = ok v ∧ post v := by
  cases m with
  | ret v => exact ⟨v, rfl, (spec_ok v).mp h⟩
  | vis i k => exact ((spec_vis i k).mp h).elim
  | div => exact (spec_div.mp h).elim

/-- The element `x` stands for `e` of the specification's `F_q`: its limbs hold `e R mod q`. -/
def ReprQ {F : Type} (q : Nat) (x : _root_.ecc_field.element.Fe F 6#usize) (e : Fp q) : Prop :=
  _root_.ecc_field.val x.limbs = e.val * _root_.ecc_field.R 6#usize % q

/-! ## From a valid modulus of value `q` to `Fp q` -/

section Transfer

variable {F : Type} (inst : ecc_field.element.FieldParams F 6#usize)
  (m : _root_.ecc_field.modulus.Modulus 6#usize) (hm : inst.MODULUS = ok m)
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
theorem reprQ_iff (x : _root_.ecc_field.element.Fe F 6#usize) (e : Fp q) :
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
theorem add_q (x y : _root_.ecc_field.element.Fe F 6#usize) (a b : Fp q) (hx : ReprQ q x a)
    (hy : ReprQ q y b) : ecc_field.element.Fe.add inst x y ⦃ z => ReprQ q z (a + b) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx hy
  unfold ecc_field.element.Fe.add
  apply spec_mono (_root_.ecc_field.fe_add_spec inst.toEccField m hm hv x y _ _ hx hy)
  intro z hz
  rwa [reprQ_iff m hq, castQ_add m hq]

include hm hv hq in
theorem double_q (x : _root_.ecc_field.element.Fe F 6#usize) (a : Fp q) (hx : ReprQ q x a) :
    ecc_field.element.Fe.double inst x ⦃ z => ReprQ q z (a + a) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx
  unfold ecc_field.element.Fe.double
  apply spec_mono (_root_.ecc_field.fe_double_spec inst.toEccField m hm hv x _ hx)
  intro z hz
  rwa [reprQ_iff m hq, castQ_add m hq]

include hm hv hq in
theorem sub_q (x y : _root_.ecc_field.element.Fe F 6#usize) (a b : Fp q) (hx : ReprQ q x a)
    (hy : ReprQ q y b) : ecc_field.element.Fe.sub inst x y ⦃ z => ReprQ q z (a - b) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx hy
  unfold ecc_field.element.Fe.sub
  apply spec_mono (_root_.ecc_field.fe_sub_spec inst.toEccField m hm hv x y _ _ hx hy)
  intro z hz
  rwa [reprQ_iff m hq, castQ_sub m hq]

include hm hv hq in
theorem neg_q (x : _root_.ecc_field.element.Fe F 6#usize) (a : Fp q) (hx : ReprQ q x a) :
    ecc_field.element.Fe.neg inst x ⦃ z => ReprQ q z (-a) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx
  unfold ecc_field.element.Fe.neg
  apply spec_mono (_root_.ecc_field.fe_neg_spec inst.toEccField m hm hv x _ hx)
  intro z hz
  rwa [reprQ_iff m hq, castQ_neg m hq]

include hm hv hq in
theorem mul_q (x y : _root_.ecc_field.element.Fe F 6#usize) (a b : Fp q) (hx : ReprQ q x a)
    (hy : ReprQ q y b) : ecc_field.element.Fe.mul inst x y ⦃ z => ReprQ q z (a * b) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx hy
  unfold ecc_field.element.Fe.mul
  apply spec_mono (_root_.ecc_field.fe_mul_spec inst.toEccField m hm hv x y _ _ hx hy)
  intro z hz
  rwa [reprQ_iff m hq, castQ_mul m hq]

include hm hv hq in
theorem square_q (x : _root_.ecc_field.element.Fe F 6#usize) (a : Fp q) (hx : ReprQ q x a) :
    ecc_field.element.Fe.square inst x ⦃ z => ReprQ q z (a * a) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx
  unfold ecc_field.element.Fe.square
  apply spec_mono (_root_.ecc_field.fe_square_spec inst.toEccField m hm hv x _ hx)
  intro z hz
  rwa [reprQ_iff m hq, castQ_mul m hq]

include hm hv hq in
theorem select_q (x y : _root_.ecc_field.element.Fe F 6#usize) (a b : Fp q) (hx : ReprQ q x a)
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
theorem is_zero_q (x : _root_.ecc_field.element.Fe F 6#usize) (a : Fp q) (hx : ReprQ q x a) :
    ecc_field.element.Fe.is_zero inst x ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a = 0) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx
  unfold ecc_field.element.Fe.is_zero
  apply spec_mono (_root_.ecc_field.fe_is_zero_spec inst.toEccField m hv x _ hx)
  rintro c ⟨hc, hz⟩
  refine ⟨hc, ?_⟩
  rw [hz, ← castQ_zero m hq, castQ_eq_iff m hq]

include hm hv hq in
theorem ct_eq_q (x y : _root_.ecc_field.element.Fe F 6#usize) (a b : Fp q) (hx : ReprQ q x a)
    (hy : ReprQ q y b) :
    ecc_field.element.Fe.ct_eq inst x y ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a = b) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx hy
  unfold ecc_field.element.Fe.ct_eq
  apply spec_mono (_root_.ecc_field.fe_ct_eq_spec inst.toEccField m hv x y _ _ hx hy)
  rintro c ⟨hc, hz⟩
  exact ⟨hc, by rw [hz, castQ_eq_iff m hq]⟩

include hm hv hq in
theorem eq_vartime_q (x y : _root_.ecc_field.element.Fe F 6#usize) (a b : Fp q) (hx : ReprQ q x a)
    (hy : ReprQ q y b) :
    ecc_field.element.Fe.eq_vartime inst x y ⦃ r => (r = true ↔ a = b) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx hy
  unfold ecc_field.element.Fe.eq_vartime
  apply spec_mono (_root_.ecc_field.fe_eq_vartime_spec inst.toEccField m hv x y _ _ hx hy)
  intro r hr
  rw [hr, castQ_eq_iff m hq]

include hm hv hq in
theorem is_odd_q (x : _root_.ecc_field.element.Fe F 6#usize) (a : Fp q) (hx : ReprQ q x a) :
    ecc_field.element.Fe.is_odd inst x
      ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a.val % 2 = 1) ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx
  unfold ecc_field.element.Fe.is_odd
  apply spec_mono (_root_.ecc_field.fe_is_odd_spec inst.toEccField m hm hv x _ hx)
  intro c hc
  rwa [castQ_val m hq] at hc

include hm hv hq in
theorem to_canonical_q (x : _root_.ecc_field.element.Fe F 6#usize) (a : Fp q) (hx : ReprQ q x a) :
    ecc_field.element.Fe.to_canonical inst x ⦃ v => _root_.ecc_field.val v = a.val ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx
  unfold ecc_field.element.Fe.to_canonical
  apply spec_mono (_root_.ecc_field.fe_to_canonical_spec inst.toEccField m hm hv x _ hx)
  intro v hv'
  rwa [castQ_val m hq] at hv'

include hm hv hq in
theorem from_canonical_const_q (value : Array Std.U64 6#usize)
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
theorem from_canonical_q (value : Array Std.U64 6#usize) :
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
theorem write_be_bytes_q (x : _root_.ecc_field.element.Fe F 6#usize) (a : Fp q) (hx : ReprQ q x a)
    (out : Slice Std.U8) (hlen : out.val.length = 48) :
    ecc_field.element.Fe.write_be_bytes inst x out
      ⦃ s => _root_.ecc_field.toBytes s = integerToOctets a.val 48 ⦄ := by
  have := neZero_of_valid m hv
  rw [reprQ_iff m hq] at hx
  unfold ecc_field.element.Fe.write_be_bytes
  apply spec_mono (_root_.ecc_field.fe_write_be_bytes_spec inst.toEccField m hm hv x _ hx out hlen)
  intro t ht
  rwa [castQ_val m hq] at ht

include hm hv hq in
theorem from_be_bytes_q (bytes : Slice Std.U8) (hlen : bytes.val.length = 48) :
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
theorem invert_q (hprime : q.Prime) (hq2 : 2 < q) (x : _root_.ecc_field.element.Fe F 6#usize)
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

include hm hv hq in
theorem one_q : ecc_field.element.Fe.ONE inst ⦃ x => ReprQ q x 1 ⦄ := by
  have := neZero_of_valid m hv
  show _root_.ecc_field.element.Fe.ONE inst.toEccField ⦃ x => ReprQ q x 1 ⦄
  rw [_root_.ecc_field.one_eq inst.toEccField m hm, spec_ok, reprQ_iff m hq]
  have h1 : castQ m (1 : Fp q) = 1 := castQ_ofNat m hq 1
  rw [h1]
  exact _root_.ecc_field.one_repr m hv

end Transfer

/-! ## The two moduli -/

theorem val_P : _root_.ecc_field.val field.P = P384.p := by
  unfold field.P; decide +kernel

theorem val_N : _root_.ecc_field.val field.N = P384.n := by
  unfold field.N; decide +kernel

/-- `BaseField::MODULUS` is a valid modulus of value `p`. -/
theorem base_modulus : ∃ m, field.BaseField.Insts.Ecc_fieldElementFieldParams6.MODULUS = ok m ∧
    _root_.ecc_field.Valid m ∧ _root_.ecc_field.val m.p = P384.p := by
  have h := _root_.ecc_field.new_spec field.P (by decide) (by decide)
    (by rw [val_P]; decide) (by rw [val_P]; decide) (by rw [val_P]; decide)
  obtain ⟨m, hm, hp, hv⟩ := eq_ok_of_spec h
  refine ⟨m, ?_, hv, by rw [hp, val_P]⟩
  unfold field.BaseField.Insts.Ecc_fieldElementFieldParams6.MODULUS
  exact hm

/-- `ScalarField::MODULUS` is a valid modulus of value `n`. -/
theorem scalar_modulus : ∃ m, field.ScalarField.Insts.Ecc_fieldElementFieldParams6.MODULUS = ok m ∧
    _root_.ecc_field.Valid m ∧ _root_.ecc_field.val m.p = P384.n := by
  have h := _root_.ecc_field.new_spec field.N (by decide) (by decide)
    (by rw [val_N]; decide) (by rw [val_N]; decide) (by rw [val_N]; decide)
  obtain ⟨m, hm, hp, hv⟩ := eq_ok_of_spec h
  refine ⟨m, ?_, hv, by rw [hp, val_N]⟩
  unfold field.ScalarField.Insts.Ecc_fieldElementFieldParams6.MODULUS
  exact hm

/-- A base-field element standing for `e ∈ F_p`. -/
abbrev ReprB (x : _root_.ecc_field.element.Fe field.BaseField 6#usize) (e : P384.Fp) : Prop :=
  ReprQ P384.p x e

/-- A scalar standing for `e ∈ F_n`. -/
abbrev ReprS (x : _root_.ecc_field.element.Fe field.ScalarField 6#usize) (e : P384.Fn) : Prop :=
  ReprQ P384.n x e

/-! ## `field.rs`'s multiplication, squaring and addition chains -/

theorem mul_spec (x y : _root_.ecc_field.element.Fe field.BaseField 6#usize) (a b : P384.Fp)
    (hx : ReprB x a) (hy : ReprB y b) : field.mul x y ⦃ z => ReprB z (a * b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact mul_q _ m hm hv hp x y a b hx hy

theorem square_spec (x : _root_.ecc_field.element.Fe field.BaseField 6#usize) (a : P384.Fp)
    (hx : ReprB x a) : field.square x ⦃ z => ReprB z (a * a) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact square_q _ m hm hv hp x a hx

theorem fp_pow_mul_pow (a : P384.Fp) (e f : Nat) :
    Fp.pow a e * Fp.pow a f = Fp.pow a (e + f) := by
  apply _root_.ecc_field.fp_ext
  rw [_root_.ecc_field.fp_mul_val, _root_.ecc_field.fp_pow_val, _root_.ecc_field.fp_pow_val,
    _root_.ecc_field.fp_pow_val, ← Nat.mul_mod, pow_add]

theorem fp_pow_one (a : P384.Fp) : Fp.pow a 1 = a := by
  apply _root_.ecc_field.fp_ext
  rw [_root_.ecc_field.fp_pow_val, pow_one, Nat.mod_eq_of_lt a.isLt]

/-- `squarings a count` is `a^(2^count)`: on a power `a^e`, `a^(e 2^count)`. -/
theorem squarings_spec (x : _root_.ecc_field.element.Fe field.BaseField 6#usize) (a : P384.Fp)
    (e : Nat) (hx : ReprB x (Fp.pow a e)) (count : Std.Usize) :
    field.squarings x count ⦃ z => ReprB z (Fp.pow a (e * 2 ^ count.val)) ⦄ := by
  unfold field.squarings field.squarings_loop
  apply loop.spec_decr_nat
    (fun (y : _root_.ecc_field.element.Fe field.BaseField 6#usize × Std.Usize) =>
      count.val - y.2.val)
    (fun y => y.2.val ≤ count.val ∧ ReprB y.1 (Fp.pow a (e * 2 ^ y.2.val)))
  · rintro ⟨y, done⟩ ⟨hd, hy⟩
    simp only at hd hy ⊢
    unfold field.squarings_loop.body
    split
    · step with square_spec y _ hy as ⟨z, hz⟩
      step as ⟨d, hdv⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [fp_pow_mul_pow] at hz
      rw [hdv, pow_succ, ← Nat.mul_assoc, Nat.mul_two]
      exact hz
    · have : done.val = count.val := by scalar_tac
      rw [spec_ok, ← this]
      exact hy
  · refine ⟨by scalar_tac, ?_⟩
    simpa using hx

/-- `a^(2^k - 1)`, the run of `k` ones. -/
def ones (a : P384.Fp) (k : Nat) : P384.Fp := Fp.pow a (2 ^ k - 1)

theorem ones_one (a : P384.Fp) : ones a 1 = a := fp_pow_one a

/-- A run of `i` ones shifted by `j` squarings and multiplied by a run of `j` is a run of
`i + j`. -/
theorem run_mul (a : P384.Fp) (i j : Nat) :
    Fp.pow a ((2 ^ i - 1) * 2 ^ j) * ones a j = ones a (i + j) := by
  unfold ones
  rw [fp_pow_mul_pow]
  congr 1
  rw [pow_add]
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have h3 : 2 ^ j ≤ 2 ^ i * 2 ^ j := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.sub_mul, one_mul]
  omega

/-- One step of the chains: `j` squarings of a run of `i` ones, then a multiplication by a run
of `j`, gives a run of `i + j`. -/
theorem run_bind {β : Type} (x y : _root_.ecc_field.element.Fe field.BaseField 6#usize)
    (a : P384.Fp) (i j : Nat) (hx : ReprB x (ones a i)) (hy : ReprB y (ones a j))
    (count : Std.Usize) (hc : count.val = j)
    (k : _root_.ecc_field.element.Fe field.BaseField 6#usize → Result β) (post : β → Prop)
    (hk : ∀ z, ReprB z (ones a (i + j)) → k z ⦃ post ⦄) :
    (do let s ← field.squarings x count; let z ← field.mul s y; k z) ⦃ post ⦄ := by
  apply spec_bind (squarings_spec x a _ hx count)
  intro s hs
  apply spec_bind (mul_spec s y _ _ hs hy)
  intro z hz
  rw [hc, run_mul] at hz
  exact hk z hz

/-- `ones a` computes the runs the chains use: `a^(2^k - 1)` for `k` in 1, 30, 32 and 255. -/
theorem ones_spec (x : _root_.ecc_field.element.Fe field.BaseField 6#usize) (a : P384.Fp)
    (hx : ReprB x a) :
    field.ones x ⦃ r => ReprB r.x1 (ones a 1) ∧ ReprB r.x30 (ones a 30) ∧
      ReprB r.x32 (ones a 32) ∧ ReprB r.x255 (ones a 255) ⦄ := by
  have h1 : ReprB x (ones a 1) := by rw [ones_one]; exact hx
  unfold field.ones
  apply run_bind x x a 1 1 h1 h1 1#usize rfl; intro x2 h2
  apply run_bind x2 x a 2 1 h2 h1 1#usize rfl; intro x3 h3
  apply run_bind x3 x3 a 3 3 h3 h3 3#usize rfl; intro x6 h6
  apply run_bind x6 x6 a 6 6 h6 h6 6#usize rfl; intro x12 h12
  apply run_bind x12 x3 a 12 3 h12 h3 3#usize rfl; intro x15 h15
  apply run_bind x15 x15 a 15 15 h15 h15 15#usize rfl; intro x30 h30
  apply run_bind x30 x2 a 30 2 h30 h2 2#usize rfl; intro x32 h32
  apply run_bind x30 x30 a 30 30 h30 h30 30#usize rfl; intro x60 h60
  apply run_bind x60 x60 a 60 60 h60 h60 60#usize rfl; intro x120 h120
  apply run_bind x120 x120 a 120 120 h120 h120 120#usize rfl; intro x240 h240
  apply run_bind x240 x15 a 240 15 h240 h15 15#usize rfl; intro x255 h255
  rw [spec_ok]
  exact ⟨h1, h30, h32, h255⟩

theorem pow_shift_mul (a : P384.Fp) (e j f : Nat) :
    Fp.pow a (e * 2 ^ j) * Fp.pow a f = Fp.pow a (e * 2 ^ j + f) := fp_pow_mul_pow a _ _

/-- `invert a` is the specification's inverse `a^-1`, and zero for zero. -/
theorem invert_spec (x : _root_.ecc_field.element.Fe field.BaseField 6#usize) (a : P384.Fp)
    (hx : ReprB x a) : field.invert x ⦃ z => ReprB z (Fp.inv a) ⦄ := by
  unfold field.invert
  apply spec_bind (ones_spec x a hx)
  rintro runs ⟨h1, h30, h32, h255⟩
  unfold ones at h1 h30 h32 h255
  apply spec_bind (squarings_spec runs.x255 a _ h255 33#usize); intro s1 hs1
  apply spec_bind (mul_spec s1 runs.x32 _ _ hs1 h32); intro t ht
  rw [pow_shift_mul] at ht
  apply spec_bind (squarings_spec t a _ ht 94#usize); intro s2 hs2
  apply spec_bind (mul_spec s2 runs.x30 _ _ hs2 h30); intro t1 ht1
  rw [pow_shift_mul] at ht1
  apply spec_bind (squarings_spec t1 a _ ht1 2#usize); intro s3 hs3
  apply spec_mono (mul_spec s3 runs.x1 _ _ hs3 h1); intro z hz
  rw [pow_shift_mul] at hz
  convert hz using 2
  apply _root_.ecc_field.fp_ext
  rw [_root_.ecc_field.fp_pow_val,
    _root_.ecc_field.fp_inv_val EccP384.Primes.p_prime (by decide)]
  congr 1

/-- `Fe::invert`, by safegcd, is the specification's inverse in the base field too: the affine
conversions use it, and `invert`, the addition chain, runs only for the compile-time table. -/
theorem fe_invert_spec (x : _root_.ecc_field.element.Fe field.BaseField 6#usize) (a : P384.Fp)
    (hx : ReprB x a) :
    ecc_field.element.Fe.invert field.BaseField.Insts.Ecc_fieldElementFieldParams6 x
      ⦃ z => ReprB z (Fp.inv a) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact invert_q _ m hm hv hp EccP384.Primes.p_prime (by decide) x a hx

/-- `sqrt a` is `a^((p + 1)/4)` and whether its square is `a`: the specification's candidate
root and its check (`Fp.sqrt?`). -/
theorem sqrt_spec (x : _root_.ecc_field.element.Fe field.BaseField 6#usize) (a : P384.Fp)
    (hx : ReprB x a) :
    field.sqrt x ⦃ r => ReprB r.1 (Fp.pow a ((P384.p + 1) / 4)) ∧ _root_.ecc_field.IsMask r.2 ∧
      (r.2.val ≠ 0 ↔ Fp.pow a ((P384.p + 1) / 4) * Fp.pow a ((P384.p + 1) / 4) = a) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  unfold field.sqrt
  apply spec_bind (ones_spec x a hx)
  rintro runs ⟨h1, h30, h32, h255⟩
  unfold ones at h1 h30 h32 h255
  apply spec_bind (squarings_spec runs.x255 a _ h255 33#usize); intro s1 hs1
  apply spec_bind (mul_spec s1 runs.x32 _ _ hs1 h32); intro t ht
  rw [pow_shift_mul] at ht
  apply spec_bind (squarings_spec t a _ ht 64#usize); intro s2 hs2
  apply spec_bind (mul_spec s2 runs.x1 _ _ hs2 h1); intro t1 ht1
  rw [pow_shift_mul] at ht1
  apply spec_bind (squarings_spec t1 a _ ht1 30#usize); intro root hroot
  have he : Fp.pow a ((((2 ^ 255 - 1) * 2 ^ (33#usize : Std.Usize).val + (2 ^ 32 - 1)) *
      2 ^ (64#usize : Std.Usize).val + (2 ^ 1 - 1)) * 2 ^ (30#usize : Std.Usize).val) =
      Fp.pow a ((P384.p + 1) / 4) := by
    congr 1
  rw [he] at hroot
  apply spec_bind (square_spec root _ hroot); intro sq hsq
  apply spec_bind (ct_eq_q _ m hm hv hp sq x _ a hsq hx)
  rintro c ⟨hc, hceq⟩
  rw [spec_ok]
  exact ⟨hroot, hc, hceq⟩

end ecc_p384
