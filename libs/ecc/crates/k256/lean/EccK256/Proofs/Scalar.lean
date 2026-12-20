/-
`src/field.rs`'s integers modulo `n` and the scalar field's operations against the
specification's `Fp Secp256k1.n`.

`limbs_of` reads the integer of 32 octets, `sub_limbs` and `reduce_once` subtract `n` once, which
reduces every value below `2n`, and `scalar_reduced` is the scalar of 32 octets modulo `n`. The
loop of `reduce_once` is ecc-field's `select`, written again for four limbs, so its loop theorem
applies.
-/
import EccK256.Proofs.ScalarField
import EccEcdsa.Proofs.Digest
import EccField.Proofs.Bytes

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Curve

namespace ecc_k256

/-- An element of the scalar field in the extracted code. -/
abbrev FeS := _root_.ecc_field.element.Fe field.ScalarField 4#usize

/-! ## The scalar field's operations, with the modulus fixed -/

theorem addS (x y : FeS) (a b : Secp256k1.Fn) (hx : ReprS x a) (hy : ReprS y b) :
    ecc_field.element.Fe.add field.ScalarField.Insts.Ecc_fieldElementFieldParams4 x y
      ⦃ z => ReprS z (a + b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact add_q _ m hm hv hp x y a b hx hy

theorem mulS (x y : FeS) (a b : Secp256k1.Fn) (hx : ReprS x a) (hy : ReprS y b) :
    ecc_field.element.Fe.mul field.ScalarField.Insts.Ecc_fieldElementFieldParams4 x y
      ⦃ z => ReprS z (a * b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact mul_q _ m hm hv hp x y a b hx hy

theorem invertS (x : FeS) (a : Secp256k1.Fn) (hx : ReprS x a) :
    ecc_field.element.Fe.invert field.ScalarField.Insts.Ecc_fieldElementFieldParams4 x
      ⦃ z => ReprS z (Fp.inv a) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact invert_q _ m hm hv hp EccK256.Primes.n_prime (by decide) x a hx

theorem is_zeroS (x : FeS) (a : Secp256k1.Fn) (hx : ReprS x a) :
    ecc_field.element.Fe.is_zero field.ScalarField.Insts.Ecc_fieldElementFieldParams4 x
      ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a = 0) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact is_zero_q _ m hm hv hp x a hx

theorem ct_eqS (x y : FeS) (a b : Secp256k1.Fn) (hx : ReprS x a) (hy : ReprS y b) :
    ecc_field.element.Fe.ct_eq field.ScalarField.Insts.Ecc_fieldElementFieldParams4 x y
      ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a = b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact ct_eq_q _ m hm hv hp x y a b hx hy

theorem selectS (x y : FeS) (a b : Secp256k1.Fn) (hx : ReprS x a) (hy : ReprS y b)
    (c : _root_.ct_choice.choice.Choice) (hc : _root_.ecc_field.IsMask c) :
    ecc_field.element.Fe.select field.ScalarField.Insts.Ecc_fieldElementFieldParams4 x y c
      ⦃ z => ReprS z (if c.val = 0 then a else b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact select_q _ m hm hv hp x y a b hx hy c hc

theorem zeroS : ecc_field.element.Fe.ZERO field.ScalarField.Insts.Ecc_fieldElementFieldParams4
    ⦃ x => ReprS x 0 ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact zero_q _ m hm hv hp


theorem wipeS {y : FeS} :
    ecc_field.wipe.Fe.wipe field.ScalarField.Insts.Ecc_fieldElementFieldParams4 y
      ⦃ x => ReprS x 0 ⦄ := by
  unfold ecc_field.wipe.Fe.wipe
  exact zeroS

theorem mapM_const {T : Type} (d : T) (l : List T) :
    l.mapM (fun _ => (ok d : Result T)) = ok (List.replicate l.length d) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.mapM_cons, ih]
    simp only [bind_tc_ok, pure_tc_eq, List.length_cons, List.replicate_succ]

/-- A wipe of an array of octets returns. -/
theorem bytes_wipe_spec {N : Std.Usize} (a : Array Std.U8 N) :
    Array.Insts.Ct_wipeWipeWipe.wipe (ct_wipe.wipe.Wipe.Blanket U8.Insts.Ct_wipeWipePlain) a
      ⦃ _ => True ⦄ := by
  have hd : U8.Insts.Ct_wipeWipePlain.coredefaultDefaultInst.default = ok 0#u8 := rfl
  unfold Array.Insts.Ct_wipeWipeWipe.wipe ct_wipe.wipe.Wipe.Blanket
    ct_wipe.wipe.Wipe.Blanket.wipe
  simp only [hd, mapM_const, bind_ok, List.length_replicate]
  rw [dif_pos (by simp), WP.spec_ok]; trivial
theorem subS (x y : FeS) (a b : Secp256k1.Fn) (hx : ReprS x a) (hy : ReprS y b) :
    ecc_field.element.Fe.sub field.ScalarField.Insts.Ecc_fieldElementFieldParams4 x y
      ⦃ z => ReprS z (a - b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact sub_q _ m hm hv hp x y a b hx hy

theorem negS (x : FeS) (a : Secp256k1.Fn) (hx : ReprS x a) :
    ecc_field.element.Fe.neg field.ScalarField.Insts.Ecc_fieldElementFieldParams4 x
      ⦃ z => ReprS z (-a) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact neg_q _ m hm hv hp x a hx

theorem to_canonicalS (x : FeS) (a : Secp256k1.Fn) (hx : ReprS x a) :
    ecc_field.element.Fe.to_canonical field.ScalarField.Insts.Ecc_fieldElementFieldParams4 x
      ⦃ v => _root_.ecc_field.val v = a.val ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact to_canonical_q _ m hm hv hp x a hx

theorem fromConstS (value : Array Std.U64 4#usize)
    (hval : _root_.ecc_field.val value < Secp256k1.n) :
    ecc_field.element.Fe.from_canonical_const
      field.ScalarField.Insts.Ecc_fieldElementFieldParams4 value
      ⦃ x => ReprS x (Fp.ofNat (_root_.ecc_field.val value)) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact from_canonical_const_q _ m hm hv hp value hval

theorem write_be_bytesS (x : FeS) (a : Secp256k1.Fn) (hx : ReprS x a) (out : Slice Std.U8)
    (hlen : out.val.length = 32) :
    ecc_field.element.Fe.write_be_bytes field.ScalarField.Insts.Ecc_fieldElementFieldParams4 x out
      ⦃ s => _root_.ecc_field.toBytes s = integerToOctets a.val 32 ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact write_be_bytes_q _ m hm hv hp x a hx out hlen

/-- `from_canonical` on the scalar field: the mask says whether the value is below `n`. -/
theorem from_canonicalS (value : Array Std.U64 4#usize) :
    ecc_field.element.Fe.from_canonical field.ScalarField.Insts.Ecc_fieldElementFieldParams4 value
      ⦃ r => _root_.ecc_field.IsMask r.2 ∧ (r.2.val ≠ 0 ↔ _root_.ecc_field.val value < Secp256k1.n) ∧
        ReprS r.1 (if _root_.ecc_field.val value < Secp256k1.n
          then Fp.ofNat (_root_.ecc_field.val value) else 0) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact from_canonical_q _ m hm hv hp value

/-- `from_be_bytes` for a field of modulus `q`: the integer of 32 octets and whether it is below
`q`; at or above `q` the element is zero. -/
theorem from_be_bytes_z {F : Type} (inst : ecc_field.element.FieldParams F 4#usize)
    (m : _root_.ecc_field.modulus.Modulus 4#usize) (hm : inst.MODULUS = ok m)
    (hv : _root_.ecc_field.Valid m) {q : Nat} [NeZero q] (hq : _root_.ecc_field.val m.p = q)
    (bytes : Slice Std.U8) (hlen : bytes.val.length = 32) :
    ecc_field.element.Fe.from_be_bytes inst bytes ⦃ r => _root_.ecc_field.IsMask r.2 ∧
      (r.2.val ≠ 0 ↔ octetsToInteger (_root_.ecc_field.toBytes bytes) < q) ∧
      ReprQ q r.1 (if octetsToInteger (_root_.ecc_field.toBytes bytes) < q
        then Fp.ofNat (octetsToInteger (_root_.ecc_field.toBytes bytes)) else 0) ⦄ := by
  have := neZero_of_valid m hv
  unfold ecc_field.element.Fe.from_be_bytes
  apply spec_mono (_root_.ecc_field.fe_from_be_bytes_spec inst.toEccField m hm hv bytes hlen)
  rintro r ⟨hc, hiff, hr⟩
  rw [hq] at hiff
  refine ⟨hc, hiff, ?_⟩
  rw [reprQ_iff m hq]
  by_cases h : octetsToInteger (_root_.ecc_field.toBytes bytes) < q
  · have h' : octetsToInteger (_root_.ecc_field.toBytes bytes) < _root_.ecc_field.val m.p := hq ▸ h
    rw [ite_eq_left h, castQ_ofNat m hq]
    rwa [ite_eq_left h'] at hr
  · have h' : ¬octetsToInteger (_root_.ecc_field.toBytes bytes) < _root_.ecc_field.val m.p :=
      hq ▸ h
    rw [ite_eq_right h, castQ_zero m hq]
    rwa [ite_eq_right h'] at hr

theorem from_be_bytesS (bytes : Slice Std.U8) (hlen : bytes.val.length = 32) :
    ecc_field.element.Fe.from_be_bytes field.ScalarField.Insts.Ecc_fieldElementFieldParams4 bytes
      ⦃ r => _root_.ecc_field.IsMask r.2 ∧
        (r.2.val ≠ 0 ↔ octetsToInteger (_root_.ecc_field.toBytes bytes) < Secp256k1.n) ∧
        ReprS r.1 (if octetsToInteger (_root_.ecc_field.toBytes bytes) < Secp256k1.n
          then Fp.ofNat (octetsToInteger (_root_.ecc_field.toBytes bytes)) else 0) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact from_be_bytes_z _ m hm hv hp bytes hlen

/-! ## Octets and limbs -/

/-- An octet array as the specification's octet string. -/
def octs {N : Std.Usize} (a : Array Std.U8 N) : Bytes := a.val.map fun b => UInt8.ofNat b.val

theorem toBytes_to_slice {N : Std.Usize} (a : Array Std.U8 N) :
    _root_.ecc_field.toBytes (Array.to_slice a) = octs a := by
  simp [_root_.ecc_field.toBytes, octs, Array.to_slice]

theorem limbs_eq : field.LIMBS = 4#usize := by unfold field.LIMBS; rfl

theorem field_bytes_eq : field.FIELD_BYTES = 32#usize := by unfold field.FIELD_BYTES; rfl

/-- `limbs_of` is SEC 1's integer of 32 octets. -/
theorem limbs_of_spec (bytes : Array Std.U8 32#usize) :
    field.limbs_of bytes ⦃ v => _root_.ecc_field.val v = octetsToInteger (octs bytes) ⦄ := by
  unfold field.limbs_of
  simp only [lift, bind_ok]
  rw [← toBytes_to_slice]
  exact _root_.ecc_field.limbs_from_be_bytes_spec (N := 4#usize) (Array.to_slice bytes)
    (by simp [Array.to_slice])

/-- `sub_limbs`: the difference over four limbs and the borrow out. -/
theorem sub_limbs_spec (a b : Array Std.U64 4#usize) :
    field.sub_limbs a b ⦃ r => r.2.val ≤ 1 ∧ _root_.ecc_field.val r.1 + _root_.ecc_field.val b =
      _root_.ecc_field.val a + r.2.val * 2^256 ⦄ := by
  unfold field.sub_limbs field.sub_limbs_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 4#usize × Std.U64 × Std.Usize) => 4 - x.2.2.val)
    (fun x => x.2.2.val ≤ 4 ∧ x.2.1.val ≤ 1 ∧
      _root_.ecc_field.limbSum x.1.val x.2.2.val + _root_.ecc_field.limbSum b.val x.2.2.val
        = _root_.ecc_field.limbSum a.val x.2.2.val + x.2.1.val * 2^(64*x.2.2.val))
  · rintro ⟨out, borrow, i⟩ ⟨hi, hc, hinv⟩
    simp only at hi hc hinv ⊢
    unfold field.sub_limbs_loop.body
    rw [limbs_eq]
    split
    · have hlt : i.val < 4 := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨d, b1, hb1⟩
      step as ⟨d1, b2, hb2⟩
      step as ⟨out', hout⟩
      step as ⟨bo, hbo⟩
      step as ⟨i', hi'⟩
      have hw : d1.val + y.val + borrow.val = x.val + 2^64 * bo.val ∧ bo.val ≤ 1 := by
        rw [hbo]
        have hs : U64.size = 2^64 := by simp [U64.size, U64.numBits]
        have hyb : y.val < 2^64 := by scalar_tac
        rw [hs] at hb1 hb2
        split_ifs at hb1 hb2 <;> obtain ⟨h1, rfl⟩ := hb1 <;> obtain ⟨h2, rfl⟩ := hb2 <;>
          norm_num <;> omega
      have hlen : i.val < out.val.length := by simp; omega
      refine ⟨by omega, hw.2, ?_, by omega⟩
      subst hout hx hy
      simp only [Array.set_val_eq, hi', _root_.ecc_field.limbSum_set _ _ _ hlen,
        _root_.ecc_field.limbSum_succ]
      have h2 := congrArg (· * 2^(64*i.val)) hw.1
      rw [_root_.ecc_field.getElem_eq_getD, _root_.ecc_field.getElem_eq_getD] at h2
      simp only [add_mul] at h2
      rw [_root_.ecc_field.pow_succ_limb]
      linarith
    · have : i.val = 4 := by scalar_tac
      rw [WP.spec_ok]
      rw [this] at hinv
      exact ⟨hc, hinv⟩
  · exact ⟨by simp, by simp, by simp [_root_.ecc_field.limbSum_zero]⟩

/-- **`reduce_once` reduces every value below `2 q`.** -/
theorem reduce_once_spec (value modulus : Array Std.U64 4#usize)
    (h2 : _root_.ecc_field.val value < 2 * _root_.ecc_field.val modulus) :
    field.reduce_once value modulus ⦃ r => _root_.ecc_field.val r =
      _root_.ecc_field.val value % _root_.ecc_field.val modulus ⦄ := by
  unfold field.reduce_once
  step with sub_limbs_spec value modulus as ⟨reduced, borrow, hb1, hb⟩
  step with _root_.ecc_field.choice_from_bit_spec borrow hb1 as ⟨c, hc, hci⟩
  unfold _root_.ct_choice.choice.Choice.mask
  simp only [bind_ok]
  have hloop : ∀ (v : Array Std.U64 4#usize) (i : Std.Usize),
      field.reduce_once_loop value reduced c v i =
        _root_.ecc_field.limbs.select_loop reduced value c v i := by
    intro v i
    unfold field.reduce_once_loop _root_.ecc_field.limbs.select_loop
    congr 1
    funext ⟨v, i⟩
    unfold field.reduce_once_loop.body _root_.ecc_field.limbs.select_loop.body
    rw [limbs_eq]
  rw [hloop]
  have h := _root_.ecc_field.select_loop_spec reduced value c hc (Array.repeat 4#usize 0#u64)
    0#usize (by simp) (by simp [_root_.ecc_field.limbSum_zero])
  apply spec_mono h
  intro r hr
  rw [hr]
  have hiff := _root_.ecc_field.borrow_iff value modulus reduced borrow hb1 (by simpa using hb)
  by_cases h0 : c.val = 0
  · have hb0 : borrow.val = 0 := by
      have : ¬ borrow.val = 1 := fun h => (hci.mpr h) h0
      omega
    rw [ite_eq_left h0]
    rw [hb0] at hb
    have hge : ¬ _root_.ecc_field.val value < _root_.ecc_field.val modulus := fun h => by
      have := hiff.mpr h; omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [ite_eq_right h0, Nat.mod_eq_of_lt (hiff.mp (hci.mp h0))]

theorem two_n : 2^256 < 2 * Secp256k1.n := by decide +kernel

/-- A value over four limbs modulo `n`. -/
theorem reduce_n_spec (value : Array Std.U64 4#usize) :
    field.reduce_once value field.N ⦃ r => _root_.ecc_field.val r =
      _root_.ecc_field.val value % Secp256k1.n ⦄ := by
  have h := reduce_once_spec value field.N (by
    have h1 := _root_.ecc_field.val_lt value
    have h2 := two_n
    rw [val_N]
    have : (2:Nat)^(64 * (4#usize : Std.Usize).val) = 2^256 := by norm_num
    omega)
  rwa [val_N] at h

/-- **`scalar_reduced` is the integer of 32 octets modulo `n`.** -/
theorem scalar_reduced_spec (bytes : Array Std.U8 32#usize) :
    field.scalar_reduced bytes ⦃ r => ReprS r (Fp.ofNat (octetsToInteger (octs bytes))) ⦄ := by
  unfold field.scalar_reduced
  step with limbs_of_spec bytes as ⟨v, hv⟩
  rw [← hv]
  obtain ⟨m, hm, hvalid, hp⟩ := scalar_modulus
  exact from_limbs_reduced_q _ m hm hvalid hp v

theorem val_HALF_N : _root_.ecc_field.val field.HALF_N = Secp256k1.n / 2 := by
  unfold field.HALF_N; decide +kernel

/-- **`is_high` is a mask, set exactly above `⌊n / 2⌋`.** -/
theorem is_high_spec (value : Array Std.U64 4#usize) :
    field.is_high value ⦃ c => _root_.ecc_field.IsMask c ∧
      (c.val ≠ 0 ↔ Secp256k1.n / 2 < _root_.ecc_field.val value) ⦄ := by
  unfold field.is_high
  step with sub_limbs_spec field.HALF_N value as ⟨d, b, hb, hd⟩
  apply spec_mono (_root_.ecc_field.choice_from_bit_spec b hb)
  rintro c ⟨hc, hc'⟩
  refine ⟨hc, hc'.trans ?_⟩
  rw [← val_HALF_N]
  exact _root_.ecc_field.borrow_iff field.HALF_N value d b hb (by simpa using hd)

end ecc_k256
