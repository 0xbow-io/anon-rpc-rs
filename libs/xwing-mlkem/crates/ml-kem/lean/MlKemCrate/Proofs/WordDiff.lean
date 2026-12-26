/-
`word_difference`, the ciphertext comparison of the implicit rejection: it ORs the XORs of the
two arrays' little-endian 64-bit words, so the result is zero exactly when the arrays are equal.
-/
import MlKemCrate.Proofs.Common
import Ct.Proofs.Words

open Aeneas Aeneas.Std Result
open ml_kem

namespace MlKemCrate

theorem u8_eq_of_testBit (x y : Std.U8) (h : ∀ j < 8, x.bv.toNat.testBit j = y.bv.toNat.testBit j) :
    x = y := by
  have hx : x.bv.toNat < 2 ^ 8 := x.bv.isLt
  have hy : y.bv.toNat < 2 ^ 8 := y.bv.isLt
  have : x.bv.toNat = y.bv.toNat := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 8
    · exact h j hj
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  cases x; cases y
  simp only [UScalar.mk.injEq]
  exact BitVec.eq_of_toNat_eq this

theorem from_le_bytes_inj (x y : Std.Array Std.U8 8#usize)
    (h : core.num.U64.from_le_bytes x = core.num.U64.from_le_bytes y) : x = y := by
  have hb := congrArg UScalar.bv h
  simp only [core.num.U64.from_le_bytes] at hb
  have hxl : x.val.length = 8 := x.property
  have hyl : y.val.length = 8 := y.property
  apply Std.Array.ext
  apply List.ext_getElem (by rw [hxl, hyl])
  intro k hk1 hk2
  apply u8_eq_of_testBit
  intro j hj
  have e := congrArg (fun v : BitVec 64 => v[8 * k + j]!) hb
  simp only [BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!] at e
  have h1 : (8 * k + j) / 8 = k := by omega
  have h2 : (8 * k + j) % 8 = j := by omega
  rw [h1, h2] at e
  rw [getElem!_pos _ k (by simp; omega), getElem!_pos _ k (by simp; omega)] at e
  simpa [Byte.testBit] using e

/-- The eight bytes of word `i`, low byte first. -/
def wordBytes {L : Std.Usize} (a : Std.Array Std.U8 L) (i : Nat) : List Std.U8 :=
  [a.val[8 * i]!, a.val[8 * i + 1]!, a.val[8 * i + 2]!, a.val[8 * i + 3]!, a.val[8 * i + 4]!,
    a.val[8 * i + 5]!, a.val[8 * i + 6]!, a.val[8 * i + 7]!]

theorem word_at_spec {L : Std.Usize} (a : Std.Array Std.U8 L) (i : Std.Usize)
    (h : 8 * i.val + 8 ≤ L.val) :
    mlkem.word_at a i ⦃ w => ∃ x : Std.Array Std.U8 8#usize, x.val = wordBytes a i.val ∧
      w = core.num.U64.from_le_bytes x ⦄ := by
  have hl : a.val.length = L.val := a.property
  unfold mlkem.word_at
  step*
  refine ⟨_, ?_, rfl⟩
  simp only [Std.Array.make_val, wordBytes]
  rw [getElem!_pos a.val (8 * i.val) (by omega), getElem!_pos a.val (8 * i.val + 1) (by omega),
    getElem!_pos a.val (8 * i.val + 2) (by omega), getElem!_pos a.val (8 * i.val + 3) (by omega),
    getElem!_pos a.val (8 * i.val + 4) (by omega), getElem!_pos a.val (8 * i.val + 5) (by omega),
    getElem!_pos a.val (8 * i.val + 6) (by omega), getElem!_pos a.val (8 * i.val + 7) (by omega)]
  simp [*]

theorem u64_or_xor_zero {ty : UScalarTy} (d x y : UScalar ty) :
    (d ||| (x ^^^ y)).val = 0 ↔ d.val = 0 ∧ x = y := by
  have e : ∀ z : UScalar ty, z.val = 0 ↔ z.bv = 0#ty.numBits := fun z =>
    ⟨fun h => BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_zero]; exact h),
      fun h => by show z.bv.toNat = 0; rw [h]; rfl⟩
  rw [e, e, UScalar.bv_or, UScalar.bv_xor, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by cases x; cases y; simp_all⟩
  · rintro ⟨h1, rfl⟩; exact ⟨h1, rfl⟩

theorem words_eq_iff {L : Std.Usize} (a b : Std.Array Std.U8 L) (i : Nat)
    (x y : Std.Array Std.U8 8#usize) (hx : x.val = wordBytes a i) (hy : y.val = wordBytes b i) :
    core.num.U64.from_le_bytes x = core.num.U64.from_le_bytes y ↔
      wordBytes a i = wordBytes b i := by
  constructor
  · intro h; rw [← hx, ← hy, from_le_bytes_inj x y h]
  · intro h; rw [Std.Array.ext x y (by rw [hx, hy, h])]

theorem prefix_words {L : Std.Usize} (a b : Std.Array Std.U8 L) (i : Nat) :
    ((∀ k < 8 * i, a.val[k]! = b.val[k]!) ∧ wordBytes a i = wordBytes b i) ↔
      ∀ k < 8 * (i + 1), a.val[k]! = b.val[k]! := by
  simp only [wordBytes, List.cons.injEq, and_true]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ k hk
    by_cases hk' : k < 8 * i
    · exact h1 k hk'
    · rcases (by omega : k = 8 * i ∨ k = 8 * i + 1 ∨ k = 8 * i + 2 ∨ k = 8 * i + 3 ∨
        k = 8 * i + 4 ∨ k = 8 * i + 5 ∨ k = 8 * i + 6 ∨ k = 8 * i + 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨fun k hk => h k (by omega), h _ (by omega), h _ (by omega), h _ (by omega),
      h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)⟩

theorem word_difference_loop_spec {L : Std.Usize} (a b : Std.Array Std.U8 L) (d : Std.U64)
    (i : Std.Usize) (hi : i.val ≤ L.val / 8)
    (hinv : d.val = 0 ↔ ∀ k < 8 * i.val, a.val[k]! = b.val[k]!) :
    mlkem.word_difference_loop a b d i ⦃ r =>
      r.val = 0 ↔ ∀ k < 8 * (L.val / 8), a.val[k]! = b.val[k]! ⦄ := by
  unfold mlkem.word_difference_loop
  apply loop.spec_decr_nat (fun (x : Std.U64 × Std.Usize) => L.val / 8 - x.2.val)
    (fun x => x.2.val ≤ L.val / 8 ∧
      (x.1.val = 0 ↔ ∀ k < 8 * x.2.val, a.val[k]! = b.val[k]!))
  · rintro ⟨d, i⟩ ⟨hi, ho⟩
    simp only at hi ho ⊢
    unfold mlkem.word_difference_loop.body
    step as ⟨n, hn⟩
    split
    · rename_i hlt
      have hlt' : i.val < n.val := hlt
      rw [hn] at hlt'
      step with word_at_spec a i (by omega) as ⟨wa, x, hx, hwa⟩
      step with word_at_spec b i (by omega) as ⟨wb, y, hy, hwb⟩
      simp only [lift, bind_ok, mlkem.opaque]
      step as ⟨d1, hd1⟩
      step as ⟨i6, hi6⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hi6, hd1, u64_or_xor_zero, ho, hwa, hwb, words_eq_iff a b i.val x y hx hy,
        prefix_words]
    · rename_i hnot
      have : ¬ i.val < n.val := hnot
      simp only [WP.spec_ok]
      have hiK : i.val = L.val / 8 := by omega
      rw [hiK] at ho
      exact ho
  · exact ⟨hi, hinv⟩

theorem word_difference_spec {L : Std.Usize} (a b : Std.Array Std.U8 L) (hL : L.val % 8 = 0) :
    mlkem.word_difference a b ⦃ r => r.val = 0 ↔ a = b ⦄ := by
  unfold mlkem.word_difference
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok]
  have : (L.val % (8#usize).val == 0) = true := by simp [hL]
  rw [this]
  step
  apply WP.spec_mono (word_difference_loop_spec a b 0#u64 0#usize (by simp) (by simp))
  intro r hr
  rw [hr]
  have hla : a.val.length = L.val := a.property
  have hlb : b.val.length = L.val := b.property
  have h8 : 8 * (L.val / 8) = L.val := by omega
  rw [h8]
  constructor
  · intro h
    apply Std.Array.ext
    apply List.ext_getElem (by rw [hla, hlb])
    intro k h1 h2
    have e := h k (by omega)
    rwa [getElem!_pos a.val k h1, getElem!_pos b.val k h2] at e
  · rintro rfl _ _; rfl
