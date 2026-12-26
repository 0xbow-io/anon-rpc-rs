import AesGcm.Proofs.BitslicedPack

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Bitsliced

theorem arr_set_get {α : Type} [Inhabited α] {n : Std.Usize} (q : Array α n) (i : Std.Usize) (x : α)
    (j : Nat) (hj : j < n.val) : (q.set i x).val[j]! = if i.val = j then x else q.val[j]! := by
  have hl : q.val.length = n.val := by simp
  simp only [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split
  · subst_vars
    simp [hl, hj]
  · simp [*]

/-- An octet of `to_le_bytes x` is the octet of bits `8j` to `8j + 7` of `x`. -/
theorem le_byte (x : Std.U32) (w : Array Std.U8 4#usize)
    (hw : w.val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)) (j : Nat)
    (t : BitVec 8) (h : ∀ b < 8, x.bv.getLsbD (8 * j + b) = t.getLsbD b) :
    (w.val[j]!).bv = t := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [← h b hb, hw, map_getElem! _ (by rfl)]
  have := BitVec.toLEBytes_getElem!_testBit x.bv j b hb
  simp only [BitVec.getElem!_eq_testBit_toNat] at this
  exact this


theorem arr_set_set {α : Type} {n : Std.Usize} (q : Array α n) (i : Std.Usize) (x y : α) :
    (q.set i x).set i y = q.set i y := by
  apply Std.Array.ext
  simp

theorem arr_get_set {α : Type} {n : Std.Usize} (q : Array α n) (i : Std.Usize) (x : α)
    (h : i.val < n.val) : (q.set i x).val[i.val]'(by simp; omega) = x := by
  simp

theorem col_byte (x : Std.U32) (w : Array Std.U8 4#usize)
    (hw : w.val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)) (S : Aead.Spec.Aes.State) (c : Nat)
    (hx : ∀ p < 32, x.bv.getLsbD p = (S[4 * c + p / 8]!).toBitVec.getLsbD (p % 8))
    (m : Nat) (hm : m < 4) : (w.val[m]!).bv = (S[4 * c + m]!).toBitVec := by
  apply le_byte x w hw m
  intro b hb
  rw [hx _ (by omega), show (8 * m + b) / 8 = m by omega, show (8 * m + b) % 8 = b by omega]

theorem word_getElem (q : Array Std.U64 8#usize) (i : Nat) (h : i < 8) :
    word q i = (q.val[i]'(by simp; omega)).bv := by
  unfold word
  rw [getElem!_pos q.val i (by simp; omega)]

section L4
variable {α : Type} [Inhabited α] (a0 a1 a2 a3 : α)
theorem l4!_0 : [a0, a1, a2, a3][0]! = a0 := rfl
theorem l4!_1 : [a0, a1, a2, a3][1]! = a1 := rfl
theorem l4!_2 : [a0, a1, a2, a3][2]! = a2 := rfl
theorem l4!_3 : [a0, a1, a2, a3][3]! = a3 := rfl
end L4

/-- What `unpack` has written: every octet of the blocks before `k`, and the first `n` octets of
block `k`. -/
def Written (blocks : Array (Array Std.U8 16#usize) 4#usize) (B : Nat → Aead.Spec.Aes.State)
    (k n : Nat) : Prop :=
  ∀ k' < 4, ∀ i < 16, (k' < k ∨ (k' = k ∧ i < n)) →
    ((blocks.val[k']!).val[i]!).bv = ((B k')[i]!).toBitVec

theorem unpack_inner_spec (k : Std.Usize) (hk : k.val < 4) (columns : Array Std.U32 4#usize)
    (B : Nat → Aead.Spec.Aes.State)
    (hcol : ∀ c < 4, ∀ p < 32, (columns.val[c]!).bv.getLsbD p =
      ((B k.val)[4 * c + p / 8]!).toBitVec.getLsbD (p % 8))
    (blocks : Array (Array Std.U8 16#usize) 4#usize) (c : Std.Usize) (hc : c.val ≤ 4)
    (hb : Written blocks B k.val (4 * c.val)) :
    aes.bitsliced.unpack_loop0_loop0 blocks k columns c ⦃ r => Written r B k.val 16 ⦄ := by
  unfold aes.bitsliced.unpack_loop0_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (Array Std.U8 16#usize) 4#usize × Std.Usize) => 4 - x.2.val)
    (fun x => x.2.val ≤ 4 ∧ Written x.1 B k.val (4 * x.2.val))
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold aes.bitsliced.unpack_loop0_loop0.body
    split
    · rename_i hlt
      have hj4 : j.val < 4 := by scalar_tac
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hk' : k.val < (4#usize).val := by simp; omega
      have e6 : a6 = a5 := by
        rw [a6_post, index_mut_back2_post]
        simp only [arr_get_set _ _ _ hk']
      have e4 : a4 = a3 := by
        rw [a4_post, index_mut_back1_post]
        simp only [arr_get_set _ _ _ hk']
      have e2 : a2 = a1 := by
        rw [a2_post, index_mut_back_post]
        simp only [arr_get_set _ _ _ hk']
      have efin : index_mut_back3 a7 = t.set k a7 := by
        rw [index_mut_back3_post, index_mut_back2_post, index_mut_back1_post, index_mut_back_post]
        simp only [arr_set_set]
      have ea : a = t.val[k.val]! := by rw [a_post, getElem!_pos t.val k.val (by simp; omega)]
      have hi : i = columns.val[j.val]! := by rw [i_post, getElem!_pos columns.val j.val (by simp; omega)]
      have hw0 : i1 = w.val[0]! := by rw [i1_post, getElem!_pos w.val 0 (by simp)]
      have hw1 : i3 = w.val[1]! := by rw [i3_post, getElem!_pos w.val 1 (by simp)]
      have hw2 : i5 = w.val[2]! := by rw [i5_post, getElem!_pos w.val 2 (by simp)]
      have hw3 : i7 = w.val[3]! := by rw [i7_post, getElem!_pos w.val 3 (by simp)]
      have hcj := hcol j.val hj4
      rw [← hi] at hcj
      intro k' hk4 ii hii hcond
      rw [efin, arr_set_get _ _ _ _ (by simp; omega), a7_post, e6, a5_post, e4, a3_post, e2,
        a1_post, ea]
      by_cases hkk : k.val = k'
      · subst hkk
        simp only [↓reduceIte]
        rw [arr_set_get _ _ _ _ (by simp; omega), arr_set_get _ _ _ _ (by simp; omega),
          arr_set_get _ _ _ _ (by simp; omega), arr_set_get _ _ _ _ (by simp; omega)]
        by_cases h8 : i8.val = ii
        · rw [ite_eq_left h8, hw3, col_byte i w w_post _ _ hcj 3 (by omega)]
          congr 3; omega
        by_cases h6 : i6.val = ii
        · rw [ite_eq_right h8, ite_eq_left h6, hw2, col_byte i w w_post _ _ hcj 2 (by omega)]
          congr 3; omega
        by_cases h4 : i4.val = ii
        · rw [ite_eq_right h8, ite_eq_right h6, ite_eq_left h4, hw1, col_byte i w w_post _ _ hcj 1 (by omega)]
          congr 3; omega
        by_cases h2 : i2.val = ii
        · rw [ite_eq_right h8, ite_eq_right h6, ite_eq_right h4, ite_eq_left h2, hw0,
            col_byte i w w_post _ _ hcj 0 (by omega)]
          congr 3; omega
        rw [ite_eq_right h8, ite_eq_right h6, ite_eq_right h4, ite_eq_right h2]
        exact ht k.val hk4 ii hii (by omega)
      · simp only [hkk, ↓reduceIte]
        exact ht k' hk4 ii hii (by omega)
    · simp only [WP.spec_ok]
      have : j.val = 4 := by scalar_tac
      rw [this] at ht
      exact ht
  · exact ⟨hc, hb⟩


/-- Column `c0 + 2h` of block `k` is in word `4 c0 + k` of the transposed slices, shifted right
by `8h`. -/
theorem col_bits (q q1 : Array Std.U64 8#usize) (B : Nat → Aead.Spec.Aes.State) (hH : Holds q B)
    (hq1 : ∀ b < 8, ∀ p < 64, (word q1 b).getLsbD p = (word q (p % 8)).getLsbD (8 * (p / 8) + b))
    (k c0 h c : Nat) (hk : k < 4) (hc0 : c0 < 2) (hh : h < 2) (hc : c = c0 + 2 * h)
    (x : BitVec 64) (hx : x = word q1 (4 * c0 + k) >>> (8 * h)) (y : BitVec 32)
    (hy : ∀ p < 32, y.getLsbD p = x.getLsbD (16 * (p / 8) + p % 8)) :
    ∀ p < 32, y.getLsbD p = ((B k)[4 * c + p / 8]!).toBitVec.getLsbD (p % 8) := by
  subst hc
  intro p hp
  rw [hy p hp, hx, BitVec.getLsbD_ushiftRight, hq1 _ (by omega) _ (by omega)]
  have e1 : (8 * h + (16 * (p / 8) + p % 8)) % 8 = p % 8 := by omega
  have e2 : 8 * ((8 * h + (16 * (p / 8) + p % 8)) / 8) + (4 * c0 + k) =
      pos k (4 * (c0 + 2 * h) + p / 8) := by simp only [pos]; omega
  rw [e1, e2, hH k hk _ (by omega) _ (by omega)]

theorem unpack_loop_spec (q q1 : Array Std.U64 8#usize) (B : Nat → Aead.Spec.Aes.State)
    (hH : Holds q B)
    (hq1 : ∀ b < 8, ∀ p < 64, (word q1 b).getLsbD p = (word q (p % 8)).getLsbD (8 * (p / 8) + b))
    (blocks : Array (Array Std.U8 16#usize) 4#usize) (k : Std.Usize) (hk : k.val ≤ 4)
    (hb : Written blocks B k.val 0) :
    aes.bitsliced.unpack_loop0 q1 blocks k ⦃ r => Written r B 4 0 ⦄ := by
  unfold aes.bitsliced.unpack_loop0
  apply loop.spec_decr_nat
    (fun (x : Array (Array Std.U8 16#usize) 4#usize × Std.Usize) => 4 - x.2.val)
    (fun x => x.2.val ≤ 4 ∧ Written x.1 B x.2.val 0)
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold aes.bitsliced.unpack_loop0.body
    split
    · rename_i hlt
      have hj4 : j.val < 4 := by scalar_tac
      step as ⟨x0, hx0⟩
      step as ⟨y0, hy0⟩
      step as ⟨j4, hj4'⟩
      step as ⟨x1, hx1⟩
      step as ⟨y1, hy1⟩
      step as ⟨x2, _, hx2⟩
      step as ⟨y2, hy2⟩
      step as ⟨x3', hx3'⟩
      step as ⟨x3, _, hx3⟩
      step as ⟨y3, hy3⟩
      have hw0 : x0.bv = word q1 (4 * 0 + j.val) >>> (8 * 0) := by
        rw [word_getElem _ _ (by omega)]; simp [hx0]
      have hw1 : x1.bv = word q1 (4 * 1 + j.val) >>> (8 * 0) := by
        rw [word_getElem _ _ (by omega)]; simp [hx1, hj4']
      have hw2 : x2.bv = word q1 (4 * 0 + j.val) >>> (8 * 1) := by
        rw [word_getElem _ _ (by omega)]; simp [hx2, hx0]
      have hw3 : x3.bv = word q1 (4 * 1 + j.val) >>> (8 * 1) := by
        rw [word_getElem _ _ (by omega)]; simp [hx3, hx3', hj4']
      have c0 := col_bits q q1 B hH hq1 j.val 0 0 0 hj4 (by omega) (by omega) rfl _ hw0 _ hy0
      have c1 := col_bits q q1 B hH hq1 j.val 1 0 1 hj4 (by omega) (by omega) rfl _ hw1 _ hy1
      have c2 := col_bits q q1 B hH hq1 j.val 0 1 2 hj4 (by omega) (by omega) rfl _ hw2 _ hy2
      have c3 := col_bits q q1 B hH hq1 j.val 1 1 3 hj4 (by omega) (by omega) rfl _ hw3 _ hy3
      step with unpack_inner_spec j hj4 _ B (by
          intro c hc
          interval_cases c
          · rw [Array.make_val, l4!_0]; exact c0
          · rw [Array.make_val, l4!_1]; exact c1
          · rw [Array.make_val, l4!_2]; exact c2
          · rw [Array.make_val, l4!_3]; exact c3) t 0#usize (by simp) (by simpa using ht) as ⟨r, hr⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k' hk' ii hii hcond
      exact hr k' hk' ii hii (by omega)
    · simp only [WP.spec_ok]
      have : j.val = 4 := by scalar_tac
      rw [this] at ht
      exact ht
  · exact ⟨hk, hb⟩


/-- `unpack` reads the four blocks back out of slices. -/
@[step] theorem unpack_spec (q : Array Std.U64 8#usize) (B : Nat → Aead.Spec.Aes.State)
    (hH : Holds q B) :
    aes.bitsliced.unpack q ⦃ r => ∀ k < 4, blocksOf r k = B k ⦄ := by
  unfold aes.bitsliced.unpack
  step with ortho_spec q as ⟨q1, hq1⟩
  step with unpack_loop_spec q q1 B hH hq1 _ 0#usize (by simp) (by intro k _ i _ h; simp at h)
    as ⟨r, hr⟩
  rename_i k hk
  apply Vector.ext
  intro i hi
  have h1 := hr k hk i hi (by omega)
  rw [← sv_getElem! _ _ hi] at h1
  have h2 := UInt8.toBitVec_inj.mp h1
  rw [getElem!_pos _ i hi, getElem!_pos _ i hi] at h2
  exact h2

end AesGcm.Bitsliced
