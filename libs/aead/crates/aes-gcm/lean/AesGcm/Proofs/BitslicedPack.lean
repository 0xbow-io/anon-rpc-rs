import AesGcm.Proofs.BitslicedLayout

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Bitsliced

/-- Bit `p` of a word `pack` builds before the transpose, from the two 32-bit columns `u` and
`v`: octet `2r` is octet `r` of `u`, octet `2r + 1` octet `r` of `v`. -/
theorem pre_bits (u v : BitVec 32) (su sv : BitVec 64)
    (hu : ∀ p < 64, su.getLsbD p = (decide (p % 16 < 8) && u.getLsbD (8 * (p / 16) + p % 16)))
    (hv : ∀ p < 64, sv.getLsbD p = (decide (p % 16 < 8) && v.getLsbD (8 * (p / 16) + p % 16)))
    (p : Nat) (hp : p < 64) :
    (su ||| sv <<< 8).getLsbD p =
      if p / 8 % 2 = 0 then u.getLsbD (8 * (p / 16) + p % 8) else v.getLsbD (8 * (p / 16) + p % 8) := by
  interval_cases p <;>
    simp (config := {decide := true}) only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hu, hv,
      Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, ↓reduceIte,
      Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true,
      Bool.not_false, Bool.and_true, decide_true, decide_false]

theorem word_set (q : Array Std.U64 8#usize) (i : Std.Usize) (x : Std.U64) (w : Nat) (hw : w < 8) :
    word (q.set i x) w = if i.val = w then x.bv else word q w := by
  have hl : q.val.length = 8 := by simp
  simp only [word, Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split
  · subst_vars
    simp [hl, hw]
  · simp [*]


theorem word_getElem' (q : Array Std.U64 8#usize) (i : Nat) (h : i < 8) :
    word q i = (q.val[i]'(by simp; omega)).bv := by
  unfold word
  rw [getElem!_pos q.val i (by simp; omega)]

/-- Bit `b` of octet `i` of a block. -/
def bbit (a : Array Std.U8 16#usize) (i b : Nat) : Bool := (a.val[i]!).bv.getLsbD b

/-- Bit `p` of word `w` that `pack` writes before the transpose: word `4 c0 + k` holds block `k`'s
columns `c0` and `c0 + 2`, octet `r` of column `c` at octet position `2r + c / 2`. -/
def pre (blocks : Array (Array Std.U8 16#usize) 4#usize) (w p : Nat) : Bool :=
  bbit (blocks.val[w % 4]!) (4 * (2 * (p / 8 % 2) + w / 4) + p / 16) (p % 8)

theorem le32_byte (u : BitVec 32) (bytes : Array Std.U8 16#usize) (at' : Nat)
    (h : ∀ p < 32, u.getLsbD p = (bytes.val[at' + p / 8]!).bv.getLsbD (p % 8))
    (r j : Nat) (hr : r < 4) (hj : j < 8) :
    u.getLsbD (8 * r + j) = bbit bytes (at' + r) j := by
  rw [h _ (by omega), show (8 * r + j) / 8 = r by omega, show (8 * r + j) % 8 = j by omega]
  rfl

theorem pre_word (blocks : Array (Array Std.U8 16#usize) 4#usize) (k w c0 : Nat) (hk : k < 4)
    (hw : w = 4 * c0 + k) (u v : BitVec 32) (su sv : BitVec 64)
    (hu : ∀ p < 32, u.getLsbD p = ((blocks.val[k]!).val[4 * c0 + p / 8]!).bv.getLsbD (p % 8))
    (hv : ∀ p < 32, v.getLsbD p = ((blocks.val[k]!).val[4 * c0 + 8 + p / 8]!).bv.getLsbD (p % 8))
    (hsu : ∀ p < 64, su.getLsbD p = (decide (p % 16 < 8) && u.getLsbD (8 * (p / 16) + p % 16)))
    (hsv : ∀ p < 64, sv.getLsbD p = (decide (p % 16 < 8) && v.getLsbD (8 * (p / 16) + p % 16)))
    (p : Nat) (hp : p < 64) :
    (su ||| sv <<< 8).getLsbD p = pre blocks w p := by
  rw [pre_bits u v su sv hsu hsv p hp, pre, show w % 4 = k by omega, show w / 4 = c0 by omega]
  split
  · rw [le32_byte u _ _ hu _ _ (by omega) (by omega)]
    congr 1; omega
  · rw [le32_byte v _ _ hv _ _ (by omega) (by omega)]
    congr 1; omega

theorem pack_loop_spec (blocks : Array (Array Std.U8 16#usize) 4#usize)
    (q : Array Std.U64 8#usize) (k : Std.Usize) (hk : k.val ≤ 4)
    (hq : ∀ w < 8, w % 4 < k.val → ∀ p < 64, (word q w).getLsbD p = pre blocks w p) :
    aes.bitsliced.pack_loop blocks q k ⦃ r =>
      ∀ w < 8, ∀ p < 64, (word r w).getLsbD p = pre blocks w p ⦄ := by
  unfold aes.bitsliced.pack_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 8#usize × Std.Usize) => 4 - x.2.val)
    (fun x => x.2.val ≤ 4 ∧
      ∀ w < 8, w % 4 < x.2.val → ∀ p < 64, (word x.1 w).getLsbD p = pre blocks w p)
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold aes.bitsliced.pack_loop.body
    split
    · rename_i hlt
      have hj4 : j.val < 4 := by scalar_tac
      step as ⟨b, hb⟩
      step as ⟨u0, hu0⟩
      step as ⟨s0, hs0⟩
      step as ⟨u2, hu2⟩
      step as ⟨s2, hs2⟩
      step as ⟨s2', _, hs2'⟩
      step as ⟨x, _, hx⟩
      step as ⟨q1, hq1⟩
      step as ⟨u1, hu1⟩
      step as ⟨s1, hs1⟩
      step as ⟨u3, hu3⟩
      step as ⟨s3, hs3⟩
      step as ⟨s3', _, hs3'⟩
      step as ⟨j4, hj4'⟩
      step as ⟨y, _, hy⟩
      step as ⟨a, ha⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hb' : b = blocks.val[j.val]! := by rw [hb, getElem!_pos blocks.val j.val (by simp; omega)]
      rw [hb'] at hu0 hu1 hu2 hu3
      intro w hw hwk p hp
      rw [ha, word_set _ _ _ _ hw, hq1, word_set _ _ _ _ hw]
      by_cases e1 : j4.val = w
      · rw [ite_eq_left e1]; simp only [hy, hs3']
        exact pre_word blocks j.val w 1 hj4 (by omega) u1.bv u3.bv s1.bv s3.bv hu1 hu3 hs1 hs3 p hp
      · rw [ite_eq_right e1]
        by_cases e0 : j.val = w
        · rw [ite_eq_left e0]; simp only [hx, hs2']
          exact pre_word blocks j.val w 0 hj4 (by omega) u0.bv u2.bv s0.bv s2.bv
            (by simpa using hu0) hu2 hs0 hs2 p hp
        · rw [ite_eq_right e0]
          exact ht w hw (by omega) p hp
    · simp only [WP.spec_ok]
      have : j.val = 4 := by scalar_tac
      intro w hw p hp
      exact ht w hw (by omega) p hp
  · exact ⟨hk, hq⟩


/-- An extracted block as the specification's state (FIPS 197 section 3.4, octet `4c + r` at
index `4c + r`). -/
def sv (a : Array Std.U8 16#usize) : Aead.Spec.Aes.State :=
  ⟨(a.val.map fun x => UInt8.ofBitVec x.bv).toArray, by simp⟩

theorem sv_getElem! (a : Array Std.U8 16#usize) (i : Nat) (hi : i < 16) :
    ((sv a)[i]!).toBitVec = (a.val[i]!).bv := by
  have hl : a.val.length = 16 := by simp
  simp [sv, getElem!_pos, hi, hl]

/-- The position of state octet `i` (row `i % 4`, column `i / 4`) of block `k` in each word:
bit `16r + 4c + k`. -/
def pos (k i : Nat) : Nat := 16 * (i % 4) + 4 * (i / 4) + k

/-- Slices `q` hold the four states `B 0` to `B 3`: bit `b` of state octet `i` of block `k` is
bit `pos k i` of word `b`. -/
def Holds (q : Array Std.U64 8#usize) (B : Nat → Aead.Spec.Aes.State) : Prop :=
  ∀ k < 4, ∀ i < 16, ∀ b < 8, (word q b).getLsbD (pos k i) = ((B k)[i]!).toBitVec.getLsbD b

/-- The four extracted blocks as states. -/
def blocksOf (blocks : Array (Array Std.U8 16#usize) 4#usize) (k : Nat) : Aead.Spec.Aes.State :=
  sv (blocks.val[k]!)

/-- `pack` slices four blocks. -/
@[step] theorem pack_spec (blocks : Array (Array Std.U8 16#usize) 4#usize) :
    aes.bitsliced.pack blocks ⦃ q => Holds q (blocksOf blocks) ⦄ := by
  unfold aes.bitsliced.pack
  step with pack_loop_spec blocks _ 0#usize (by simp) (by intro w _ h; simp at h) as ⟨q1, hq1⟩
  step with ortho_spec q1 as ⟨q2, hq2⟩
  intro k hk i hi b hb
  rw [hq2 b hb _ (by simp [pos]; omega), hq1 _ (by omega) _ (by simp [pos]; omega), pre,
    blocksOf, sv_getElem! _ _ hi]
  have e1 : pos k i % 8 % 4 = k := by simp only [pos]; omega
  have e2 : 4 * (2 * ((8 * (pos k i / 8) + b) / 8 % 2) + pos k i % 8 / 4) +
      (8 * (pos k i / 8) + b) / 16 = i := by
    simp only [pos]; interval_cases k <;> interval_cases i <;> omega
  have e3 : (8 * (pos k i / 8) + b) % 8 = b := by omega
  rw [e1, e2, e3]
  rfl

end AesGcm.Bitsliced
