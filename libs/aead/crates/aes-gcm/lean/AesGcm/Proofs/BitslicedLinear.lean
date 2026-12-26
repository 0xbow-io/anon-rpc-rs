import AesGcm.Proofs.BitslicedPack

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Bitsliced

open Aead.Spec

/-- `add_round_key` XORs the key's slices into the state's, word by word. -/
theorem add_round_key_spec (q key : Array Std.U64 8#usize) :
    aes.bitsliced.add_round_key q key ⦃ r => ∀ b < 8, word r b = word q b ^^^ word key b ⦄ := by
  unfold aes.bitsliced.add_round_key aes.bitsliced.add_round_key_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 8#usize × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ ∀ b < 8,
      word x.1 b = if b < x.2.val then word q b ^^^ word key b else word q b)
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold aes.bitsliced.add_round_key_loop.body
    split
    · rename_i hlt
      have hj8 : j.val < 8 := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, _, hz⟩
      step as ⟨a, ha⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro b hb
      rw [ha, word_set _ _ _ _ hb]
      by_cases e : j.val = b
      · subst e
        have h1 := ht j.val hb
        simp only [lt_irrefl, ↓reduceIte] at h1
        simp only [↓reduceIte, show j.val < j1.val by omega]
        rw [← h1]
        simp only [hz, word_getElem' _ _ hj8, ← hx, ← hy]
      · simp only [e, ↓reduceIte]
        rw [ht b hb]
        by_cases h2 : b < j.val
        · simp [h2, show b < j1.val by omega]
        · simp [h2, show ¬ b < j1.val by omega]
    · simp only [WP.spec_ok]
      have : j.val = 8 := by scalar_tac
      intro b hb
      rw [ht b hb, this]
      simp [hb]
  · refine ⟨by simp, ?_⟩
    intro b hb
    simp


/-- Round key `round` as a state: column `c` is `w[4 · round + c]` (section 5.1.4). -/
def roundKey (w : Array Aes.Word) (round : Nat) : Aes.State :=
  Aes.ofColumns fun c => w.getD (4 * round + c.val) #v[0, 0, 0, 0]

theorem addRoundKey_eq (s : Aes.State) (w : Array Aes.Word) (round : Nat) :
    Aes.addRoundKey s w round = Vector.zipWith (· ^^^ ·) s (roundKey w round) := by
  apply Vector.ext
  intro i hi
  simp only [Aes.addRoundKey, roundKey, Aes.ofColumns, Aes.column, Vector.getElem_ofFn,
    Vector.getElem_zipWith]
  congr 2
  omega

theorem holds_xor (q key r : Array Std.U64 8#usize) (B K : Nat → Aes.State) (hq : Holds q B)
    (hk : Holds key K) (hr : ∀ b < 8, word r b = word q b ^^^ word key b) :
    Holds r (fun k => Vector.zipWith (· ^^^ ·) (B k) (K k)) := by
  intro k hk4 i hi b hb
  rw [hr b hb, BitVec.getLsbD_xor, hq k hk4 i hi b hb, hk k hk4 i hi b hb,
    getElem!_pos _ i hi, getElem!_pos _ i hi, getElem!_pos _ i hi, Vector.getElem_zipWith]
  simp

/-- `ShiftRows()` on one word: row `r`'s 16-bit field rotated right by `4r` bits. -/
def srW (x : BitVec 64) : BitVec 64 :=
  (x &&& 65535#64) ||| (x &&& 4293918720#64) >>> 4 ||| (x &&& 983040#64) <<< 12 |||
    (x &&& 280375465082880#64) >>> 8 ||| (x &&& 1095216660480#64) <<< 8 |||
    (x &&& 17293822569102704640#64) >>> 12 ||| (x &&& 1152640029630136320#64) <<< 4

theorem srW_bit (x : BitVec 64) (p : Nat) (hp : p < 64) :
    (srW x).getLsbD p = x.getLsbD (16 * (p / 16) + (p % 16 + 4 * (p / 16)) % 16) := by
  unfold srW
  interval_cases p <;>
    simp (config := {decide := true}) only [BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, Nat.reduceDiv, Nat.reduceMod,
      Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, decide_true, decide_false, Bool.true_and,
      Bool.false_and, Bool.and_false, Bool.and_true, Bool.or_false, Bool.false_or, Bool.not_true,
      Bool.not_false, BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, Nat.reduceLT]


theorem shift_rows_spec (q : Array Std.U64 8#usize) :
    aes.bitsliced.shift_rows q ⦃ r => ∀ b < 8, word r b = srW (word q b) ⦄ := by
  unfold aes.bitsliced.shift_rows aes.bitsliced.shift_rows_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 8#usize × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ ∀ b < 8,
      word x.1 b = if b < x.2.val then srW (word q b) else word q b)
  · rintro ⟨t, j⟩ ⟨hj, ht⟩
    simp only at hj ht ⊢
    unfold aes.bitsliced.shift_rows_loop.body
    split
    · rename_i hlt
      have hj8 : j.val < 8 := by scalar_tac
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro b hb
      rw [a_post, word_set _ _ _ _ hb]
      by_cases e : j.val = b
      · subst e
        have h1 := ht j.val hb
        simp only [lt_irrefl, ↓reduceIte] at h1
        simp only [↓reduceIte, show j.val < i20.val by omega]
        rw [← h1, word_getElem' _ _ hj8, ← x_post]
        simp only [srW, *]
        rfl
      · simp only [e, ↓reduceIte]
        rw [ht b hb]
        by_cases h2 : b < j.val
        · simp [h2, show b < i20.val by omega]
        · simp [h2, show ¬ b < i20.val by omega]
    · simp only [WP.spec_ok]
      have : j.val = 8 := by scalar_tac
      intro b hb
      rw [ht b hb, this]
      simp [hb]
  · refine ⟨by simp, ?_⟩
    intro b hb
    simp

theorem holds_shiftRows (q r : Array Std.U64 8#usize) (B : Nat → Aes.State) (hq : Holds q B)
    (hr : ∀ b < 8, word r b = srW (word q b)) :
    Holds r (fun k => Aes.shiftRows (B k)) := by
  intro k hk i hi b hb
  rw [hr b hb, srW_bit _ _ (by simp only [pos]; omega)]
  have e : 16 * (pos k i / 16) + (pos k i % 16 + 4 * (pos k i / 16)) % 16 =
      pos k (i % 4 + 4 * ((i / 4 + i % 4) % 4)) := by
    simp only [pos]; interval_cases k <;> interval_cases i <;> omega
  rw [e, hq k hk _ (by omega) b hb]
  show _ = ((Aes.shiftRows (B k))[i]!).toBitVec.getLsbD b
  rw [getElem!_pos (Aes.shiftRows (B k)) i hi, getElem!_pos (B k) _ (by omega)]
  simp [Aes.shiftRows]

end AesGcm.Bitsliced
