import AesGcm.Proofs.BitslicedSub
import AesGcm.Proofs.BitslicedLinear
import AesGcm.Proofs.BitslicedMix

/-!
# The bitsliced cipher against FIPS 197 section 5.1

`encrypt` (`src/aes/bitsliced.rs`) runs Algorithm 1, `CIPHER()`, on four sliced states at once,
given the round keys sliced with each key in all four block positions.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.Bitsliced

open Aead.Spec

@[step] theorem add_round_key_holds (q key : Array Std.U64 8#usize) (B K : Nat → Aes.State)
    (hq : Holds q B) (hk : Holds key K) :
    aes.bitsliced.add_round_key q key ⦃ r =>
      Holds r (fun k => Vector.zipWith (· ^^^ ·) (B k) (K k)) ⦄ := by
  step with add_round_key_spec q key as ⟨r, hr⟩
  exact holds_xor q key r B K hq hk hr

@[step] theorem shift_rows_holds (q : Array Std.U64 8#usize) (B : Nat → Aes.State)
    (hq : Holds q B) :
    aes.bitsliced.shift_rows q ⦃ r => Holds r (fun k => Aes.shiftRows (B k)) ⦄ := by
  step with shift_rows_spec q as ⟨r, hr⟩
  exact holds_shiftRows q r B hq hr

@[step] theorem mix_columns_holds (q : Array Std.U64 8#usize) (B : Nat → Aes.State)
    (hq : Holds q B) :
    aes.bitsliced.mix_columns q ⦃ r => Holds r (fun k => Aes.mixColumns (B k)) ⦄ := by
  step with mix_columns_spec q as ⟨r, hr⟩
  exact holds_mixColumns q r B hq hr

/-- One middle round of Algorithm 1. -/
def middle (w : Array Aes.Word) (s : Aes.State) (round : Nat) : Aes.State :=
  Aes.addRoundKey (Aes.mixColumns (Aes.shiftRows (Aes.subBytes s))) w round

/-- Algorithm 1's state before round `j`: the first round key, then rounds 1 to `j - 1`. -/
def before (w : Array Aes.Word) (s : Aes.State) (j : Nat) : Aes.State :=
  (List.range' 1 (j - 1)).foldl (middle w) (Aes.addRoundKey s w 0)

theorem before_succ (w : Array Aes.Word) (s : Aes.State) (j : Nat) (hj : 1 ≤ j) :
    before w s (j + 1) = middle w (before w s j) j := by
  simp only [before]
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, List.range'_concat,
    List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  congr 1
  omega

theorem cipher_eq (w : Array Aes.Word) (s : Aes.State) (Nr : Nat) :
    Aes.cipher s Nr w = Aes.addRoundKey (Aes.shiftRows (Aes.subBytes (before w s Nr))) w Nr := rfl

/-- Round key `i` sliced in all four block positions. -/
def KeysHold (keys : Array (Array Std.U64 8#usize) 15#usize) (w : Array Aes.Word) (n : Nat) :
    Prop :=
  ∀ i ≤ n, Holds (keys.val[i]!) (fun _ => roundKey w i)

theorem holds_ark (q : Array Std.U64 8#usize) (B : Nat → Aes.State) (w : Array Aes.Word)
    (round : Nat)
    (h : Holds q (fun k => Vector.zipWith (· ^^^ ·) (B k) ((fun _ => roundKey w round) k))) :
    Holds q (fun k => Aes.addRoundKey (B k) w round) := by
  simpa only [addRoundKey_eq] using h

theorem encrypt_loop_spec (keys : Array (Array Std.U64 8#usize) 15#usize) (w : Array Aes.Word)
    (rounds : Std.Usize) (hr : rounds.val ≤ 14) (hk : KeysHold keys w rounds.val)
    (B : Nat → Aes.State) (q : Array Std.U64 8#usize) (round : Std.Usize) (h1 : 1 ≤ round.val)
    (h2 : round.val ≤ rounds.val) (hq : Holds q (fun k => before w (B k) round.val)) :
    aes.bitsliced.encrypt_loop keys rounds q round ⦃ r =>
      Holds r (fun k => before w (B k) rounds.val) ⦄ := by
  unfold aes.bitsliced.encrypt_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 8#usize × Std.Usize) => rounds.val - x.2.val)
    (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ rounds.val ∧ Holds x.1 (fun k => before w (B k) x.2.val))
  · rintro ⟨t, j⟩ ⟨hj1, hj2, ht⟩
    simp only at hj1 hj2 ht ⊢
    unfold aes.bitsliced.encrypt_loop.body
    split
    · rename_i hlt
      step with sub_bytes_spec t _ ht as ⟨q1, hq1⟩
      step with shift_rows_holds q1 _ hq1 as ⟨q2, hq2⟩
      step with mix_columns_holds q2 _ hq2 as ⟨q3, hq3⟩
      step as ⟨a, ha⟩
      have hka : Holds a (fun _ => roundKey w j.val) := by
        have := hk j.val (by scalar_tac)
        rw [getElem!_pos keys.val j.val (by scalar_tac)] at this
        rw [ha]; exact this
      step with add_round_key_holds q3 a _ _ hq3 hka as ⟨q4, hq4⟩
      step as ⟨j1, hj1'⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have := holds_ark q4 _ w j.val hq4
      rw [hj1']
      intro k hk4 i hi b hb
      rw [this k hk4 i hi b hb]
      dsimp only
      rw [before_succ w _ _ hj1]
      rfl
    · simp only [WP.spec_ok]
      have : j.val = rounds.val := by scalar_tac
      rw [← this]; exact ht
  · exact ⟨h1, h2, hq⟩

/-- FIPS 197 section 5.1, Algorithm 1: with round keys `0` to `rounds` sliced in all four block
positions, `encrypt` returns `CIPHER()` of each of the four sliced states, for 10, 12 and 14
rounds. -/
@[step] theorem encrypt_spec (keys : Array (Array Std.U64 8#usize) 15#usize) (w : Array Aes.Word)
    (rounds : Std.Usize) (hr : rounds.val = 10 ∨ rounds.val = 12 ∨ rounds.val = 14)
    (hk : KeysHold keys w rounds.val) (q : Array Std.U64 8#usize) (B : Nat → Aes.State)
    (hq : Holds q B) :
    aes.bitsliced.encrypt keys rounds q ⦃ r => Holds r (fun k => Aes.cipher (B k) rounds.val w) ⦄ := by
  unfold aes.bitsliced.encrypt
  have hk0 : Holds (keys.val[0]!) (fun _ => roundKey w 0) := hk 0 (by omega)
  have hkr : Holds (keys.val[rounds.val]!) (fun _ => roundKey w rounds.val) := hk _ le_rfl
  have hpre : (if rounds = 10#usize then (ok () : Result Unit)
      else massert ((rounds = 12#usize) || (rounds = 14#usize))) = ok () := by
    split
    · rfl
    · rename_i h10
      have : rounds.val = 12 ∨ rounds.val = 14 := by
        rcases hr with h | h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) h10
        · exact Or.inl h
        · exact Or.inr h
      simp only [massert]
      rcases this with h | h
      · simp [UScalar.eq_of_val_eq (by simpa using h : rounds.val = (12#usize).val)]
      · simp [UScalar.eq_of_val_eq (by simpa using h : rounds.val = (14#usize).val)]
  rw [hpre]
  simp only [bind_ok]
  have hlen : rounds.val < keys.length := by simp; omega
  step as ⟨a, ha⟩
  rw [getElem!_pos keys.val 0 (by simp)] at hk0
  rw [← ha] at hk0
  step with add_round_key_holds q a _ _ hq hk0 as ⟨q1, hq1⟩
  have hq1' : Holds q1 (fun k => before w (B k) 1) := holds_ark q1 B w 0 hq1
  step with encrypt_loop_spec keys w rounds (by omega) hk B q1 1#usize (by simp)
    (by simp; omega) hq1' as ⟨q2, hq2⟩
  step with sub_bytes_spec q2 _ hq2 as ⟨q3, hq3⟩
  step with shift_rows_holds q3 _ hq3 as ⟨q4, hq4⟩
  step as ⟨a1, ha1⟩
  rw [getElem!_pos keys.val rounds.val (by simpa using hlen), ← ha1] at hkr
  step with add_round_key_holds q4 a1 _ _ hq4 hkr as ⟨r, hr'⟩
  have := holds_ark r _ w rounds.val hr'
  simpa only [cipher_eq] using this

end AesGcm.Bitsliced
