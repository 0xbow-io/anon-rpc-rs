/-
`src/wide.rs`'s conversion into Montgomery form: `x R mod p` by `N` steps of `r 2^64 mod d`,
`d` being `p` shifted up to fill its top limb. Each step estimates its quotient word
(`estimate`, `divided`, `reciprocal`, which need only return), subtracts that multiple of `d`
with two carry chains (`chain`), corrects the estimate by at most `MAX_FIXES` subtractions, and
falls back to `public::doubled` for any estimate the corrections cannot repair.
-/
import EccField.Proofs.WideRow

open Aeneas Aeneas.Std Result

namespace ecc_field

set_option exponentiation.threshold 1024

/-! ## Constants and words -/

private theorem wc_row_digits : wide.ROW_DIGITS = 8#usize := by unfold wide.ROW_DIGITS; rfl
private theorem wc_max_fixes : wide.MAX_FIXES = 2#usize := by unfold wide.MAX_FIXES; rfl
private theorem wc_refinements : wide.REFINEMENTS = 2#usize := by unfold wide.REFINEMENTS; rfl
private theorem wc_word_bits : wide.WORD_BITS = 64#usize := by unfold wide.WORD_BITS; rfl

@[local step] private theorem wc_lift (α : Type) (x : α) : lift x ⦃ y => y = x ⦄ := by
  simp [lift]

/-- An or of a multiple of `2^s` with a value below `2^s` is their sum. -/
private theorem wc_or_add (a b s : Nat) (hb : b < 2^s) : (a * 2^s ||| b) = a * 2^s + b := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb]

/-- One word of `shifted_left`: the word out and the carry up. -/
private theorem wc_shl_word (v c s : Nat) (hs : s < 64) (hv : v < 2^64) (hc : c < 2^s) :
    ((v * 2^s % 2^64) ||| c) + 2^64 * (v / 2^(64 - s)) = v * 2^s + c ∧
      v / 2^(64 - s) < 2^s := by
  have e : (2:Nat)^64 = 2^(64 - s) * 2^s := by rw [← pow_add]; congr 1; omega
  have hm : v * 2^s % 2^64 = v % 2^(64 - s) * 2^s := by
    rw [e, Nat.mul_mod_mul_right]
  refine ⟨?_, ?_⟩
  · rw [hm, wc_or_add _ _ _ hc, e]
    calc v % 2^(64 - s) * 2^s + c + 2^(64 - s) * 2^s * (v / 2^(64 - s))
        = (v % 2^(64 - s) + 2^(64 - s) * (v / 2^(64 - s))) * 2^s + c := by ring
      _ = v * 2^s + c := by rw [Nat.mod_add_div]
  · rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← e]; exact hv

/-- One word of `shifted_right`: the word out, times `2^s`, with the low bits it drops. -/
private theorem wc_shr_word (v w s : Nat) (hs : s < 64) (hv : v < 2^64) :
    ((v / 2^s) ||| (w * 2^(64 - s) % 2^64)) * 2^s + v % 2^s = v + w % 2^s * 2^64 := by
  have e : (2:Nat)^64 = 2^s * 2^(64 - s) := by rw [← pow_add]; congr 1; omega
  have hm : w * 2^(64 - s) % 2^64 = w % 2^s * 2^(64 - s) := by
    rw [e, Nat.mul_mod_mul_right]
  have hlt : v / 2^s < 2^(64 - s) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← e]; exact hv
  rw [hm, Nat.lor_comm, wc_or_add _ _ _ hlt, e]
  calc (w % 2^s * 2^(64 - s) + v / 2^s) * 2^s + v % 2^s
      = w % 2^s * (2^s * 2^(64 - s)) + (v % 2^s + 2^s * (v / 2^s)) := by ring
    _ = v + w % 2^s * (2^s * 2^(64 - s)) := by rw [Nat.mod_add_div]; ring

private theorem wc_u64_size : (U64.size : Nat) = 2^64 := by simp [U64.size]; scalar_tac

/-- Setting word `k` of a list changes its value by the difference of the words. -/
private theorem wc_limbSum_set (l : List Std.U64) (k : Nat) (x : Std.U64) (hk : k < l.length) :
    ∀ n, k < n → limbSum (l.set k x) n + (l.getD k 0#u64).val * 2^(64*k)
      = limbSum l n + x.val * 2^(64*k) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | h
    · rw [limbSum_succ, limbSum_succ]
      have e : (l.set k x).getD n 0#u64 = l.getD n 0#u64 := by
        simp [List.getD_eq_getElem?_getD, show k ≠ n by omega]
      rw [e]
      have := ih h
      linarith
    · subst h
      rw [limbSum_set _ _ _ hk, limbSum_succ]
      ring

/-! ## `shifted_left`, `shifted_right` -/

private theorem wc_shifted_left_loop {N : Std.Usize} (v : Array Std.U64 N) (shift : Std.U32)
    (hs : shift.val < 64) (hs0 : 0 < shift.val) (out : Array Std.U64 N) (carry : Std.U64)
    (i : Std.Usize) (hi : i.val ≤ N.val) (hc : carry.val < 2^shift.val)
    (hinv : limbSum out.val i.val + carry.val * 2^(64*i.val)
      = limbSum v.val i.val * 2^shift.val) :
    wide.shifted_left_loop v shift out carry i ⦃ r => ∃ c : Nat,
      val r + c * 2^(64*N.val) = val v * 2^shift.val ⦄ := by
  unfold wide.shifted_left_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.U64 × Std.Usize) => N.val - x.2.2.val)
    (fun x => x.2.2.val ≤ N.val ∧ x.2.1.val < 2^shift.val ∧
      limbSum x.1.val x.2.2.val + x.2.1.val * 2^(64*x.2.2.val)
        = limbSum v.val x.2.2.val * 2^shift.val)
  · rintro ⟨out, carry, i⟩ ⟨hi, hc, hinv⟩
    simp only at hi hc hinv ⊢
    unfold wide.shifted_left_loop.body
    split
    · step*
      have hlen : i.val < out.val.length := by simp; scalar_tac
      have hw : i1.val = (v.val.getD i.val 0#u64).val := by rw [i1_post, getElem_eq_getD]
      obtain ⟨hword, hbound⟩ := wc_shl_word i1.val carry.val shift.val hs (u64_lt i1) hc
      have ho : i3.val = ((i1.val * 2^shift.val % 2^64) ||| carry.val) := by
        rw [i3_post, UScalar.val_or, i2_post, Nat.shiftLeft_eq, wc_u64_size]
      have hc1 : carry1.val = i1.val / 2^(64 - shift.val) := by
        rw [carry1_post, Nat.shiftRight_eq_div_pow, i4_post]
      rw [← ho, ← hc1] at hword
      rw [← hc1] at hbound
      refine ⟨by scalar_tac, hbound, ?_, by scalar_tac⟩
      rw [a_post, Array.set_val_eq, i5_post, limbSum_set _ _ _ hlen, limbSum_succ, ← hw,
        pow_succ_limb]
      zify at hinv hword ⊢
      linear_combination hinv + (2:ℤ)^(64*i.val) * hword
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨carry.val, ?_⟩
      simp only [val, ← this]
      exact hinv
  · exact ⟨hi, hc, hinv⟩

private theorem wc_high_spec {N : Std.Usize} (v : Array Std.U64 N) (shift : Std.U32)
    (i1 : Std.Usize) (hs : shift.val < 64) (hs0 : 0 < shift.val) :
    (if i1 < N then do
        let i2 ← Array.index_usize v i1
        let i3 ← 64#u32 - shift
        i2 <<< i3
      else ok 0#u64) ⦃ h => h.val = (v.val.getD i1.val 0#u64).val * 2^(64 - shift.val) % 2^64 ⦄ := by
  split
  · step*
    rw [h_post, Nat.shiftLeft_eq, wc_u64_size, i3_post, i2_post, getElem_eq_getD]
  · rw [WP.spec_ok]
    rw [List.getD_eq_default _ _ (by simp; scalar_tac)]
    simp

private theorem wc_shifted_right_loop {N : Std.Usize} (v : Array Std.U64 N) (shift : Std.U32)
    (hs : shift.val < 64) (hs0 : 0 < shift.val) (out : Array Std.U64 N) (i : Std.Usize)
    (hi : i.val ≤ N.val)
    (hinv : limbSum out.val i.val * 2^shift.val + (v.val.getD 0 0#u64).val % 2^shift.val
      = limbSum v.val i.val + (v.val.getD i.val 0#u64).val % 2^shift.val * 2^(64*i.val)) :
    wide.shifted_right_loop v shift out i ⦃ r =>
      val r * 2^shift.val + (v.val.getD 0 0#u64).val % 2^shift.val = val v ⦄ := by
  unfold wide.shifted_right_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.Usize) => N.val - x.2.val)
    (fun x => x.2.val ≤ N.val ∧
      limbSum x.1.val x.2.val * 2^shift.val + (v.val.getD 0 0#u64).val % 2^shift.val
        = limbSum v.val x.2.val + (v.val.getD x.2.val 0#u64).val % 2^shift.val * 2^(64*x.2.val))
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold wide.shifted_right_loop.body
    split
    · step as ⟨i1, hi1⟩
      step with wc_high_spec v shift i1 hs hs0 as ⟨high, hh⟩
      step*
      have hlen : i.val < out.val.length := by simp; scalar_tac
      have hw : i2.val = (v.val.getD i.val 0#u64).val := by rw [i2_post, getElem_eq_getD]
      have hword := wc_shr_word i2.val (v.val.getD i1.val 0#u64).val shift.val hs (u64_lt i2)
      have ho : i4.val = ((i2.val / 2^shift.val) |||
          ((v.val.getD i1.val 0#u64).val * 2^(64 - shift.val) % 2^64)) := by
        rw [i4_post, UScalar.val_or, i3_post, Nat.shiftRight_eq_div_pow, hh]
      rw [← ho, hw] at hword
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [a_post, Array.set_val_eq, hi1, limbSum_set _ _ _ hlen, limbSum_succ, pow_succ_limb]
      rw [hi1] at hword
      zify at hinv hword ⊢
      linear_combination hinv + (2:ℤ)^(64*i.val) * hword
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      rw [List.getD_eq_default v.val 0#u64 (n := i.val) (by simp; scalar_tac)] at hinv
      simp only [val, ← this]
      simpa using hinv
  · exact ⟨hi, hinv⟩

/-! ## `less`, `subtract` -/

private theorem wc_less_word (P La Lb x y : Nat) (ha : La < P) (hb : Lb < P) (hxy : x ≠ y) :
    La + x * P < Lb + y * P ↔ x < y := by
  constructor
  · intro h
    by_contra hc
    have := Nat.mul_le_mul_right P (show y + 1 ≤ x by omega)
    rw [add_mul, one_mul] at this
    linarith
  · intro h
    have := Nat.mul_le_mul_right P (show x + 1 ≤ y by omega)
    rw [add_mul, one_mul] at this
    linarith

private theorem wc_less_loop {N : Std.Usize} (a b : Array Std.U64 N) (i : Std.Usize)
    (hi : i.val ≤ N.val)
    (hinv : decide (val a < val b) = decide (limbSum a.val i.val < limbSum b.val i.val)) :
    wide.less_loop a b i ⦃ r => r = decide (val a < val b) ⦄ := by
  unfold wide.less_loop
  apply loop.spec_decr_nat (fun (x : Std.Usize) => x.val)
    (fun x => x.val ≤ N.val ∧
      decide (val a < val b) = decide (limbSum a.val x.val < limbSum b.val x.val))
  · rintro i ⟨hi, hinv⟩
    unfold wide.less_loop.body
    split
    · step as ⟨i1, hi1⟩
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have hx' : x.val = (a.val.getD i1.val 0#u64).val := by rw [hx, getElem_eq_getD]
      have hy' : y.val = (b.val.getD i1.val 0#u64).val := by rw [hy, getElem_eq_getD]
      have hsa : limbSum a.val i.val = limbSum a.val i1.val + x.val * 2^(64*i1.val) := by
        rw [show i.val = i1.val + 1 by scalar_tac, limbSum_succ, hx']
      have hsb : limbSum b.val i.val = limbSum b.val i1.val + y.val * 2^(64*i1.val) := by
        rw [show i.val = i1.val + 1 by scalar_tac, limbSum_succ, hy']
      split
      · rename_i hne
        have hne' : x.val ≠ y.val := by
          intro h; exact (bne_iff_ne.mp hne) (UScalar.eq_of_val_eq h)
        rw [WP.spec_ok]
        simp only
        rw [hinv, hsa, hsb, decide_eq_decide, wc_less_word _ _ _ _ _ (limbSum_lt _ _) (limbSum_lt _ _) hne']
        rfl
      · rename_i heq
        have heq' : x.val = y.val := by
          simp [bne_iff_ne] at heq; rw [heq]
        rw [WP.spec_ok]
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hinv, hsa, hsb, heq', decide_eq_decide]
        exact Nat.add_lt_add_iff_right
    · rw [WP.spec_ok]
      have : i.val = 0 := by scalar_tac
      rw [hinv, this, limbSum_zero, limbSum_zero]
      rfl
  · exact ⟨hi, hinv⟩

private theorem wc_subtract_loop {N : Std.Usize} (out0 d out : Array Std.U64 N)
    (borrow : Std.U64) (i : Std.Usize) (hi : i.val ≤ N.val) (hc : borrow.val ≤ 1)
    (hinv : val out + limbSum d.val i.val = val out0 + borrow.val * 2^(64*i.val)) :
    wide.subtract_loop out d borrow i ⦃ r =>
      val r.2 + val d = val out0 + r.1.val * R N ∧ r.1.val ≤ 1 ⦄ := by
  unfold wide.subtract_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.U64 × Std.Usize) => N.val - x.2.2.val)
    (fun x => x.2.2.val ≤ N.val ∧ x.2.1.val ≤ 1 ∧
      val x.1 + limbSum d.val x.2.2.val = val out0 + x.2.1.val * 2^(64*x.2.2.val))
  · rintro ⟨out, borrow, i⟩ ⟨hi, hc, hinv⟩
    simp only at hi hc hinv ⊢
    unfold wide.subtract_loop.body
    split
    · step as ⟨oi, hoi⟩
      step as ⟨di, hdi⟩
      step as ⟨x, b1, hx, hb1⟩
      step as ⟨a, ha⟩
      step as ⟨i4, hi4⟩
      have hlen : i.val < out.val.length := by simp; scalar_tac
      have hset := wc_limbSum_set out.val i.val x hlen N.val (by scalar_tac)
      rw [hoi, getElem_eq_getD] at hx
      rw [hdi, getElem_eq_getD] at hx
      refine ⟨by scalar_tac, hb1, ?_, by scalar_tac⟩
      rw [ha]
      unfold val at hinv ⊢
      rw [Array.set_val_eq, hi4, limbSum_succ, pow_succ_limb]
      zify at hset hinv hx ⊢
      linear_combination hset + hinv + (2:ℤ)^(64*i.val) * hx
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨?_, hc⟩
      simp only [val, R, ← this] at hinv ⊢
      exact hinv
  · exact ⟨hi, hc, hinv⟩

theorem wide_shifted_left_spec {N : Std.Usize} (v : Array Std.U64 N) (shift : Std.U32)
    (hs : shift.val < 64) (hv : val v * 2^shift.val < R N) :
    wide.shifted_left v shift ⦃ r => val r = val v * 2^shift.val ⦄ := by
  unfold wide.shifted_left
  step
  split
  · rename_i h0
    have : shift.val = 0 := by rw [h0]; rfl
    rw [WP.spec_ok, this]
    simp
  · rename_i h0
    have hs0 : 0 < shift.val := by
      by_contra hc
      exact h0 (UScalar.eq_of_val_eq (by simp; omega))
    apply WP.spec_mono (wc_shifted_left_loop v shift hs hs0 _ 0#u64 0#usize (by simp)
      (by simp) (by simp [limbSum_zero]))
    rintro r ⟨c, hc⟩
    unfold R at hv
    have h0 : c = 0 := by
      by_contra hne
      have : 2^(64*N.val) ≤ c * 2^(64*N.val) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [h0] at hc
    simpa using hc

theorem wide_shifted_right_spec {N : Std.Usize} (v : Array Std.U64 N) (shift : Std.U32)
    (hs : shift.val < 64) :
    wide.shifted_right v shift ⦃ r => val r = val v / 2^shift.val ⦄ := by
  unfold wide.shifted_right
  step
  split
  · rename_i h0
    have : shift.val = 0 := by rw [h0]; rfl
    rw [WP.spec_ok, this]
    simp
  · rename_i h0
    have hs0 : 0 < shift.val := by
      by_contra hc
      exact h0 (UScalar.eq_of_val_eq (by simp; omega))
    apply WP.spec_mono (wc_shifted_right_loop v shift hs hs0 _ 0#usize (by simp)
      (by simp [limbSum_zero]))
    intro r hr
    have hlt : (v.val.getD 0 0#u64).val % 2^shift.val < 2^shift.val :=
      Nat.mod_lt _ (by positivity)
    rw [← hr, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt,
      zero_add]

theorem wide_less_spec {N : Std.Usize} (a b : Array Std.U64 N) :
    wide.less a b ⦃ r => r = decide (val a < val b) ⦄ := by
  unfold wide.less
  exact wc_less_loop a b N (le_refl _) rfl

theorem wide_subtract_spec {N : Std.Usize} (out d : Array Std.U64 N) :
    wide.subtract out d ⦃ r => val r.2 + val d = val out + r.1.val * R N ∧ r.1.val ≤ 1 ⦄ := by
  unfold wide.subtract
  exact wc_subtract_loop out d out 0#u64 0#usize (by simp) (by simp) (by simp [limbSum_zero])

/-! ## `times_word`: the chain loop -/

private theorem wc_limbSum_add (l : List Std.U64) (a n : Nat) :
    limbSum l (a + n) = limbSum l a + 2^(64*a) * words l a n := by
  induction n with
  | zero => simp [words, limbSum_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, limbSum_succ, ih]
    unfold words
    rw [limbSum_succ, words_getD]
    have e : (2:Nat)^(64*(a+n)) = 2^(64*a) * 2^(64*n) := by rw [← pow_add, mul_add]
    rw [e]
    ring

/-- `place`'s eight words, read back through the value of the words below them. -/
private theorem wc_place_prefix {W : Std.Usize} (t r : Array Std.U64 W) (at' : Nat)
    (acc : Array Std.U64 8#usize) (h : at' + 8 ≤ W.val)
    (hv : val r + 2^(64*at') * words t.val at' 8 = val t + 2^(64*at') * val acc)
    (hk : ∀ k, (k < at' ∨ at' + 8 ≤ k) → r.val.getD k 0#u64 = t.val.getD k 0#u64) :
    limbSum r.val (at' + 8) = limbSum t.val at' + 2^(64*at') * val acc := by
  have hsplit : ∀ x : Array Std.U64 W, val x = limbSum x.val (at' + 8)
      + 2^(64*(at' + 8)) * words x.val (at' + 8) (W.val - (at' + 8)) := by
    intro x
    rw [← wc_limbSum_add]
    unfold val
    congr 1
    omega
  have hhigh : words r.val (at' + 8) (W.val - (at' + 8))
      = words t.val (at' + 8) (W.val - (at' + 8)) := by
    unfold words
    apply limbSum_congr
    intro j _
    rw [words_getD, words_getD]
    exact hk _ (Or.inr (by omega))
  have hlow : limbSum r.val at' = limbSum t.val at' :=
    limbSum_congr _ _ _ (fun j hj => hk j (Or.inl hj))
  have sr := wc_limbSum_add r.val at' 8
  have st := wc_limbSum_add t.val at' 8
  rw [hsplit r, hsplit t, hhigh, sr, st, hlow] at hv
  have hw : words r.val at' 8 = val acc := by
    have hP : 0 < 2^(64*at') := by positivity
    have : 2^(64*at') * words r.val at' 8 = 2^(64*at') * val acc := by linarith
    exact Nat.eq_of_mul_eq_mul_left hP this
  rw [sr, hlow, hw]

/-- The eight words `[r(i-1), r i .. r(i+6)]` a block reads are the words of `r 2^64` at `i`. -/
private theorem wc_shifted_val (l : List Std.U64) (i p x0 x1 x2 x3 x4 x5 x6 : Nat)
    (hp : p = if i = 0 then 0 else (l.getD (i - 1) 0#u64).val)
    (h0 : x0 = (l.getD i 0#u64).val) (h1 : x1 = (l.getD (i + 1) 0#u64).val)
    (h2 : x2 = (l.getD (i + 2) 0#u64).val) (h3 : x3 = (l.getD (i + 3) 0#u64).val)
    (h4 : x4 = (l.getD (i + 4) 0#u64).val) (h5 : x5 = (l.getD (i + 5) 0#u64).val)
    (h6 : x6 = (l.getD (i + 6) 0#u64).val) :
    2^64 * limbSum l (i - 1) + 2^(64*i) * (p + 2^64 * x0 + 2^128 * x1 + 2^192 * x2
      + 2^256 * x3 + 2^320 * x4 + 2^384 * x5 + 2^448 * x6) = 2^64 * limbSum l (i + 7) := by
  have hw := wc_limbSum_add l i 7
  have hw7 : words l i 7 = x0 + 2^64 * x1 + 2^128 * x2 + 2^192 * x3 + 2^256 * x4
      + 2^320 * x5 + 2^384 * x6 := by
    unfold words
    simp only [limbSum_succ, limbSum_zero, words_getD, Nat.add_zero]
    subst h0 h1 h2 h3 h4 h5 h6
    ring
  rw [hw, hw7]
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    simp at hp
    subst hp
    simp only [Nat.zero_sub, limbSum_zero]
    ring
  · simp only [show i ≠ 0 by omega, ↓reduceIte] at hp
    subst hp
    have hs : limbSum l i = limbSum l (i - 1) + (l.getD (i - 1) 0#u64).val * 2^(64*(i - 1)) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      rw [limbSum_succ]
    have e : (2:Nat)^(64*i) = 2^(64*(i - 1)) * 2^64 := by
      rw [← pow_add]; congr 1; omega
    rw [hs, e]
    ring

/-- One block of the chain loop, as an identity of naturals. -/
private theorem wc_block (P O O' Wv U Nn Lr Lr' Ln Ln' q h c1 c2 h' c1' c2' : Nat)
    (hinv : O + P * (h + c1 + c2) = 2^64 * Lr + q * Ln)
    (hch : Wv + 2^512 * (h' + c1' + c2') = U + q * Nn + h + c1 + c2)
    (hpl : O' = O + P * Wv) (hn : Ln' = Ln + P * Nn) (hu : 2^64 * Lr + P * U = 2^64 * Lr') :
    O' + P * 2^512 * (h' + c1' + c2') = 2^64 * Lr' + q * Ln' := by
  subst hpl hn
  zify at hinv hch hu ⊢
  linear_combination hinv + (P:ℤ) * hch + hu

private theorem wc_previous_spec {N : Std.Usize} (r : Array Std.U64 N) (i : Std.Usize)
    (hi : i.val ≤ N.val) :
    (if i = 0#usize then ok 0#u64 else do
        let i1 ← i - 1#usize
        Array.index_usize r i1) ⦃ p =>
      p.val = if i.val = 0 then 0 else (r.val.getD (i.val - 1) 0#u64).val ⦄ := by
  split
  · rename_i h
    rw [WP.spec_ok]
    simp [h]
  · rename_i h
    have h0 : i.val ≠ 0 := fun h' => h (UScalar.eq_of_val_eq (by simp [h']))
    step*
    simp only [h0, ↓reduceIte]
    rw [p_post, getElem_eq_getD, i1_post]

private theorem wc_times_word_loop0 {N : Std.Usize} (remainder out negated : Array Std.U64 N)
    (quotient high : Std.U64) (carries : Std.U64 × Std.U64) (i : Std.Usize)
    (h8 : N.val % 8 = 0) (hi8 : i.val % 8 = 0) (hi : i.val ≤ N.val)
    (hc1 : carries.1.val ≤ 1) (hc2 : carries.2.val ≤ 1)
    (hinv : limbSum out.val i.val + 2^(64*i.val) * (high.val + carries.1.val + carries.2.val)
      = 2^64 * limbSum remainder.val (i.val - 1) + quotient.val * limbSum negated.val i.val) :
    wide.times_word_loop0 remainder out negated quotient high carries i ⦃ r =>
      limbSum r.1.val N.val + R N * (r.2.1.val + r.2.2.1.val + r.2.2.2.val)
        = 2^64 * limbSum remainder.val (N.val - 1) + quotient.val * val negated ∧
      r.2.2.1.val ≤ 1 ∧ r.2.2.2.val ≤ 1 ⦄ := by
  unfold wide.times_word_loop0
  apply loop.spec_decr_nat
    (fun (x : Array Std.U64 N × Std.U64 × (Std.U64 × Std.U64) × Std.Usize) => N.val - x.2.2.2.val)
    (fun x => x.2.2.2.val % 8 = 0 ∧ x.2.2.2.val ≤ N.val ∧ x.2.2.1.1.val ≤ 1 ∧
      x.2.2.1.2.val ≤ 1 ∧
      limbSum x.1.val x.2.2.2.val
          + 2^(64*x.2.2.2.val) * (x.2.1.val + x.2.2.1.1.val + x.2.2.1.2.val)
        = 2^64 * limbSum remainder.val (x.2.2.2.val - 1)
          + quotient.val * limbSum negated.val x.2.2.2.val)
  · rintro ⟨out, high, ⟨cl, ch⟩, i⟩ ⟨hi8, hi, hc1, hc2, hinv⟩
    simp only at hi8 hi hc1 hc2 hinv ⊢
    unfold wide.times_word_loop0.body
    rw [wc_row_digits]
    split
    · have hi8' : i.val + 8 ≤ N.val := by scalar_tac
      step with wc_previous_spec remainder i (by scalar_tac) as ⟨prev, hprev⟩
      step as ⟨x0, hx0⟩
      step as ⟨j1, hj1⟩
      step as ⟨x1, hx1⟩
      step as ⟨j2, hj2⟩
      step as ⟨x2, hx2⟩
      step as ⟨j3, hj3⟩
      step as ⟨x3, hx3⟩
      step as ⟨j4, hj4⟩
      step as ⟨x4, hx4⟩
      step as ⟨j5, hj5⟩
      step as ⟨x5, hx5⟩
      step as ⟨j6, hj6⟩
      step as ⟨x6, hx6⟩
      step with wide_digits_spec negated i (by scalar_tac) as ⟨dg, hdg, _⟩
      step with wide_chain_spec _ dg quotient high (cl, ch) hc1 hc2 as ⟨wds, nxt, nc, hch, hn1, hn2⟩
      step with wide_place_spec out i wds (by scalar_tac) as ⟨out1, hpl, hkeep⟩
      step as ⟨i14, hi14⟩
      have hplace := wc_place_prefix out out1 i.val wds hi8' hpl hkeep
      have hu := wc_shifted_val remainder.val i.val prev.val x0.val x1.val x2.val x3.val x4.val
        x5.val x6.val hprev (by rw [hx0, getElem_eq_getD]) (by rw [hx1, getElem_eq_getD, hj1])
        (by rw [hx2, getElem_eq_getD, hj2]) (by rw [hx3, getElem_eq_getD, hj3])
        (by rw [hx4, getElem_eq_getD, hj4]) (by rw [hx5, getElem_eq_getD, hj5])
        (by rw [hx6, getElem_eq_getD, hj6])
      rw [val_make8] at hch
      have hn := wc_limbSum_add negated.val i.val 8
      rw [← hdg] at hn
      refine ⟨by scalar_tac, by scalar_tac, hn1, hn2, ?_, by scalar_tac⟩
      rw [hi14, show i.val + 8 - 1 = i.val + 7 by omega,
        show 64 * (i.val + 8) = 64 * i.val + 512 by ring, pow_add]
      exact wc_block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv hch hplace hn hu
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      simp only
      refine ⟨?_, hc1, hc2⟩
      unfold R val
      rw [← this]
      exact hinv
  · exact ⟨hi8, hi, hc1, hc2, hinv⟩

/-! ## `times_word`: the fix loop -/

private theorem wc_u128_size : UScalar.size .U128 = 2^128 := by simp; scalar_tac

/-- A subtraction of `d` with borrow `b` keeps `out + R excess` modulo `d`. -/
private theorem wc_fix_mod (O O' D R E b X : Nat) (hb : b ≤ E) (hs : O' + D = O + b * R)
    (hinv : (O + R * E) % D = X % D) : (O' + R * (E - b)) % D = X % D := by
  rw [← hinv]
  obtain ⟨e, rfl⟩ : ∃ e, E = b + e := ⟨E - b, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have : O + R * (b + e) = (O' + R * e) + D := by
    zify at hs ⊢
    linear_combination (-1 : ℤ) * hs
  rw [this, Nat.add_mod_right]

private theorem wc_wrapping_sub (x y : Nat) (hy : y ≤ x) (hx : x < 2^128) :
    (x + (2^128 - y)) % 2^128 = x - y := by
  rw [show x + (2^128 - y) = (x - y) + 2^128 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem wc_fix_loop {N : Std.Usize} (divisor out : Array Std.U64 N) (done1 : Bool)
    (excess : Std.U128) (fixes : Std.Usize) (X : Nat) (hD : 0 < val divisor)
    (hf : fixes.val ≤ 3)
    (hinv : (val out + R N * excess.val) % val divisor = X % val divisor)
    (hdone : done1 = true → val out = X % val divisor) :
    wide.times_word_loop1 out divisor done1 excess fixes ⦃ r =>
      r.2 = true → val r.1 = X % val divisor ⦄ := by
  unfold wide.times_word_loop1
  apply loop.spec_decr_nat
    (fun (x : Array Std.U64 N × Bool × Std.U128 × Std.Usize) =>
      (if x.2.1 then 0 else 1) + (3 - x.2.2.2.val))
    (fun x => x.2.2.2.val ≤ 3 ∧
      (val x.1 + R N * x.2.2.1.val) % val divisor = X % val divisor ∧
      (x.2.1 = true → val x.1 = X % val divisor))
  · rintro ⟨out, done1, excess, fixes⟩ ⟨hf, hinv, hdone⟩
    simp only at hf hinv hdone ⊢
    unfold wide.times_word_loop1.body
    rw [wc_max_fixes]
    have hR := val_lt out
    split
    · rw [WP.spec_ok]
      exact hdone
    · rename_i hd
      split
      · split
        · rename_i he
          have he' : excess.val = 0 := by rw [he]; rfl
          step with wide_less_spec out divisor as ⟨b, hb⟩
          subst hb
          split
          · rename_i hlt
            simp only [decide_eq_true_eq] at hlt
            rw [WP.spec_ok]
            simp only
            refine ⟨hf, hinv, fun _ => ?_, by simp⟩
            rw [he', mul_zero, add_zero, Nat.mod_eq_of_lt hlt] at hinv
            exact hinv
          · rename_i hge
            simp only [decide_eq_true_eq, not_lt] at hge
            step with wide_subtract_spec out divisor as ⟨bor, out1, hs, hbor⟩
            step as ⟨i1, hi1⟩
            step as ⟨excess1, hex1⟩
            step as ⟨fixes1, hfixes1⟩
            have hb0 : bor.val = 0 := by
              have := val_lt out1
              unfold R at hs
              by_contra hc
              have : bor.val = 1 := by omega
              rw [this] at hs
              omega
            have hex : excess1.val = 0 := by
              rw [hex1, core.num.U128.wrapping_sub_val_eq, wc_u128_size, he', hi1,
                core.convert.num.FromU128U64.from_val_eq, hb0]
              simp
            refine ⟨by scalar_tac, ?_, by simp [hd], by simp [hd]; scalar_tac⟩
            rw [hex, mul_zero, add_zero]
            rw [he', mul_zero, add_zero] at hinv
            rw [← hinv, show val out = val out1 + val divisor by
              rw [hb0, zero_mul, add_zero] at hs; omega, Nat.add_mod_right]
        · rename_i he
          have he' : excess.val ≠ 0 := fun h => he (UScalar.eq_of_val_eq (by simp [h]))
          step with wide_subtract_spec out divisor as ⟨bor, out1, hs, hbor⟩
          step as ⟨i1, hi1⟩
          step as ⟨excess1, hex1⟩
          step as ⟨fixes1, hfixes1⟩
          have hi1' : i1.val = bor.val := by
            rw [hi1, core.convert.num.FromU128U64.from_val_eq]
          have hex : excess1.val = excess.val - bor.val := by
            rw [hex1, core.num.U128.wrapping_sub_val_eq, wc_u128_size, hi1']
            exact wc_wrapping_sub _ _ (by omega) (by scalar_tac)
          refine ⟨by scalar_tac, ?_, by simp [hd], by simp [hd]; scalar_tac⟩
          rw [hex]
          exact wc_fix_mod _ _ _ _ _ _ _ (by omega) hs hinv
      · rw [WP.spec_ok]
        simp [hd]
  · exact ⟨hf, hinv, hdone⟩

private theorem wc_word_doubled_spec {N : Std.Usize} (remainder out divisor : Array Std.U64 N)
    (hd : 3 ≤ val divisor) (hr : val remainder < val divisor) :
    wide.word_doubled remainder out divisor ⦃ r =>
      val r = val remainder * 2^64 % val divisor ⦄ := by
  unfold wide.word_doubled
  rw [wc_word_bits]
  apply WP.spec_mono (public_doubled_spec remainder 0#usize 64#usize divisor hd hr (by simp))
  intro r hr'
  simpa using hr'

/-- The chains' result, with the top word and the quotient, is `r 2^64` modulo `d`. -/
private theorem wc_top_mod (O Rr Hs q D Lr w P' Nn V e : Nat)
    (hloop : O + Rr * Hs = 2^64 * Lr + q * Nn) (hV : V = Lr + w * P') (hP : 2^64 * P' = Rr)
    (hT : q + e = w + Hs) (hneg : Nn + D = Rr) :
    (O + Rr * e) % D = V * 2^64 % D := by
  have : V * 2^64 = (O + Rr * e) + q * D := by
    subst hV
    zify at hloop hP hT hneg ⊢
    linear_combination -(hloop + (Rr:ℤ) * hT - (w:ℤ) * hP + (q:ℤ) * hneg)
  rw [this, Nat.add_mul_mod_self_right]

/-- **`times_word`**: `r 2^64 mod d`, whatever quotient word it is handed. -/
theorem wide_times_word_spec {N : Std.Usize} (remainder out divisor negated : Array Std.U64 N)
    (quotient : Std.U64) (h8 : N.val % 8 = 0) (hN : 8 ≤ N.val) (hd : 3 ≤ val divisor)
    (hneg : val negated + val divisor = R N) (hr : val remainder < val divisor) :
    wide.times_word remainder out divisor negated quotient ⦃ r =>
      val r = val remainder * 2^64 % val divisor ⦄ := by
  unfold wide.times_word
  rw [wc_row_digits]
  step*
  step with wc_times_word_loop0 remainder out negated quotient 0#u64 (0#u64, 0#u64) 0#usize h8
    (by simp) (by simp) (by simp) (by simp) (by simp [limbSum_zero])
    as ⟨out1, high, carries, hloop, hc1, hc2⟩
  obtain ⟨cl, ch⟩ := carries
  step*
  · have hR : R N = 2^64 * 2^(64*(N.val - 1)) := by
      unfold R; rw [← pow_add]; congr 1; omega
    have hw : i1.val = (remainder.val.getD (N.val - 1) 0#u64).val := by
      rw [i1_post, getElem_eq_getD, i_post]
    have hV : val remainder
        = limbSum remainder.val (N.val - 1) + i1.val * 2^(64*(N.val - 1)) := by
      unfold val
      conv_lhs => rw [show N.val = (N.val - 1) + 1 by omega]
      rw [limbSum_succ, hw]
    have htop : top.val = i1.val + (high.val + cl.val + ch.val) := by
      rw [top_post, i8_post, i4_post, i2_post, i3_post, i7_post, i9_post]
      simp only [core.convert.num.FromU128U64.from_val_eq]
      ring
    have hq : i11.val = quotient.val := by
      rw [i11_post, core.convert.num.FromU128U64.from_val_eq]
    have hmod : (val out1 + R N * excess.val) % val divisor
        = val remainder * 2^64 % val divisor :=
      wc_top_mod (val out1) (R N) (high.val + cl.val + ch.val) quotient.val (val divisor)
        (limbSum remainder.val (N.val - 1)) i1.val (2^(64*(N.val - 1))) (val negated)
        (val remainder) excess.val hloop hV hR.symm (by omega) hneg
    step with wc_fix_loop divisor out1 false excess 0#usize (val remainder * 2^64) (by omega)
      (by simp) hmod (by simp) as ⟨out2, done1, hfix⟩
    split
    · rename_i hdn
      rw [WP.spec_ok]
      exact hfix hdn
    · exact wc_word_doubled_spec remainder out2 divisor hd hr
  · exact wc_word_doubled_spec remainder out1 divisor hd hr

/-! ## `estimate`, `divided`, `reciprocal`: they return -/


private theorem wc_divided_spec (high low divisor reciprocal : Std.U64) :
    wide.divided high low divisor reciprocal ⦃ _ => True ⦄ := by
  unfold wide.divided
  step*
  split
  all_goals step*

private theorem wc_reciprocal_spec (divisor : Std.U64) :
    wide.reciprocal divisor ⦃ _ => True ⦄ := by
  unfold wide.reciprocal
  split
  · simp
  · rename_i h
    have h0 : divisor.val ≠ 0 := fun h' => h (UScalar.eq_of_val_eq (by simp [h']))
    step*

private theorem wc_estimate_loop_spec (after divisor second q remainder : Std.U64)
    (round : Std.Usize) (hr : round.val ≤ 2) :
    wide.estimate_loop after divisor second q remainder round ⦃ _ => True ⦄ := by
  unfold wide.estimate_loop
  apply loop.spec_decr_nat (fun (x : Std.U64 × Std.U64 × Std.Usize) => 2 - x.2.2.val)
    (fun x => x.2.2.val ≤ 2)
  · rintro ⟨q, remainder, round⟩ hr
    simp only at hr ⊢
    unfold wide.estimate_loop.body
    rw [wc_refinements]
    step*
  · exact hr

private theorem wc_index_if {N : Std.Usize} (r : Array Std.U64 N) (used k : Std.Usize)
    (h : used.val ≤ N.val) (hk : 1 ≤ k.val) :
    (if used ≥ k then do
        let i1 ← used - k
        Array.index_usize r i1
      else ok 0#u64) ⦃ _ => True ⦄ := by
  split
  · step*
  · simp

theorem wide_estimate_spec {N : Std.Usize} (r d : Array Std.U64 N) (used : Std.Usize)
    (inverse : Std.U64) (h1 : 1 ≤ used.val) (h2 : used.val ≤ N.val) :
    wide.estimate r d used inverse ⦃ _ => True ⦄ := by
  unfold wide.estimate
  step*
  step with wc_index_if r used 2#usize h2 (by simp)
  step with wc_index_if r used 3#usize h2 (by simp)
  step
  step with wc_index_if d used 2#usize h2 (by simp)
  split
  · simp
  · step with wc_divided_spec
    exact wc_estimate_loop_spec _ _ _ _ _ 0#usize (by simp)

/-! ## `to_montgomery` -/

private theorem wc_to_montgomery_loop {N : Std.Usize} (used : Std.Usize)
    (divisor negated : Array Std.U64 N) (inverse : Std.U64) (even odd : Array Std.U64 N)
    (round : Std.Usize) (V : Nat) (h8 : N.val % 8 = 0) (hN : 8 ≤ N.val)
    (hd : 3 ≤ val divisor) (hneg : val negated + val divisor = R N)
    (h1 : 1 ≤ used.val) (h2 : used.val ≤ N.val) (hr : round.val % 2 = 0)
    (hrN : round.val ≤ N.val) (he : val even = V * 2^(64*round.val) % val divisor) :
    wide.to_montgomery_loop used divisor negated inverse even odd round ⦃ r =>
      val r = V * R N % val divisor ⦄ := by
  unfold wide.to_montgomery_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.U64 N × Array Std.U64 N × Std.Usize) => N.val - x.2.2.val)
    (fun x => x.2.2.val % 2 = 0 ∧ x.2.2.val ≤ N.val ∧
      val x.1 = V * 2^(64*x.2.2.val) % val divisor)
  · rintro ⟨even, odd, round⟩ ⟨hr, hrN, he⟩
    simp only at hr hrN he ⊢
    unfold wide.to_montgomery_loop.body
    have hD : 0 < val divisor := by omega
    split
    · step with wide_estimate_spec even divisor used inverse h1 h2 as ⟨q1⟩
      step with wide_times_word_spec even odd divisor negated q1 h8 hN hd hneg
        (by rw [he]; exact Nat.mod_lt _ hD) as ⟨odd1, hodd1⟩
      step with wide_estimate_spec odd1 divisor used inverse h1 h2 as ⟨q2⟩
      step with wide_times_word_spec odd1 even divisor negated q2 h8 hN hd hneg
        (by rw [hodd1]; exact Nat.mod_lt _ hD) as ⟨even1, heven1⟩
      step as ⟨round1, hround1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have e : V * 2^(64*round.val) * 2^64 * 2^64 = V * 2^(64*round1.val) := by
        rw [hround1, show 64 * (round.val + 2) = 64 * round.val + 64 + 64 by ring, pow_add,
          pow_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
      rw [heven1, hodd1, he, Nat.mod_mul_mod,
        Nat.mul_assoc (V * 2^(64*round.val) % val divisor), Nat.mod_mul_mod, ← Nat.mul_assoc, e]
    · have : round.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      unfold R
      rw [← this]
      exact he
  · exact ⟨hr, hrN, he⟩

/-- `x R mod p`, shifted up by `s` and computed modulo `p 2^s`, shifted back down. -/
private theorem wc_shift_mod (X P R s : Nat) :
    X * 2^s * R % (P * 2^s) / 2^s = X * R % P := by
  rw [show X * 2^s * R = X * R * 2^s by ring, Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (by positivity)]

/-- **`to_montgomery`** is `x R mod p`. -/
theorem wide_to_montgomery_spec {N : Std.Usize} (x p : Array Std.U64 N) (h8 : N.val % 8 = 0)
    (hN : 8 ≤ N.val) (hN128 : N.val ≤ 128) (hp : 3 ≤ val p) (hx : val x < val p) :
    wide.to_montgomery x p ⦃ r => val r = val x * R N % val p ⦄ := by
  unfold wide.to_montgomery
  rw [wc_word_bits]
  step with bit_length_spec p hN128 as ⟨bits, hb1, hb2, hb3⟩
  have hbits2 : 2 ≤ bits.val := by
    by_contra hc
    have : 2^bits.val ≤ 2 := by
      interval_cases h : bits.val <;> simp
    omega
  step
  step as ⟨i, hi⟩
  step
  step with core.num.Usize.div_ceil.spec_bounds bits 64#usize (by simp) as ⟨used, hu1, hu2⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨shift, hshift⟩
  have hs : shift.val = i2.val := by
    rw [hshift, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega)]
  have hs64 : shift.val < 64 := by omega
  have husedN : used.val ≤ N.val := by omega
  have hused1 : 1 ≤ used.val := by omega
  have hpow : val p * 2^shift.val < R N := by
    calc val p * 2^shift.val < 2^bits.val * 2^shift.val :=
          Nat.mul_lt_mul_of_pos_right hb2 (by positivity)
      _ = 2^(64*used.val) := by rw [← pow_add]; congr 1; omega
      _ ≤ R N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hxs : val x * 2^shift.val < val p * 2^shift.val :=
    Nat.mul_lt_mul_of_pos_right hx (by positivity)
  step with wide_shifted_left_spec p shift hs64 hpow as ⟨divisor, hdiv⟩
  step as ⟨negated, bor, hbor, hsub⟩
  rw [val_repeat_zero] at hsub
  have hD3 : 3 ≤ val divisor := by
    rw [hdiv]; exact le_trans hp (Nat.le_mul_of_pos_right _ (by positivity))
  have hneg : val negated + val divisor = R N := by
    unfold R
    rcases (by omega : bor.val = 0 ∨ bor.val = 1) with h | h
    · rw [h] at hsub; omega
    · rw [h] at hsub; omega
  step as ⟨i3, hi3⟩
  step as ⟨w, hw⟩
  step with wc_reciprocal_spec w as ⟨inverse⟩
  step with wide_shifted_left_spec x shift hs64 (by omega) as ⟨even, heven⟩
  step with wc_to_montgomery_loop used divisor negated inverse even (Array.repeat N 0#u64) 0#usize
    (val x * 2^shift.val) h8 hN hD3 hneg hused1 husedN (by simp) (by simp)
    (by rw [heven, hdiv, show 64 * (0#usize).val = 0 by simp, pow_zero, mul_one,
          Nat.mod_eq_of_lt hxs]) as ⟨even1, he1⟩
  apply WP.spec_mono (wide_shifted_right_spec even1 shift hs64)
  intro r hr
  rw [hr, he1, hdiv]
  exact wc_shift_mod _ _ _ _

end ecc_field
