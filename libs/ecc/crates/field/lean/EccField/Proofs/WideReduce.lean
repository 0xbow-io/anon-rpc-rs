/-
`src/wide.rs`'s Montgomery reduction of a full product: the negated inverse of `p`'s low eight
words by Newton's iteration (`neg_inverse_digits`), the reduction eight words at a time
(`reduce`), the final subtraction (`finish`), and `mont_mul` and `mont_square` against
`public_mul_spec`'s statement.
-/
import EccField.Proofs.WideProduct

open Aeneas Aeneas.Std Result

namespace ecc_field

set_option exponentiation.threshold 1024

/-- A value split at word `k`: the low `k` words and the `m` words from `k` on. -/
theorem wideReduce_limbSum_split (l : List Std.U64) (k m : Nat) :
    limbSum l (k + m) = limbSum l k + 2^(64*k) * limbSum (l.drop k) m := by
  induction m with
  | zero => simp [limbSum_zero]
  | succ m ih =>
    rw [← Nat.add_assoc, limbSum_succ, ih, limbSum_succ, words_getD,
      show 64*(k+m) = 64*k + 64*m by ring, pow_add]
    ring

/-- Setting word `k` below `n` changes the value of the low `n` words by the new word less
the old one, at its place. -/
theorem wideReduce_limbSum_set (l : List Std.U64) (k n : Nat) (v : Std.U64) (hk : k < n)
    (hl : k < l.length) :
    limbSum (l.set k v) n + (l.getD k 0#u64).val * 2^(64*k) = limbSum l n + v.val * 2^(64*k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge k n with h | h
    · rw [limbSum_succ, limbSum_succ]
      have e : (l.set k v).getD n 0#u64 = l.getD n 0#u64 := by
        simp [List.getD_eq_getElem?_getD, show k ≠ n by omega]
      rw [e]
      have := ih h
      omega
    · have : k = n := by omega
      subst this
      rw [limbSum_set _ _ _ hl, limbSum_succ]
      ring

/-- Two lists that agree on the words from `k` to `n` differ in their low `n` words as in
their low `k` words. -/
theorem wideReduce_limbSum_agree (u v : List Std.U64) (k n : Nat) (hkn : k ≤ n)
    (h : ∀ j, k ≤ j → j < n → u.getD j 0#u64 = v.getD j 0#u64) :
    limbSum u n + limbSum v k = limbSum v n + limbSum u k := by
  induction n, hkn using Nat.le_induction with
  | base => ring
  | succ n hkn ih =>
    rw [limbSum_succ, limbSum_succ, h n hkn (by omega)]
    have := ih (fun j h1 h2 => h j h1 (by omega))
    omega

theorem wideReduce_lt_top (a b x y K : Nat) (ha : a < K) (hxy : x < y) :
    a + x * K < b + y * K := by
  have : (x + 1) * K ≤ y * K := Nat.mul_le_mul_right _ hxy
  rw [Nat.succ_mul] at this
  omega

theorem wideReduce_inverse_rounds_eq : wide.INVERSE_ROUNDS = 3#usize := by
  unfold wide.INVERSE_ROUNDS; rfl

/-- One Newton round squares the error of an inverse: `p x ≡ 1 (mod M)` gives
`p x (2 - p x) ≡ 1 (mod M^2)`. -/
theorem wideReduce_newton_math (P X A F X1 b d1 d2 M c K e : ℤ) (hK : K = M^2 * c)
    (he : P * X - 1 = M * e) (ha : A + K * d1 = P * X) (hf : F + A = 2 + b * K)
    (hx1 : X1 + K * d2 = X * F) : M^2 ∣ P * X1 - 1 := by
  subst hK
  exact ⟨-e^2 + c * (P * X * (b + d1) - P * d2), by
    linear_combination P * hx1 + P * X * hf - P * X * ha - (M * e + P * X - 1) * he⟩

theorem wideReduce_newton_init (P p0 Ph x0 inv dd m : ℤ) (hP : P = p0 + 2^64 * Ph)
    (hx : x0 + 2^64 * dd = 2^64 - inv) (hm : p0 * inv + 1 = 2^64 * m) :
    (2:ℤ)^64 ∣ P * x0 - 1 :=
  ⟨p0 * (1 - dd) - m + Ph * x0, by linear_combination x0 * hP + p0 * hx - hm⟩

theorem wideReduce_newton_power (r : Nat) (hr : r < 3) :
    (2:ℤ)^512 = ((2:ℤ)^(64 * 2^r))^2 * 2^(512 - 64 * 2^(r+1)) := by
  interval_cases r <;> norm_num

theorem wideReduce_newton_loop (p two x : Array Std.U64 8#usize) (round : Std.Usize)
    (hr : round.val ≤ 3) (htwo : val two = 2)
    (hx : (2:ℤ)^(64 * 2^round.val) ∣ (val p : ℤ) * val x - 1) :
    wide.neg_inverse_digits_loop p x two round ⦃ r => (2:ℤ)^512 ∣ (val p : ℤ) * val r - 1 ⦄ := by
  unfold wide.neg_inverse_digits_loop
  apply loop.spec_decr_nat (fun (y : Array Std.U64 8#usize × Std.Usize) => 3 - y.2.val)
    (fun y => y.2.val ≤ 3 ∧ (2:ℤ)^(64 * 2^y.2.val) ∣ (val p : ℤ) * val y.1 - 1)
  · rintro ⟨x, round⟩ ⟨hr, hx⟩
    simp only at hr hx ⊢
    unfold wide.neg_inverse_digits_loop.body
    rw [wideReduce_inverse_rounds_eq]
    split
    · step with wide_low_product_spec p x as ⟨a, ha⟩
      step as ⟨factor, borrow, hb, hf⟩
      step with wide_low_product_spec x factor as ⟨x1, hx1⟩
      step as ⟨round1, hround1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hr3 : round.val < 3 := by scalar_tac
      obtain ⟨e, he⟩ := hx
      have da := Nat.div_add_mod (val p * val x) (2^512)
      have dx := Nat.div_add_mod (val x * val factor) (2^512)
      rw [← ha] at da
      rw [← hx1] at dx
      rw [htwo, show 64 * 8 = 512 by rfl] at hf
      generalize val p * val x / 2^512 = d1 at da
      generalize val x * val factor / 2^512 = d2 at dx
      have hp : (2:ℤ)^(64 * 2^round1.val) = ((2:ℤ)^(64 * 2^round.val))^2 := by
        rw [← pow_mul, show round1.val = round.val + 1 by scalar_tac, pow_succ]
        ring_nf
      rw [hp]
      apply wideReduce_newton_math (val p) (val x) (val a) (val factor) (val x1) borrow.val
        d1 d2 _ (2^(512 - 64 * 2^(round.val+1))) (2^512) e (wideReduce_newton_power _ hr3) he
      · zify at da; linear_combination da
      · zify at hf; linear_combination hf
      · zify at dx; linear_combination dx
    · have : round.val = 3 := by scalar_tac
      rw [WP.spec_ok]
      rw [this] at hx
      exact hx
  · exact ⟨hr, hx⟩

/-- **`neg_inverse_digits`**: `-p^-1 mod 2^512` for odd `p`. -/
theorem wide_neg_inverse_digits_spec (p : Array Std.U64 8#usize) (hodd : val p % 2 = 1) :
    wide.neg_inverse_digits p ⦃ r => (val p * val r + 1) % 2^512 = 0 ⦄ := by
  unfold wide.neg_inverse_digits
  step as ⟨i, hi⟩
  have hw : val p % 2^64 = i.val := by
    rw [val_mod_word p (by decide), hi, getElem_eq_getD]
  have hio : i.val % 2 = 1 := by
    rw [← hw, Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2^64)]
    exact hodd
  step with neg_inverse_word_spec i hio as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  have hva : val a = i2.val := by rw [ha]; exact val_unit (by decide) i2
  have hva1 : val a1 = 2 := by rw [ha1]; exact val_unit (by decide) 2#u64
  have hinit : (2:ℤ)^(64 * 2^(0#usize).val) ∣ (val p : ℤ) * val a - 1 := by
    rw [show (0#usize).val = 0 from rfl, pow_zero, mul_one, hva]
    obtain ⟨m, hm⟩ : 2^64 ∣ i.val * i1.val + 1 := Nat.dvd_of_mod_eq_zero hi1
    have dP := Nat.mod_add_div (val p) (2^64)
    have dx := Nat.mod_add_div (2^64 - i1.val) (2^64)
    rw [hw] at dP
    rw [← hi2] at dx
    have hi1lt := u64_lt i1
    generalize (2^64 - i1.val) / 2^64 = dd at dx
    apply wideReduce_newton_init (val p) i.val (val p / 2^64) i2.val i1.val dd m
    · zify at dP; linear_combination -dP
    · zify [hi1lt.le] at dx; linear_combination dx
    · zify at hm; linear_combination hm
  step with wideReduce_newton_loop p a1 a 0#usize (by simp) hva1 hinit as ⟨x1, hx1⟩
  step as ⟨a3, borrow, hb, hsub⟩
  rw [val_repeat_zero, zero_add, show 64 * 8 = 512 from rfl] at hsub
  apply Nat.mod_eq_zero_of_dvd
  obtain ⟨e, he⟩ := hx1
  apply Int.natCast_dvd_natCast.mp
  refine ⟨val p * borrow.val - e, ?_⟩
  zify at hsub
  push_cast
  linear_combination (val p : ℤ) * hsub - he

theorem wideReduce_row_digits_eq : wide.ROW_DIGITS = 8#usize := by unfold wide.ROW_DIGITS; rfl

theorem wideReduce_add_step_math (Vt Vt' T C S x y o c c' B D : Nat)
    (hset : Vt' + x * (B * D) = Vt + o * (B * D)) (hinv : Vt + c * (B * D) = T + B * (S + C))
    (hs : o + 2^64 * c' = x + y + c) :
    Vt' + c' * (B * D * 2^64) = T + B * (S + y * D + C) := by
  zify at hset hinv hs ⊢
  linear_combination hset + hinv + B * D * hs

/-- The carry chain that adds a block's accumulator into words `block + N` to `block + N + 7`. -/
theorem wideReduce_add_loop {N W : Std.Usize} (t : Array Std.U64 W) (carry : Std.U64)
    (block : Std.Usize) (acc : Array Std.U64 8#usize) (word : Std.Usize)
    (hb : block.val + N.val + 8 ≤ W.val) (hw : word.val ≤ 8) (hc : carry.val ≤ 1) (T C : Nat)
    (hinv : val t + carry.val * 2^(64*(block.val + N.val + word.val))
      = T + 2^(64*(block.val + N.val)) * (limbSum acc.val word.val + C)) :
    wide.reduce_loop0_loop0 N t carry block acc word ⦃ r => r.2.val ≤ 1 ∧
      val r.1 + r.2.val * 2^(64*(block.val + N.val + 8))
        = T + 2^(64*(block.val + N.val)) * (val acc + C) ⦄ := by
  unfold wide.reduce_loop0_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U64 W × Std.U64 × Std.Usize) => 8 - x.2.2.val)
    (fun x => x.2.2.val ≤ 8 ∧ x.2.1.val ≤ 1 ∧
      val x.1 + x.2.1.val * 2^(64*(block.val + N.val + x.2.2.val))
        = T + 2^(64*(block.val + N.val)) * (limbSum acc.val x.2.2.val + C))
  · rintro ⟨t, carry, word⟩ ⟨hw, hc, hinv⟩
    simp only at hw hc hinv ⊢
    unfold wide.reduce_loop0_loop0.body
    rw [wideReduce_row_digits_eq]
    split
    · step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, carry1, hs, hc1⟩
      step as ⟨i5, hi5⟩
      step as ⟨a, ha⟩
      step as ⟨word1, hword1⟩
      refine ⟨by scalar_tac, hc1, ?_, by scalar_tac⟩
      have hk : i5.val = block.val + N.val + word.val := by scalar_tac
      have hlen : i5.val < t.val.length := by simp; scalar_tac
      have e2 : i2.val = (t.val.getD i5.val 0#u64).val := by
        rw [hi2, getElem_eq_getD, hi1, hk, ← hi, hi]
      have e3 : i3.val = (acc.val.getD word.val 0#u64).val := by rw [hi3, getElem_eq_getD]
      have hset := wideReduce_limbSum_set t.val i5.val W.val i4 (by scalar_tac) hlen
      rw [← e2] at hset
      unfold val at hinv ⊢
      rw [ha, Array.set_val_eq, show word1.val = word.val + 1 by scalar_tac, limbSum_succ acc.val, ← e3]
      have p1 : 2^(64*(block.val + N.val + (word.val + 1)))
          = 2^(64*(block.val + N.val)) * 2^(64*word.val) * 2^64 := by
        rw [← pow_add, ← pow_add, show 64*(block.val + N.val + (word.val + 1))
          = 64*(block.val + N.val) + 64*word.val + 64 by ring]
      have p2 : 2^(64*(block.val + N.val + word.val))
          = 2^(64*(block.val + N.val)) * 2^(64*word.val) := by
        rw [← pow_add, show 64*(block.val + N.val + word.val)
          = 64*(block.val + N.val) + 64*word.val by ring]
      rw [p1]
      rw [p2] at hinv
      rw [show 2^(64*i5.val) = 2^(64*(block.val + N.val)) * 2^(64*word.val) by rw [hk, p2]] at hset
      exact wideReduce_add_step_math _ _ _ _ _ _ _ _ _ _ _ _ hset hinv hs
    · have : word.val = 8 := by scalar_tac
      rw [WP.spec_ok]
      rw [this] at hinv
      exact ⟨hc, hinv⟩
  · exact ⟨hw, hc, hinv⟩

/-- The multiple `q = a inv mod 2^512` of `p` clears `a` modulo `2^512`. -/
theorem wideReduce_clear (a inv q P Plow Ph K : Nat) (hq : q = a * inv % K)
    (hP : P = Plow + K * Ph) (hinv : (Plow * inv + 1) % K = 0) : K ∣ a + q * P := by
  obtain ⟨m, hm⟩ : K ∣ Plow * inv + 1 := Nat.dvd_of_mod_eq_zero hinv
  have hd := Nat.div_add_mod (a * inv) K
  rw [← hq] at hd
  refine (Nat.dvd_add_right (dvd_mul_right K ((a * inv / K) * P))).mp ⟨a * m + a * inv * Ph, ?_⟩
  zify at hd hm hP ⊢
  linear_combination (P : ℤ) * hd + (a : ℤ) * hm + (a * inv : ℤ) * hP

/-- The words a block clears are zero: they are a multiple of `2^(64 (b + 8))` below it. -/
theorem wideReduce_low_zero (L H a Hb q P c c' B K E T2 Tb : Nat) (hK : K ∣ a + q * P)
    (hL : L < B * K) (h2 : T2 = L + B * K * H) (hb : Tb = B * a + B * K * Hb)
    (h : T2 + c' * (B * K * E * K) = Tb + B * q * P + B * K * E * c) : L = 0 := by
  obtain ⟨m, hm⟩ := hK
  have e : L + B * K * (H + c' * E * K) = B * K * (m + Hb + E * c) := by
    subst h2 hb
    zify at h hm ⊢
    linear_combination h + (B : ℤ) * hm
  have hd : B * K ∣ L := (Nat.dvd_add_left (dvd_mul_right (B * K) _)).mp (e ▸ dvd_mul_right _ _)
  exact Nat.eq_zero_of_dvd_of_lt hd hL

theorem wideReduce_q_bound (Q B q K : Nat) (hQ : Q < B) (hq : q < K) : Q + B * q < B * K := by
  have : B * (q + 1) ≤ B * K := Nat.mul_le_mul_left B hq
  rw [Nat.mul_succ] at this
  omega

theorem wideReduce_block_value (T0 Tb T1 T2 A P Q q c c' X Y Bv : Nat)
    (hval : Tb + c * X = T0 + Q * P) (hrow : T1 + X * A = Tb + Bv * q * P)
    (hadd : T2 + c' * Y = T1 + X * (A + c)) :
    T2 + c' * Y = T0 + (Q + Bv * q) * P ∧ T2 + c' * Y = Tb + Bv * q * P + X * c := by
  constructor
  · zify at hval hrow hadd ⊢
    linear_combination hadd + hrow + hval
  · zify at hval hrow hadd ⊢
    linear_combination hadd + hrow

theorem wideReduce_blocks_loop {N W : Std.Usize} (t0 : Array Std.U64 W) (p : Array Std.U64 N)
    (inv : Array Std.U64 8#usize) (h8 : N.val % 8 = 0) (hN : 8 ≤ N.val) (hW : W.val = 2 * N.val)
    (hinv : (words p.val 0 8 * val inv + 1) % 2^512 = 0)
    (t : Array Std.U64 W) (carry : Std.U64) (block : Std.Usize)
    (hb : block.val ≤ N.val) (hb8 : block.val % 8 = 0) (hc : carry.val ≤ 1)
    (hz : limbSum t.val block.val = 0)
    (hQ : ∃ Q, Q < 2^(64*block.val) ∧
      val t + carry.val * 2^(64*(block.val + N.val)) = val t0 + Q * val p) :
    wide.reduce_loop0 t p inv carry block ⦃ r => r.1.val ≤ 1 ∧ limbSum r.2.val N.val = 0 ∧
      ∃ Q, Q < R N ∧ val r.2 + r.1.val * 2^(64*W.val) = val t0 + Q * val p ⦄ := by
  have hPsplit : val p = words p.val 0 8 + 2^512 * words p.val 8 (N.val - 8) := by
    unfold val words
    rw [List.drop_zero, ← wideReduce_limbSum_split, show 8 + (N.val - 8) = N.val by omega]
  unfold wide.reduce_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U64 W × Std.U64 × Std.Usize) => N.val - x.2.2.val)
    (fun x => x.2.2.val ≤ N.val ∧ x.2.2.val % 8 = 0 ∧ x.2.1.val ≤ 1 ∧
      limbSum x.1.val x.2.2.val = 0 ∧ ∃ Q, Q < 2^(64*x.2.2.val) ∧
        val x.1 + x.2.1.val * 2^(64*(x.2.2.val + N.val)) = val t0 + Q * val p)
  · rintro ⟨t, carry, block⟩ ⟨hb, hb8, hc, hz, Q, hQ, hval⟩
    simp only at hb hb8 hc hz hQ hval ⊢
    unfold wide.reduce_loop0.body
    split
    · have hb8' : block.val + 8 ≤ N.val := by scalar_tac
      step with wide_digits_spec t block (by scalar_tac) as ⟨a, ha, _⟩
      step with wide_low_product_spec a inv as ⟨q, hq⟩
      step with wide_row_spec t block p q 0#usize (Array.repeat 8#usize 0#u64) (by scalar_tac)
        (by simp) as ⟨acc, t1, hrow, _⟩
      simp only [add_zero, val_repeat_zero, mul_zero, limbSum_zero, Nat.sub_zero,
        limbSum_eq_val] at hrow
      step with wideReduce_add_loop (N := N) t1 carry block acc 0#usize (by scalar_tac) (by simp) hc
        (val t1) carry.val (by simp [limbSum_zero]; ring) as ⟨t2, carry1, hc1, hadd⟩
      rw [wideReduce_row_digits_eq]
      step as ⟨block1, hblock1⟩
      rw [hblock1]
      have pX : 2^(64*(block.val + N.val)) = 2^(64*block.val) * 2^512 * 2^(64*(N.val - 8)) := by
        rw [← pow_add, ← pow_add, show 64*(block.val + N.val) = 64*block.val + 512 + 64*(N.val - 8)
          by omega]
      have pY : 2^(64*(block.val + N.val + 8))
          = 2^(64*block.val) * 2^512 * 2^(64*(N.val - 8)) * 2^512 := by
        rw [← pow_add, ← pow_add, ← pow_add, show 64*(block.val + N.val + 8)
          = 64*block.val + 512 + 64*(N.val - 8) + 512 by omega]
      have pB : 2^(64*(block.val + 8)) = 2^(64*block.val) * 2^512 := by
        rw [← pow_add, show 64*(block.val + 8) = 64*block.val + 512 by omega]
      have pY' : 2^(64*(block.val + 8 + N.val)) = 2^(64*(block.val + N.val + 8)) := by
        rw [show block.val + 8 + N.val = block.val + N.val + 8 by omega]
      obtain ⟨v1, v2⟩ := wideReduce_block_value _ _ _ _ _ _ _ _ _ _ _ _ _ hval hrow hadd
      have s2 := wideReduce_limbSum_split t2.val (block.val + 8) (W.val - (block.val + 8))
      rw [show block.val + 8 + (W.val - (block.val + 8)) = W.val by omega, pB] at s2
      have sb := wideReduce_limbSum_split t.val (block.val + 8) (W.val - (block.val + 8))
      rw [show block.val + 8 + (W.val - (block.val + 8)) = W.val by omega, pB] at sb
      have sb8 := wideReduce_limbSum_split t.val block.val 8
      rw [hz, zero_add] at sb8
      have hclear := wideReduce_clear (val a) (val inv) (val q) (val p) (words p.val 0 8)
        (words p.val 8 (N.val - 8)) (2^512) hq hPsplit hinv
      have hlow := wideReduce_low_zero (limbSum t2.val (block.val + 8)) _ (val a) _ (val q) (val p)
        carry.val carry1.val (2^(64*block.val)) (2^512) (2^(64*(N.val - 8))) (val t2) (val t)
        hclear (by rw [← pB]; exact limbSum_lt _ _) s2
        (by rw [ha]; unfold val; rw [sb, sb8]; rfl) (by rw [← pY, ← pX]; exact v2)
      refine ⟨by scalar_tac, by scalar_tac, hc1, hlow, ⟨Q + 2^(64*block.val) * val q, ?_, ?_⟩,
        by scalar_tac⟩
      · rw [pB]
        exact wideReduce_q_bound _ _ _ _ hQ (val_lt q)
      · rw [pY']
        exact v1
    · have : block.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      rw [this] at hz hQ hval
      refine ⟨hc, hz, Q, hQ, ?_⟩
      rw [hW, show 2 * N.val = N.val + N.val by ring]
      exact hval
  · exact ⟨hb, hb8, hc, hz, hQ⟩

/-- **`reduce`**: adds the multiple `Q p` of `p` that clears the low `N` words of `t`, with the
carry out of the top word. -/
theorem wide_reduce_spec {N W : Std.Usize} (t : Array Std.U64 W) (p : Array Std.U64 N)
    (inv : Array Std.U64 8#usize) (h8 : N.val % 8 = 0) (hN : 8 ≤ N.val) (hW : W.val = 2 * N.val)
    (hinv : (words p.val 0 8 * val inv + 1) % 2^512 = 0) :
    wide.reduce t p inv ⦃ r => r.1.val ≤ 1 ∧ limbSum r.2.val N.val = 0 ∧
      ∃ Q, Q < R N ∧ val r.2 + r.1.val * 2^(64*W.val) = val t + Q * val p ⦄ := by
  unfold wide.reduce
  rw [wideReduce_row_digits_eq]
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok]
  step
  step as ⟨i, hi⟩
  step
  exact wideReduce_blocks_loop t p inv h8 hN hW hinv t 0#u64 0#usize (by simp) (by simp)
    (by simp) (by simp [limbSum_zero]) ⟨0, by simp, by simp⟩

theorem wideReduce_upper_less_loop_spec {N W : Std.Usize} (t : Array Std.U64 W)
    (p : Array Std.U64 N) (hW : W.val = 2 * N.val) (i : Std.Usize) (hi : i.val ≤ N.val)
    (heq : ∀ j, i.val ≤ j → j < N.val → t.val.getD (N.val + j) 0#u64 = p.val.getD j 0#u64) :
    wide.upper_less_loop t p i ⦃ r => r = decide (words t.val N.val N.val < val p) ⦄ := by
  unfold wide.upper_less_loop
  apply loop.spec_decr_nat (fun (x : Std.Usize) => x.val)
    (fun x => x.val ≤ N.val ∧
      ∀ j, x.val ≤ j → j < N.val → t.val.getD (N.val + j) 0#u64 = p.val.getD j 0#u64)
  · rintro i ⟨hi, heq⟩
    unfold wide.upper_less_loop.body
    split
    · step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have hk : i1.val < N.val := by scalar_tac
      have e3 : (t.val.getD (N.val + i1.val) 0#u64) = i3 := by
        rw [hi3, ← hi2, getElem_eq_getD]
      have e4 : (p.val.getD i1.val 0#u64) = i4 := by rw [hi4, getElem_eq_getD]
      split
      · rename_i hne
        step as ⟨i5, hi5⟩
        have hne' : i3.val ≠ i4.val := by
          intro h; simp [u64_ext h] at hne
        have ag := wideReduce_limbSum_agree (t.val.drop N.val) p.val (i1.val + 1) N.val
          (by omega) (fun j h1 h2 => by rw [words_getD]; exact heq j (by omega) h2)
        rw [limbSum_succ, limbSum_succ, words_getD, e3, e4] at ag
        have lu := limbSum_lt (t.val.drop N.val) i1.val
        have lp := limbSum_lt p.val i1.val
        unfold words val
        rw [hi5, ← hi3]
        apply decide_eq_decide.mpr
        constructor
        · intro h
          have h' : i3.val < i4.val := h
          have := wideReduce_lt_top _ (limbSum p.val i1.val) _ _ _ lu h'
          omega
        · intro h
          by_contra hc
          have hc' : ¬ i3.val < i4.val := hc
          have h' : i4.val < i3.val := by omega
          have := wideReduce_lt_top _ (limbSum (t.val.drop N.val) i1.val) _ _ _ lp h'
          omega
      · rename_i hne
        have h34 : i3 = i4 := u64_ext (by simpa using hne)
        rw [WP.spec_ok]
        refine ⟨by scalar_tac, fun j h1 h2 => ?_, by scalar_tac⟩
        rcases Nat.lt_or_ge j i.val with hj | hj
        · have : j = i1.val := by omega
          subst this
          rw [e3, e4, h34]
        · exact heq j hj h2
    · have : i.val = 0 := by scalar_tac
      have hup : words t.val N.val N.val = val p := by
        unfold words val
        apply limbSum_congr
        intro j hj
        rw [words_getD]
        exact heq j (by omega) hj
      rw [WP.spec_ok, hup]
      simp
  · exact ⟨hi, heq⟩

theorem wideReduce_upper_less_spec {N W : Std.Usize} (t : Array Std.U64 W) (p : Array Std.U64 N)
    (hW : W.val = 2 * N.val) :
    wide.upper_less t p ⦃ r => r = decide (words t.val N.val N.val < val p) ⦄ := by
  unfold wide.upper_less
  step as ⟨i, hi⟩
  step
  exact wideReduce_upper_less_loop_spec t p hW N (le_refl _) (fun j h1 h2 => by omega)

theorem wideReduce_finish_keep_loop {N W : Std.Usize} (t : Array Std.U64 W) (p : Array Std.U64 N)
    (hW : W.val = 2 * N.val) (out : Array Std.U64 N) (borrow : Std.U64) (i : Std.Usize)
    (hi : i.val ≤ N.val) (hinv : limbSum out.val i.val = words t.val N.val i.val) :
    wide.finish_loop t p true out borrow i ⦃ r => val r = words t.val N.val N.val ⦄ := by
  unfold wide.finish_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.U64 × Std.Usize) => N.val - x.2.2.val)
    (fun x => x.2.2.val ≤ N.val ∧ limbSum x.1.val x.2.2.val = words t.val N.val x.2.2.val)
  · rintro ⟨out, borrow, i⟩ ⟨hi, hinv⟩
    simp only at hi hinv ⊢
    unfold wide.finish_loop.body
    split
    · simp only [↓reduceIte]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨a, ha⟩
      step as ⟨i3, hi3⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hlen : i.val < out.val.length := by simp; scalar_tac
      rw [ha, Array.set_val_eq, show i3.val = i.val + 1 by scalar_tac, limbSum_set _ _ _ hlen, hinv]
      unfold words
      rw [limbSum_succ, words_getD, hi2, getElem_eq_getD, hi1]
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      rw [this] at hinv
      exact hinv
  · exact ⟨hi, hinv⟩

theorem wideReduce_finish_sub_loop {N W : Std.Usize} (t : Array Std.U64 W) (p : Array Std.U64 N)
    (hW : W.val = 2 * N.val) (out : Array Std.U64 N) (borrow : Std.U64) (i : Std.Usize)
    (hi : i.val ≤ N.val) (hc : borrow.val ≤ 1)
    (hinv : limbSum out.val i.val + limbSum p.val i.val
      = words t.val N.val i.val + borrow.val * 2^(64*i.val)) :
    wide.finish_loop t p false out borrow i ⦃ r => ∃ b : Nat, b ≤ 1 ∧
      val r + val p = words t.val N.val N.val + b * R N ⦄ := by
  unfold wide.finish_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.U64 × Std.Usize) => N.val - x.2.2.val)
    (fun x => x.2.2.val ≤ N.val ∧ x.2.1.val ≤ 1 ∧
      limbSum x.1.val x.2.2.val + limbSum p.val x.2.2.val
        = words t.val N.val x.2.2.val + x.2.1.val * 2^(64*x.2.2.val))
  · rintro ⟨out, borrow, i⟩ ⟨hi, hc, hinv⟩
    simp only at hi hc hinv ⊢
    unfold wide.finish_loop.body
    split
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨x, hs, hb2⟩
      obtain ⟨i4, borrow2⟩ := x
      simp only at hs hb2 ⊢
      step as ⟨a, ha⟩
      step as ⟨i5, hi5⟩
      refine ⟨by scalar_tac, hb2, ?_, by scalar_tac⟩
      have hlen : i.val < out.val.length := by simp; scalar_tac
      rw [ha, Array.set_val_eq, show i5.val = i.val + 1 by scalar_tac, limbSum_set _ _ _ hlen,
        limbSum_succ p.val]
      have e2 : i2.val = (t.val.getD (N.val + i.val) 0#u64).val := by
        rw [hi2, getElem_eq_getD, hi1]
      have e3 : i3.val = (p.val.getD i.val 0#u64).val := by rw [hi3, getElem_eq_getD]
      unfold words at hinv ⊢
      rw [limbSum_succ, words_getD, ← e2, ← e3]
      rw [pow_succ_limb]
      have h2 := congrArg (· * 2^(64*i.val)) hs
      simp only [add_mul] at h2
      linarith
    · have : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨borrow.val, hc, ?_⟩
      rw [this] at hinv
      exact hinv
  · exact ⟨hi, hc, hinv⟩

theorem wideReduce_finish_math (r P U b c K : Nat) (hr : r < K) (hU : U < K)
    (hb : b ≤ 1) (hc : c ≤ 1) (hlt : U + c * K < 2 * P) (hge : P ≤ U + c * K)
    (h : r + P = U + b * K) : r = (U + c * K) % P := by
  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  interval_cases b <;> interval_cases c <;> omega

/-- **`finish`**: the upper `N` words of `t` with the carry `top` above them, less `p` once
if they reach it, for a value below `2p`. -/
theorem wide_finish_spec {N W : Std.Usize} (t : Array Std.U64 W) (top : Std.U64) (p : Array Std.U64 N)
    (hW : W.val = 2 * N.val) (htop : top.val ≤ 1)
    (hlt : words t.val N.val N.val + top.val * R N < 2 * val p) :
    wide.finish t top p ⦃ r => val r = (words t.val N.val N.val + top.val * R N) % val p ⦄ := by
  unfold wide.finish
  step as ⟨i, hi⟩
  step
  have hP : val p < R N := val_lt p
  have hU : words t.val N.val N.val < R N := limbSum_lt _ _
  have hsub : ∀ keep : Bool, keep = false → val p ≤ words t.val N.val N.val + top.val * R N →
      wide.finish_loop t p keep (Array.repeat N 0#u64) 0#u64 0#usize ⦃ r =>
        val r = (words t.val N.val N.val + top.val * R N) % val p ⦄ := by
    rintro keep rfl hge
    step with wideReduce_finish_sub_loop t p hW _ 0#u64 0#usize (by simp) (by simp)
      (by simp [limbSum_zero, words]) as ⟨r, b, hb, hr⟩
    exact wideReduce_finish_math _ _ _ _ _ _ (val_lt r) hU hb htop hlt hge hr
  by_cases htop0 : top = 0#u64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true htop0)]
    step with wideReduce_upper_less_spec t p hW as ⟨keep, hkeep⟩
    have ht0 : top.val = 0 := by rw [htop0]; rfl
    by_cases hlt' : words t.val N.val N.val < val p
    · have hk : keep = true := by rw [hkeep]; simp [hlt']
      subst hk
      step with wideReduce_finish_keep_loop t p hW _ 0#u64 0#usize (by simp)
        (by simp [limbSum_zero, words]) as ⟨r, hr⟩
      rw [hr, ht0, zero_mul, add_zero, Nat.mod_eq_of_lt hlt']
    · have hk : keep = false := by rw [hkeep]; simp [hlt']
      exact hsub keep hk (by omega)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false htop0)]
    have ht1 : top.val = 1 := by
      have : top.val ≠ 0 := fun h => htop0 (u64_ext h)
      omega
    simp only [bind_ok]
    exact hsub false rfl (by rw [ht1]; omega)

theorem wideReduce_mont_bound (U c Rr A B Q P : Nat) (hA : A < P) (hB : B < Rr) (hQ : Q < Rr)
    (key : Rr * (U + c * Rr) = A * B + Q * P) : U + c * Rr < 2 * P := by
  have h1 : A * B < P * Rr := Nat.mul_lt_mul'' hA hB
  have h2 : Q * P < Rr * P := Nat.mul_lt_mul_of_pos_right hQ (by omega)
  have h3 : Rr * (U + c * Rr) < Rr * (2 * P) := by
    rw [key]
    calc A * B + Q * P < P * Rr + Rr * P := by omega
      _ = Rr * (2 * P) := by ring
  exact Nat.lt_of_mul_lt_mul_left h3

/-- `reduce` then `finish` on a product `A B` with `A < p` and `B < R` is Montgomery's
product. -/
theorem wideReduce_reduce_finish {N W : Std.Usize} (t : Array Std.U64 W) (p : Array Std.U64 N)
    (inv : Array Std.U64 8#usize) (h8 : N.val % 8 = 0) (hN : 8 ≤ N.val) (hW : W.val = 2 * N.val)
    (hinv : (words p.val 0 8 * val inv + 1) % 2^512 = 0) (A B : Nat) (ht : val t = A * B)
    (hA : A < val p) (hB : B < R N) :
    (do
      let (top, t1) ← wide.reduce t p inv
      wide.finish t1 top p) ⦃ r => val r < val p ∧ val r * R N % val p = A * B % val p ⦄ := by
  step with wide_reduce_spec t p inv h8 hN hW hinv as ⟨top, t1, htop, hz, Q, hQ, hval⟩
  have hsplit := wideReduce_limbSum_split t1.val N.val N.val
  rw [show N.val + N.val = W.val by omega, hz, zero_add] at hsplit
  have key : R N * (words t1.val N.val N.val + top.val * R N) = A * B + Q * val p := by
    rw [← ht, ← hval]
    unfold val R words
    rw [hsplit, hW, show 64 * (2 * N.val) = 64 * N.val + 64 * N.val by ring, pow_add]
    ring
  have hlt := wideReduce_mont_bound _ _ _ _ _ _ _ hA hB hQ key
  step with wide_finish_spec t1 top p hW htop hlt as ⟨r, hr⟩
  refine ⟨hr ▸ Nat.mod_lt _ (by omega), ?_⟩
  rw [hr, Nat.mod_mul_mod, mul_comm, key, Nat.add_mul_mod_self_right]

/-- **`mont_mul`** is Montgomery's product `a b R^-1 mod p`, as `public_mul_spec` states it. -/
theorem wide_mont_mul_spec {N : Std.Usize} (W : Std.Usize) (a b p : Array Std.U64 N)
    (inv : Array Std.U64 8#usize) (h8 : N.val % 8 = 0) (hN : 8 ≤ N.val) (hW : W.val = 2 * N.val)
    (hinv : (words p.val 0 8 * val inv + 1) % 2^512 = 0) (ha : val a < val p) :
    wide.mont_mul W a b p inv ⦃ r => val r < val p ∧ val r * R N % val p = val a * val b % val p ⦄ := by
  unfold wide.mont_mul
  step with wide_product_spec W a b h8 hW as ⟨t, ht⟩
  exact wideReduce_reduce_finish t p inv h8 hN hW hinv _ _ ht ha (val_lt b)

/-- **`mont_square`** is `public_mul_spec`'s statement with `b = a`. -/
theorem wide_mont_square_spec {N : Std.Usize} (W : Std.Usize) (a p : Array Std.U64 N)
    (inv : Array Std.U64 8#usize) (h8 : N.val % 8 = 0) (hN : 8 ≤ N.val) (hW : W.val = 2 * N.val)
    (hinv : (words p.val 0 8 * val inv + 1) % 2^512 = 0) (ha : val a < val p) :
    wide.mont_square W a p inv ⦃ r => val r < val p ∧ val r * R N % val p = val a * val a % val p ⦄ := by
  unfold wide.mont_square
  step with wide_square_spec W a h8 hW as ⟨t, ht⟩
  exact wideReduce_reduce_finish t p inv h8 hN hW hinv _ _ ht ha (val_lt a)

end ecc_field
