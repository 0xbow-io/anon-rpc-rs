/-
The loops of `src/mont.rs` for every limb count `N`, proven on the extracted code: the single
conditional subtraction (`reduce_once`), addition modulo `p`, the subtraction's loop path, and
the rounds of the Montgomery multiplication by coarsely integrated operand scanning (`mul_round`
and the `mul` loop). `Mont.lean` puts them together with the six-limb straight-line code.

Every statement is about the values of the limb arrays (`val`, `Value.lean`) and `R = 2^(64 N)`.
-/
import EccField.Proofs.Limbs

open Aeneas Aeneas.Std Result

namespace ecc_field

/-- Montgomery's radix `R = 2^(64 N)` at `N` limbs. -/
def R (N : Std.Usize) : Nat := 2^(64*N.val)

/-- `inv = -p^-1 mod 2^64`: `p inv + 1` is a multiple of `2^64`. -/
def NegInv (P : Nat) (inv : Std.U64) : Prop := (P * inv.val + 1) % 2^64 = 0

theorem limbSum_one (l : List Std.U64) : limbSum l 1 = (l.getD 0 0#u64).val := by
  simp [limbSum_succ, limbSum_zero]

/-- The low word of a value of at least one limb is its lowest limb. -/
theorem limbSum_mod_word (l : List Std.U64) (k : Nat) (hk : 1 ≤ k) :
    limbSum l k % 2^64 = (l.getD 0 0#u64).val := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · rw [limbSum_one, Nat.mod_eq_of_lt (u64_lt _)]
    · rw [limbSum_succ, ← ih hk']
      have : 2^64 ∣ 2^(64*k) := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨c, hc⟩ := this
      rw [hc, show (l.getD k 0#u64).val * (2^64 * c) = 2^64 * ((l.getD k 0#u64).val * c) by ring,
        Nat.add_mul_mod_self_left]

theorem val_mod_word {N : Std.Usize} (a : Array Std.U64 N) (hN : 0 < N.val) :
    val a % 2^64 = (a.val.getD 0 0#u64).val := limbSum_mod_word _ _ hN

/-- Montgomery's quotient digit: with `inv = -p0^-1 mod 2^64`, adding `(t0 inv mod 2^64) p0` to
`t0` clears the low word. -/
theorem digit_clears (t0 p0 inv : Nat) (hinv : (p0 * inv + 1) % 2^64 = 0) :
    (t0 + (t0 * inv % 2^64) * p0) % 2^64 = 0 := by
  have h1 : t0 + (t0 * inv % 2^64) * p0 ≡ t0 + t0 * inv * p0 [MOD 2^64] :=
    Nat.ModEq.add_left _ (Nat.ModEq.mul_right _ (Nat.mod_modEq _ _))
  rw [h1, show t0 + t0 * inv * p0 = t0 * (p0 * inv + 1) by ring, Nat.mul_mod, hinv,
    Nat.mul_zero, Nat.zero_mod]

theorem neg_inv_word {N : Std.Usize} (p : Array Std.U64 N) (inv : Std.U64) (hN : 0 < N.val)
    (h : NegInv (val p) inv) : ((p.val.getD 0 0#u64).val * inv.val + 1) % 2^64 = 0 := by
  unfold NegInv at h
  rw [← val_mod_word p hN, ← h, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
    ← Nat.add_mod]

theorem or_bits (a b : Std.U64) (ha : a.val ≤ 1) (hb : b.val ≤ 1) :
    (a ||| b).val ≤ 1 ∧ ((a ||| b).val = 0 ↔ a.val = 0 ∧ b.val = 0) := by
  rw [UScalar.val_or]
  refine ⟨?_, Nat.or_eq_zero_iff⟩
  have := Nat.or_lt_two_pow (n := 1) (by simp; omega) (by simp; omega) (x := a.val) (y := b.val)
  simp at this; omega

theorem xor_one_bit (a : Std.U64) (ha : a.val ≤ 1) : (a ^^^ 1#u64).val = 1 - a.val := by
  rw [UScalar.val_xor]
  interval_cases h : a.val <;> simp

/-- `reduce_once`: a value `t + top R` below `2p` modulo `p`. -/
@[step] theorem reduce_once_spec {N : Std.Usize} (t : Array Std.U64 N) (top : Std.U64)
    (p : Array Std.U64 N) (htop : top.val ≤ 1) (_hp : 0 < val p)
    (hlt : val t + top.val * R N < 2 * val p) :
    mont.reduce_once t top p ⦃ r => val r = (val t + top.val * R N) % val p ⦄ := by
  unfold mont.reduce_once
  have hpR := val_lt p
  have htR := val_lt t
  simp only [R] at hlt ⊢
  generalize hW : 2^(64*N.val) = W at hpR htR hlt ⊢
  step as ⟨d, br, hbr, hd⟩
  have hdR := val_lt d
  rw [hW] at hd hdR
  step as ⟨x, hx1, _⟩
  have hx : x.val = 1 - br.val := by rw [hx1]; exact xor_one_bit br hbr
  step as ⟨o, ho1, _⟩
  have ho := or_bits top x htop (by omega)
  rw [← ho1] at ho
  step as ⟨c, hc1, hc2⟩
  step with select_spec t d c hc1 as ⟨r, hr⟩
  have hbr_iff : br.val = 1 ↔ val t < val p := by
    rcases (by omega : br.val = 0 ∨ br.val = 1) with h | h <;> rw [h] at hd ⊢ <;> omega
  have hcz : c.val = 0 ↔ (top.val = 0 ∧ br.val = 1) := by rw [hc2, ho.2, hx]; omega
  rw [hr]
  rcases (by omega : top.val = 0 ∨ top.val = 1) with ht | ht <;>
    rcases (by omega : br.val = 0 ∨ br.val = 1) with hb | hb <;>
    simp only [ht, hb, zero_mul, one_mul, add_zero] at hd hcz hbr_iff hlt ⊢
  · have : c.val ≠ 0 := by rw [ne_eq, hcz]; omega
    rw [ite_eq_right this, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have : c.val = 0 := by simp [hcz]
    rw [ite_eq_left this, Nat.mod_eq_of_lt (by simpa using hbr_iff)]
  · omega
  · have : c.val ≠ 0 := by rw [ne_eq, hcz]; omega
    rw [ite_eq_right this, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- `add_mod`: `a + b mod p` for `a` and `b` below `p`. -/
@[step] theorem add_mod_spec {N : Std.Usize} (a b p : Array Std.U64 N) (hp : 0 < val p)
    (ha : val a < val p) (hb : val b < val p) :
    mont.add_mod a b p ⦃ r => val r = (val a + val b) % val p ⦄ := by
  unfold mont.add_mod
  step as ⟨s, c, hc, hs⟩
  step with reduce_once_spec s c p hc hp (by unfold R; omega) as ⟨r, hr⟩
  unfold R at hr
  rw [hr, hs]

/-- The loop path of `sub_mod`: `a - b mod p` for `a` and `b` below `p`. -/
theorem sub_mod_loop_path {N : Std.Usize} (a b p : Array Std.U64 N) (hp : 0 < val p)
    (ha : val a < val p) (hb : val b < val p) :
    (do
      let (difference, borrow) ← limbs.sub a b
      let a1 := Array.repeat N 0#u64
      let i ← limbs.mask_of_bit borrow
      let correction ← limbs.select a1 p i
      let (a2, _) ← limbs.add difference correction
      ok a2 : Result (Array Std.U64 N)) ⦃ r => val r = (val a + val p - val b) % val p ⦄ := by
  have hpR := val_lt p
  step as ⟨d, br, hbr, hd⟩
  step as ⟨c, hc1, hc2⟩
  step as ⟨k, hk⟩
  step as ⟨s, carry, hcarry, hs⟩
  rw [val_repeat_zero] at hk
  have hsR := val_lt s
  have hdR := val_lt d
  rcases (by omega : br.val = 0 ∨ br.val = 1) with hb0 | hb1
  · have : c.val = 0 := hc2.mpr hb0
    simp only [this, ↓reduceIte] at hk
    rw [hb0] at hd
    rw [hk] at hs
    have : val a ≥ val b := by omega
    rw [show val a + val p - val b = (val a - val b) + val p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    rcases (by omega : carry.val = 0 ∨ carry.val = 1) with h | h <;> rw [h] at hs <;> omega
  · have : c.val ≠ 0 := by rw [ne_eq, hc2]; omega
    simp only [this, ↓reduceIte] at hk
    rw [hb1] at hd
    rw [hk] at hs
    have hlt : val a < val b := by
      have := val_lt a; have := val_lt b
      by_contra; omega
    rw [Nat.mod_eq_of_lt (by omega)]
    rcases (by omega : carry.val = 0 ∨ carry.val = 1) with h | h <;> rw [h] at hs
    · omega
    · omega

/-! ## The multiplication's rounds -/

theorem mul_add_row_loop_spec {N : Std.Usize} (t a : Array Std.U64 N) (digit : Std.U64)
    (out : Array Std.U64 N) (carry : Std.U64) (j : Std.Usize) (hj : j.val ≤ N.val)
    (hinv : limbSum out.val j.val + carry.val * 2^(64*j.val)
      = limbSum t.val j.val + limbSum a.val j.val * digit.val) :
    mont.mul_add_row_loop t a digit out carry j ⦃ r =>
      val r.1 + r.2.val * R N = val t + val a * digit.val ⦄ := by
  unfold mont.mul_add_row_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.U64 × Std.Usize) => N.val - x.2.2.val)
    (fun x => x.2.2.val ≤ N.val ∧ limbSum x.1.val x.2.2.val + x.2.1.val * 2^(64*x.2.2.val)
      = limbSum t.val x.2.2.val + limbSum a.val x.2.2.val * digit.val)
  · rintro ⟨out, carry, j⟩ ⟨hj, hinv⟩
    simp only at hj hinv ⊢
    unfold mont.mul_add_row_loop.body
    split
    · step*
      have hlen : j.val < out.val.length := by simp; scalar_tac
      subst a1_post
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      simp only [Array.set_val_eq, j1_post, limbSum_set _ _ _ hlen, limbSum_succ]
      rw [i_post, i1_post, getElem_eq_getD, getElem_eq_getD] at i2_post
      rw [pow_succ_limb]
      have h2 := congrArg (· * 2^(64*j.val)) i2_post
      simp only [add_mul] at h2
      nlinarith
    · have : j.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      simp only [val, R, ← this]
      exact hinv
  · exact ⟨hj, hinv⟩

/-- `mul_add_row`: `t + a digit` over `N` limbs and the carry out. -/
@[step] theorem mul_add_row_spec {N : Std.Usize} (t a : Array Std.U64 N) (digit : Std.U64) :
    mont.mul_add_row t a digit ⦃ r => val r.1 + r.2.val * R N = val t + val a * digit.val ⦄ := by
  unfold mont.mul_add_row
  exact mul_add_row_loop_spec t a digit t 0#u64 0#usize (by simp) (by simp [limbSum_zero])

theorem reduce_row_loop_spec {N : Std.Usize} (t : Array Std.U64 N) (q : Std.U64)
    (p out : Array Std.U64 N) (carry : Std.U64) (j : Std.Usize) (d0 : Nat)
    (hj1 : 1 ≤ j.val) (hj : j.val ≤ N.val)
    (hinv : 2^64 * limbSum out.val (j.val - 1) + carry.val * 2^(64*j.val) + d0
      = limbSum t.val j.val + q.val * limbSum p.val j.val) :
    mont.reduce_row_loop t q p out carry j ⦃ r =>
      2^64 * limbSum r.1.val (N.val - 1) + r.2.val * R N + d0 = val t + q.val * val p ⦄ := by
  unfold mont.reduce_row_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.U64 × Std.Usize) => N.val - x.2.2.val)
    (fun x => 1 ≤ x.2.2.val ∧ x.2.2.val ≤ N.val ∧
      2^64 * limbSum x.1.val (x.2.2.val - 1) + x.2.1.val * 2^(64*x.2.2.val) + d0
        = limbSum t.val x.2.2.val + q.val * limbSum p.val x.2.2.val)
  · rintro ⟨out, carry, j⟩ ⟨hj1, hj, hinv⟩
    simp only at hj1 hj hinv ⊢
    unfold mont.reduce_row_loop.body
    split
    · step*
      have hlen : j.val - 1 < out.val.length := by simp; scalar_tac
      subst a_post
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have hj' : j1.val - 1 = (j.val - 1) + 1 := by scalar_tac
      rw [Array.set_val_eq, hj', i3_post, limbSum_set _ _ _ hlen,
        show j1.val = j.val + 1 by scalar_tac, limbSum_succ t.val, limbSum_succ p.val]
      rw [i_post, i1_post, getElem_eq_getD, getElem_eq_getD] at i2_post
      rw [pow_succ_limb]
      have e : 2^64 * 2^(64*(j.val - 1)) = 2^(64*j.val) := by
        rw [← pow_add]; congr 1; omega
      zify at i2_post hinv e ⊢
      linear_combination hinv + (2:Int)^(64*j.val) * i2_post + (i2.val : Int) * e
    · have : j.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      simp only [val, R, ← this]
      exact hinv
  · exact ⟨hj1, hj, hinv⟩

/-- `reduce_row`: `t + q p` shifted down one limb into the low `N - 1` limbs and the carry,
with the low word `d0` it drops. -/
@[step] theorem reduce_row_spec {N : Std.Usize} (t : Array Std.U64 N) (q : Std.U64)
    (p : Array Std.U64 N) (hN : 0 < N.val) :
    mont.reduce_row t q p ⦃ r =>
      2^64 * limbSum r.1.val (N.val - 1) + r.2.val * R N
        + ((t.val.getD 0 0#u64).val + q.val * (p.val.getD 0 0#u64).val) % 2^64
        = val t + q.val * val p ⦄ := by
  unfold mont.reduce_row
  step as ⟨t0, ht0⟩
  step as ⟨p0, hp0⟩
  step as ⟨lo, carry, hmac⟩
  apply reduce_row_loop_spec t q p t carry 1#usize _ (by simp) (by simp; omega)
  simp only [show (1#usize).val = 1 by rfl, Nat.sub_self, limbSum_zero, mul_zero, zero_add,
    limbSum_one, mul_one]
  rw [ht0, hp0, getElem_eq_getD, getElem_eq_getD] at hmac
  have := u64_lt lo
  omega

/-- One round of `mul`: `(t + top R + a digit + q p) / 2^64` for the `q` that clears the low
word, below `2p` again. -/
@[step] theorem mul_round_spec {N : Std.Usize} (t : Array Std.U64 N) (top : Std.U64)
    (a : Array Std.U64 N) (digit : Std.U64) (m : modulus.Modulus N) (hN : 0 < N.val)
    (hinv : NegInv (val m.p) m.inv) (_htop : top.val ≤ 1)
    (hlt : val t + top.val * R N < 2 * val m.p) (ha : val a < val m.p) :
    mont.mul_round t top a digit m ⦃ r => r.2.val ≤ 1 ∧ val r.1 + r.2.val * R N < 2 * val m.p ∧
      ∃ q, q < 2^64 ∧ 2^64 * (val r.1 + r.2.val * R N)
        = val t + top.val * R N + val a * digit.val + q * val m.p ⦄ := by
  unfold mont.mul_round
  have hpR := val_lt m.p
  have hR : R N = 2^64 * 2^(64*(N.val - 1)) := by
    unfold R; rw [← pow_add]; congr 1; omega
  step as ⟨t1, c1, h1⟩
  step as ⟨tl, th, h2, hth⟩
  step as ⟨t10, ht10⟩
  step as ⟨q, hq⟩
  step as ⟨t2, c2, h3⟩
  step as ⟨last, c3, h4, hc3⟩
  step as ⟨n1, hn1⟩
  step as ⟨t3, ht3⟩
  step as ⟨top', htop'⟩
  have hd0 : ((t1.val.getD 0 0#u64).val + q.val * (m.p.val.getD 0 0#u64).val) % 2^64 = 0 := by
    rw [hq, ht10, getElem_eq_getD, core.num.U64.wrapping_mul_val_eq, u64_size]
    exact digit_clears _ _ _ (neg_inv_word m.p m.inv hN hinv)
  rw [hd0, add_zero] at h3
  have hlen : n1.val < t2.val.length := by simp; scalar_tac
  have hv3 : val t3 = limbSum t2.val (N.val - 1) + last.val * 2^(64*(N.val - 1)) := by
    unfold val
    rw [ht3, Array.set_val_eq, hn1, ← limbSum_set _ _ _ (by simp; omega),
      Nat.sub_add_cancel (by omega)]
  rw [add_zero] at h2 h4
  have key : 2^64 * (val t3 + top'.val * R N)
      = val t + top.val * R N + val a * digit.val + q.val * val m.p := by
    rw [hv3, htop']
    zify at h1 h2 h3 h4 hR ⊢
    push_cast at h1 h2 h3 h4 hR ⊢
    linear_combination h3 + h1 + ((R N : Int)) * h2 + ((R N : Int)) * h4
      + (last.val : Int) * hR.symm
  have hq64 := u64_lt q
  have hd64 := u64_lt digit
  have hX : val t + top.val * R N + val a * digit.val + q.val * val m.p
      < 2^64 * (2 * val m.p) := by
    have e1 : val a * digit.val ≤ (val m.p - 1) * (2^64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have e2 : q.val * val m.p ≤ (2^64 - 1) * val m.p := Nat.mul_le_mul_right _ (by omega)
    have e3 : (val m.p - 1) * (2^64 - 1) + (2^64 - 1) * val m.p + 2 * val m.p
        ≤ 2^64 * (2 * val m.p) := by
      rcases Nat.eq_zero_or_pos (val m.p) with h | h
      · rw [h]; simp
      · obtain ⟨k, hk⟩ : ∃ k, val m.p = k + 1 := ⟨val m.p - 1, by omega⟩
        rw [hk]; simp only [Nat.add_sub_cancel]; ring_nf; omega
    omega
  have hlt' : val t3 + top'.val * R N < 2 * val m.p := by
    rw [← key] at hX
    exact Nat.lt_of_mul_lt_mul_left hX
  have hRp : val m.p < R N := hpR
  refine ⟨?_, hlt', q.val, hq64, key⟩
  by_contra hc
  have : 2 * R N ≤ top'.val * R N := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The `mul` loop: after round `k`, `2^(64 k) (acc + top R)` is `lhs (rhs mod 2^(64 k))` modulo
`p`, and the accumulator stays below `2p`. -/
theorem mul_loop_spec {N : Std.Usize} (lhs rhs : Array Std.U64 N) (m : modulus.Modulus N)
    (acc : Array Std.U64 N) (top : Std.U64) (round : Std.Usize) (hN : 0 < N.val)
    (hinv : NegInv (val m.p) m.inv) (ha : val lhs < val m.p) (hr : round.val ≤ N.val)
    (htop : top.val ≤ 1) (hlt : val acc + top.val * R N < 2 * val m.p)
    (hQ : ∃ Q, 2^(64*round.val) * (val acc + top.val * R N)
      = val lhs * limbSum rhs.val round.val + Q * val m.p) :
    mont.mul_loop lhs rhs m acc top round ⦃ r => r.2.val ≤ 1 ∧
      val r.1 + r.2.val * R N < 2 * val m.p ∧
      ∃ Q, R N * (val r.1 + r.2.val * R N) = val lhs * val rhs + Q * val m.p ⦄ := by
  unfold mont.mul_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.U64 N × Std.U64 × Std.Usize) => N.val - x.2.2.val)
    (fun x => x.2.2.val ≤ N.val ∧ x.2.1.val ≤ 1 ∧ val x.1 + x.2.1.val * R N < 2 * val m.p ∧
      ∃ Q, 2^(64*x.2.2.val) * (val x.1 + x.2.1.val * R N)
        = val lhs * limbSum rhs.val x.2.2.val + Q * val m.p)
  · rintro ⟨acc, top, round⟩ ⟨hr, htop, hlt, Q, hQ⟩
    simp only at hr htop hlt hQ ⊢
    unfold mont.mul_loop.body
    split
    · step as ⟨digit, hdigit⟩
      step with mul_round_spec acc top lhs digit m hN hinv htop hlt ha as
        ⟨r, top1, hr1, hr2, q, hq, hkey⟩
      step as ⟨round1, hround1⟩
      refine ⟨by scalar_tac, hr1, hr2, ⟨Q + 2^(64*round.val) * q, ?_⟩, by scalar_tac⟩
      rw [hround1, limbSum_succ, ← getElem_eq_getD _ _ (by simp; scalar_tac), ← hdigit,
        pow_succ_limb, mul_assoc, hkey]
      zify at hQ ⊢
      linear_combination hQ
    · have : round.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨htop, hlt, Q, ?_⟩
      simp only [R, val]
      rw [this] at hQ
      exact hQ
  · exact ⟨hr, htop, hlt, hQ⟩

/-- The loop path of `mul`: Montgomery's product `lhs rhs / R mod p`, below `p`. -/
theorem mul_loop_path {N : Std.Usize} (lhs rhs : Array Std.U64 N) (m : modulus.Modulus N)
    (hN : 0 < N.val) (hinv : NegInv (val m.p) m.inv) (ha : val lhs < val m.p) :
    (do
      let acc := Array.repeat N 0#u64
      let (acc1, top) ← mont.mul_loop lhs rhs m acc 0#u64 0#usize
      mont.reduce_once acc1 top m.p : Result (Array Std.U64 N)) ⦃ r =>
        val r < val m.p ∧ val r * R N % val m.p = val lhs * val rhs % val m.p ⦄ := by
  have hp : 0 < val m.p := by omega
  step with mul_loop_spec lhs rhs m (Array.repeat N 0#u64) 0#u64 0#usize hN hinv ha (by simp)
    (by simp) (by simp [val_repeat_zero]; omega) ⟨0, by simp [val_repeat_zero, limbSum_zero]⟩
    as ⟨acc, top, htop, hlt, Q, hQ⟩
  step with reduce_once_spec acc top m.p htop hp hlt as ⟨r, hr⟩
  refine ⟨by rw [hr]; exact Nat.mod_lt _ hp, ?_⟩
  rw [hr, Nat.mod_mul_mod, mul_comm, hQ, Nat.add_mul_mod_self_right]

end ecc_field
