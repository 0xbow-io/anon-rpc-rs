/-
`src/public.rs`: arithmetic modulo an odd modulus that arrives at run time. `public::mul` is
Montgomery's product `a b R^-1 mod p` like `mont::mul`, by rounds that fold the product and the
reduction into one pass, two digits at a time (`mul_round_pair`) and one for an odd last digit
(`mul_round`). `Modulus::new_public` returns a `Valid` modulus for every odd `p ≥ 3` of up to
`MAX_PUBLIC_LIMBS = 128` limbs and `None` for any other `p`, and `Modulus::pow_public` returns
`base^exponent mod p` for a `base` below `p` and `None` for any other, the value RFC 8017
§5.2.2's RSAVP1 takes.
-/
import EccField.Proofs.Pow

open Aeneas Aeneas.Std Result WP

namespace ecc_field

/-! ## One round -/

/-- The bound every round keeps: `t + top R + a digit + q p < 2^64 (2p)` for `t + top R < 2p`,
`a < p` and word-sized `digit` and `q`. -/
theorem round_bound (T A P d q : Nat) (hT : T < 2 * P) (hA : A < P) (hd : d < 2^64)
    (hq : q < 2^64) : T + A * d + q * P < 2^64 * (2 * P) := by
  have e1 : A * d ≤ (P - 1) * (2^64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have e2 : q * P ≤ (2^64 - 1) * P := Nat.mul_le_mul_right _ (by omega)
  have e3 : (P - 1) * (2^64 - 1) + (2^64 - 1) * P + 2 * P ≤ 2^64 * (2 * P) := by
    rcases Nat.eq_zero_or_pos P with h | h
    · rw [h]; simp
    · obtain ⟨k, hk⟩ : ∃ k, P = k + 1 := ⟨P - 1, by omega⟩
      rw [hk]; simp only [Nat.add_sub_cancel]; ring_nf; omega
  omega

/-- The low word `mac(t0, a0, digit)` leaves, plus the multiple of `p0` that `inv` picks, is a
multiple of `2^64`. -/
theorem clears_word (low q p0 inv lo c : Nat) (hinv : (p0 * inv + 1) % 2^64 = 0)
    (hq : q = low * inv % 2^64) (hlo : lo < 2^64) (h : lo + 2^64 * c = low + q * p0 + 0) :
    lo = 0 := by
  have := digit_clears low p0 inv hinv
  rw [← hq] at this
  omega

theorem public_mul_round_loop_spec {N : Std.Usize} (t out a : Array Std.U64 N) (digit : Std.U64)
    (p : Array Std.U64 N) (pc : Std.U64) (q : Std.U64) (rc : Std.U64) (limb : Std.Usize)
    (h1 : 1 ≤ limb.val) (hl : limb.val ≤ N.val)
    (hinv : 2^64 * limbSum out.val (limb.val - 1) + (pc.val + rc.val) * 2^(64*limb.val)
      = limbSum t.val limb.val + limbSum a.val limb.val * digit.val
        + q.val * limbSum p.val limb.val) :
    public.mul_round_loop t out a digit p pc q rc limb ⦃ r =>
      2^64 * limbSum r.1.val (N.val - 1) + (r.2.1.val + r.2.2.val) * 2^(64*N.val)
        = val t + val a * digit.val + q.val * val p ⦄ := by
  unfold public.mul_round_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.U64 N × Std.U64 × Std.U64 × Std.Usize) => N.val - x.2.2.2.val)
    (fun x => 1 ≤ x.2.2.2.val ∧ x.2.2.2.val ≤ N.val ∧
      2^64 * limbSum x.1.val (x.2.2.2.val - 1) + (x.2.1.val + x.2.2.1.val) * 2^(64*x.2.2.2.val)
        = limbSum t.val x.2.2.2.val + limbSum a.val x.2.2.2.val * digit.val
          + q.val * limbSum p.val x.2.2.2.val)
  · rintro ⟨out, pc, rc, limb⟩ ⟨h1, hl, hinv⟩
    simp only at h1 hl hinv ⊢
    unfold public.mul_round_loop.body
    split
    · step as ⟨ti, hti⟩
      step as ⟨ai, hai⟩
      step as ⟨sum, pc1, hs⟩
      step as ⟨pi, hpi⟩
      step as ⟨red, rc1, hr⟩
      step as ⟨l1, hl1⟩
      step as ⟨out1, hout1⟩
      step as ⟨limb1, hlimb1⟩
      have hlen : l1.val < out.val.length := by simp; scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have hl1' : limb1.val - 1 = (limb.val - 1) + 1 := by scalar_tac
      rw [hout1, Array.set_val_eq, hl1', ← hl1, show l1.val = limb.val - 1 by scalar_tac,
        limbSum_set _ _ _ (by simp; scalar_tac), show limb1.val = limb.val + 1 by scalar_tac,
        limbSum_succ t.val, limbSum_succ a.val, limbSum_succ p.val]
      rw [hti, getElem_eq_getD] at hs
      rw [hai, getElem_eq_getD] at hs
      rw [hpi, getElem_eq_getD] at hr
      have e : 2^64 * 2^(64*(limb.val - 1)) = 2^(64*limb.val) := by
        rw [← pow_add]; congr 1; omega
      rw [pow_succ_limb]
      zify at hs hr hinv e ⊢
      linear_combination hinv + (2:Int)^(64*limb.val) * (hs + hr) + (red.val : Int) * e
    · have : limb.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      simp only [val, ← this]
      exact hinv
  · exact ⟨h1, hl, hinv⟩

/-- One round of `public::mul`, as `mont::mul_round`'s: `(t + top R + a digit + q p) / 2^64` for
the `q` that clears the low word, below `2p` again. -/
theorem public_mul_round_spec {N : Std.Usize} (t out : Array Std.U64 N) (top : Std.U64)
    (a : Array Std.U64 N) (digit : Std.U64) (m : modulus.Modulus N) (hN : 0 < N.val)
    (hinv : NegInv (val m.p) m.inv) (_htop : top.val ≤ 1)
    (hlt : val t + top.val * R N < 2 * val m.p) (ha : val a < val m.p) :
    public.mul_round t out top a digit m ⦃ r => r.1.val ≤ 1 ∧
      val r.2 + r.1.val * R N < 2 * val m.p ∧
      ∃ q, q < 2^64 ∧ 2^64 * (val r.2 + r.1.val * R N)
        = val t + top.val * R N + val a * digit.val + q * val m.p ⦄ := by
  unfold public.mul_round
  have hpR := val_lt m.p
  step as ⟨t0, ht0⟩
  step as ⟨a0, ha0⟩
  step as ⟨low, pc, hlow⟩
  step as ⟨q, hq⟩
  step as ⟨p0, hp0⟩
  step as ⟨lo, rc, hrc⟩
  have hq' : q.val = low.val * m.inv.val % 2^64 := by
    rw [hq, core.num.U64.wrapping_mul_val_eq, u64_size]
  have hp0' : p0.val = (m.p.val.getD 0 0#u64).val := by rw [hp0, getElem_eq_getD]
  rw [hp0'] at hrc
  have hlo0 := clears_word low.val q.val _ m.inv.val lo.val rc.val
    (neg_inv_word m.p m.inv hN hinv) hq' (u64_lt lo) hrc
  rw [ht0, ha0, getElem_eq_getD, getElem_eq_getD] at hlow
  step with public_mul_round_loop_spec t out a digit m.p pc q rc 1#usize (by simp)
    (by simp; omega) (by
      simp only [show (1#usize).val = 1 by rfl, Nat.sub_self, limbSum_zero, mul_zero, zero_add,
        limbSum_one, mul_one]
      rw [hlo0] at hrc
      omega) as ⟨out1, pc1, rc1, hloop⟩
  step as ⟨sum, c, hc, hc1⟩
  step as ⟨last, c2, hc2, hc21⟩
  step as ⟨n1, hn1⟩
  step as ⟨out2, hout2⟩
  step as ⟨top', htop'⟩
  have hR : R N = 2^64 * 2^(64*(N.val - 1)) := by
    unfold R; rw [← pow_add]; congr 1; omega
  have hv2 : val out2 = limbSum out1.val (N.val - 1) + last.val * 2^(64*(N.val - 1)) := by
    unfold val
    rw [hout2, Array.set_val_eq, hn1, ← limbSum_set _ _ _ (by simp; omega),
      Nat.sub_add_cancel (by omega)]
  have key : 2^64 * (val out2 + top'.val * R N)
      = val t + top.val * R N + val a * digit.val + q.val * val m.p := by
    rw [hv2, htop']
    have hRN : 2^(64*N.val) = R N := rfl
    rw [hRN] at hloop
    rw [add_zero] at hc hc2
    zify at hloop hc hc2 hR ⊢
    push_cast at hloop hc hc2 hR ⊢
    linear_combination hloop + ((R N : Int)) * (hc + hc2) + (last.val : Int) * hR.symm
  have hX := round_bound (val t + top.val * R N) (val a) (val m.p) digit.val q.val hlt ha
    (u64_lt _) (u64_lt _)
  have hlt' : val out2 + top'.val * R N < 2 * val m.p := by
    rw [← key] at hX
    exact Nat.lt_of_mul_lt_mul_left hX
  have hRp : val m.p < R N := hpR
  refine ⟨?_, hlt', q.val, u64_lt q, key⟩
  by_contra hcon
  have : 2 * R N ≤ top'.val * R N := Nat.mul_le_mul_right _ (by omega)
  omega

/-! ## Two rounds in one pass -/

theorem public_mul_round_pair_loop_spec {N : Std.Usize} (t out a p : Array Std.U64 N)
    (f s q1 q2 c1 c2 d1 d2 : Std.U64) (limb : Std.Usize) (h2 : 2 ≤ limb.val)
    (hl : limb.val ≤ N.val)
    (hinv : limbSum t.val limb.val + limbSum a.val limb.val * f.val
        + q1.val * limbSum p.val limb.val
        + 2^64 * (limbSum a.val (limb.val - 1) * s.val + q2.val * limbSum p.val (limb.val - 1))
      = 2^128 * limbSum out.val (limb.val - 2)
        + (c1.val + c2.val + d1.val + d2.val) * 2^(64*limb.val)) :
    public.mul_round_pair_loop t out a p f s c1 q1 c2 d1 q2 d2 limb ⦃ r =>
      val t + val a * f.val + q1.val * val p
        + 2^64 * (limbSum a.val (N.val - 1) * s.val + q2.val * limbSum p.val (N.val - 1))
      = 2^128 * limbSum r.1.val (N.val - 2)
        + (r.2.1.val + r.2.2.1.val + r.2.2.2.1.val + r.2.2.2.2.val) * 2^(64*N.val) ⦄ := by
  unfold public.mul_round_pair_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.U64 N × Std.U64 × Std.U64 × Std.U64 × Std.U64 × Std.Usize) =>
      N.val - x.2.2.2.2.2.val)
    (fun x => 2 ≤ x.2.2.2.2.2.val ∧ x.2.2.2.2.2.val ≤ N.val ∧
      limbSum t.val x.2.2.2.2.2.val + limbSum a.val x.2.2.2.2.2.val * f.val
          + q1.val * limbSum p.val x.2.2.2.2.2.val
          + 2^64 * (limbSum a.val (x.2.2.2.2.2.val - 1) * s.val
            + q2.val * limbSum p.val (x.2.2.2.2.2.val - 1))
        = 2^128 * limbSum x.1.val (x.2.2.2.2.2.val - 2)
          + (x.2.1.val + x.2.2.1.val + x.2.2.2.1.val + x.2.2.2.2.1.val)
            * 2^(64*x.2.2.2.2.2.val))
  · rintro ⟨out, c1, c2, d1, d2, limb⟩ ⟨h2, hl, hinv⟩
    simp only at h2 hl hinv ⊢
    unfold public.mul_round_pair_loop.body
    split
    · step as ⟨ti, hti⟩
      step as ⟨ai, hai⟩
      step as ⟨sum, c1', hs⟩
      step as ⟨pi, hpi⟩
      step as ⟨mid, c2', hm⟩
      step as ⟨l1, hl1⟩
      step as ⟨ai', hai'⟩
      step as ⟨sum1, d1', hs1⟩
      step as ⟨pi', hpi'⟩
      step as ⟨red, d2', hr⟩
      step as ⟨l2, hl2⟩
      step as ⟨out1, hout1⟩
      step as ⟨limb1, hlimb1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      have hL1 : limb1.val = limb.val + 1 := by scalar_tac
      have hl1v : l1.val = limb.val - 1 := by scalar_tac
      have hl2v : l2.val = limb.val - 2 := by scalar_tac
      rw [hout1, Array.set_val_eq, hL1, show limb.val + 1 - 2 = (limb.val - 2) + 1 by omega,
        hl2v, limbSum_set _ _ _ (by simp; omega), show limb.val + 1 - 1 = (limb.val - 1) + 1 by omega,
        limbSum_succ t.val limb.val, limbSum_succ a.val limb.val, limbSum_succ p.val limb.val,
        limbSum_succ a.val (limb.val - 1), limbSum_succ p.val (limb.val - 1)]
      rw [hti, getElem_eq_getD] at hs
      rw [hai, getElem_eq_getD] at hs
      rw [hpi, getElem_eq_getD] at hm
      rw [hai', getElem_eq_getD, hl1v] at hs1
      rw [hpi', getElem_eq_getD, hl1v] at hr
      have e0 : 2^(64*limb.val) = 2^128 * 2^(64*(limb.val - 2)) := by
        rw [← pow_add]; congr 1; omega
      have e1 : 2^(64*(limb.val - 1)) = 2^64 * 2^(64*(limb.val - 2)) := by
        rw [← pow_add]; congr 1; omega
      have e2 : 2^(64*(limb.val + 1)) = 2^192 * 2^(64*(limb.val - 2)) := by
        rw [← pow_add]; congr 1; omega
      rw [e0] at hinv
      rw [e0, e1, e2]
      generalize 2^(64*(limb.val - 2)) = K at *
      zify at hs hm hs1 hr hinv ⊢
      linear_combination hinv - (2:Int)^128 * K * (hs + hm + hs1 + hr)
    · have : limb.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      simp only [val, ← this]
      exact hinv
  · exact ⟨h2, hl, hinv⟩

/-- Two rounds of `public::mul` in one pass: `(t + top R + a (f + 2^64 s) + q p) / 2^128` for the
`q` whose two words clear the two low words, below `2p` again. -/
theorem public_mul_round_pair_spec {N : Std.Usize} (t out : Array Std.U64 N) (top : Std.U64)
    (a : Array Std.U64 N) (f s : Std.U64) (m : modulus.Modulus N) (hN : 2 ≤ N.val)
    (hinv : NegInv (val m.p) m.inv) (_htop : top.val ≤ 1)
    (hlt : val t + top.val * R N < 2 * val m.p) (ha : val a < val m.p) :
    public.mul_round_pair t out top a (f, s) m ⦃ r => r.1.val ≤ 1 ∧
      val r.2 + r.1.val * R N < 2 * val m.p ∧
      ∃ q, 2^128 * (val r.2 + r.1.val * R N)
        = val t + top.val * R N + val a * (f.val + 2^64 * s.val) + q * val m.p ⦄ := by
  unfold public.mul_round_pair
  have hpR := val_lt m.p
  have hN0 : 0 < N.val := by omega
  step
  step as ⟨t0, ht0⟩
  step as ⟨a0, ha0⟩
  step as ⟨low, c1, hlow⟩
  step as ⟨q1, hq1⟩
  step as ⟨p0, hp0⟩
  step as ⟨lo, c2, hc2⟩
  step as ⟨t1, ht1⟩
  step as ⟨a1, ha1⟩
  step as ⟨sum, c1', hsum⟩
  step as ⟨p1, hp1⟩
  step as ⟨mid, c2', hmid⟩
  step as ⟨low1, d1, hlow1⟩
  step as ⟨q2, hq2⟩
  step as ⟨lo2, d2, hd2⟩
  have hw := neg_inv_word m.p m.inv hN0 hinv
  have hp0' : p0.val = (m.p.val.getD 0 0#u64).val := by rw [hp0, getElem_eq_getD]
  have hq1' : q1.val = low.val * m.inv.val % 2^64 := by
    rw [hq1, core.num.U64.wrapping_mul_val_eq, u64_size]
  have hq2' : q2.val = low1.val * m.inv.val % 2^64 := by
    rw [hq2, core.num.U64.wrapping_mul_val_eq, u64_size]
  rw [hp0'] at hc2 hd2
  have hlo := clears_word low.val q1.val _ m.inv.val lo.val c2.val hw hq1' (u64_lt lo) hc2
  have hlo2 := clears_word low1.val q2.val _ m.inv.val lo2.val d2.val hw hq2' (u64_lt lo2) hd2
  rw [hlo] at hc2
  rw [hlo2] at hd2
  rw [ht0, ha0, getElem_eq_getD, getElem_eq_getD] at hlow
  rw [ha0, getElem_eq_getD] at hlow1
  rw [ht1, ha1, getElem_eq_getD, getElem_eq_getD] at hsum
  rw [hp1, getElem_eq_getD] at hmid
  step with public_mul_round_pair_loop_spec t out a m.p f s q1 q2 c1' c2' d1 d2 2#usize
    (by simp) (by simp; omega) (by
      have h2 : (2#usize).val = 2 := by simp
      simp only [h2, show 2 - 1 = 0 + 1 from rfl, show (2:Nat) = 1 + 1 from rfl,
        show 1 + 1 - 2 = 0 from rfl, limbSum_succ, limbSum_zero]
      simp only [zero_add, mul_zero, pow_zero, mul_one]
      zify at hlow hc2 hsum hmid hlow1 hd2 ⊢
      linear_combination -(hlow + hc2) - (2:Int)^64 * (hsum + hmid + hlow1 + hd2))
    as ⟨out1, e1, e2, e3, e4, hloop⟩
  step as ⟨sum1, carry1, hE1, hE1b⟩
  step as ⟨mid1, carry21, hE2, hE2b⟩
  step as ⟨ft, hft⟩
  step as ⟨n1, hn1⟩
  step as ⟨an, han⟩
  step as ⟨sum2, carry3, hE3⟩
  step as ⟨pn, hpn⟩
  step as ⟨red, carry22, hE4⟩
  step as ⟨n2, hn2⟩
  step as ⟨out2, hout2⟩
  step as ⟨sum3, carry4, hE5, hE5b⟩
  step as ⟨last, carry23, hE6, hE6b⟩
  step as ⟨out3, hout3⟩
  step as ⟨top', htop'⟩
  have hn1v : n1.val = N.val - 1 := by scalar_tac
  have hn2v : n2.val = N.val - 2 := by scalar_tac
  rw [han, getElem_eq_getD, hn1v] at hE3
  rw [hpn, getElem_eq_getD, hn1v] at hE4
  have hv3 : val out3 = limbSum out1.val (N.val - 2) + red.val * 2^(64*(N.val - 2))
      + last.val * 2^(64*(N.val - 1)) := by
    unfold val
    rw [hout3, hout2, Array.set_val_eq, Array.set_val_eq, hn1v, hn2v]
    obtain ⟨k, hk⟩ : ∃ k, N.val = k + 2 := ⟨N.val - 2, by omega⟩
    have hlen : k + 1 < out1.val.length := by simp; omega
    rw [hk, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
      show k + 2 = (k + 1) + 1 from rfl, limbSum_set _ _ _ (by simp; omega),
      limbSum_set _ _ _ (by simp; omega)]
  have hsplit : ∀ x : Array Std.U64 N, val x = limbSum x.val (N.val - 1)
      + (x.val.getD (N.val - 1) 0#u64).val * 2^(64*(N.val - 1)) := fun x => val_top x hN0
  have ha_split := hsplit a
  have hp_split := hsplit m.p
  have hK0 : 2^(64*N.val) = 2^128 * 2^(64*(N.val - 2)) := by
    rw [← pow_add]; congr 1; omega
  have hK1 : 2^(64*(N.val - 1)) = 2^64 * 2^(64*(N.val - 2)) := by
    rw [← pow_add]; congr 1; omega
  have hRK : R N = 2^128 * 2^(64*(N.val - 2)) := hK0
  have key : 2^128 * (val out3 + top'.val * R N)
      = val t + top.val * R N + val a * (f.val + 2^64 * s.val)
        + (q1.val + 2^64 * q2.val) * val m.p := by
    rw [hv3, htop', hRK]
    rw [hK0] at hloop
    rw [hK1] at hv3 ha_split hp_split ⊢
    generalize 2^(64*(N.val - 2)) = K at *
    rw [add_zero] at hE1 hE2 hE5 hE6
    zify at hloop hE1 hE2 hE3 hE4 hE5 hE6 hft ha_split hp_split ⊢
    linear_combination -hloop - (2:Int)^64 * s.val * ha_split - (2:Int)^64 * q2.val * hp_split
      + (2:Int)^128 * K * (hE1 + hE2 + hE3 + hE4) + (2:Int)^192 * K * (hE5 + hE6 + hft)
  -- the first round's value, a multiple of `2^64`, is below `2^64 (2p)`
  have hX := round_bound (val t + top.val * R N) (val a) (val m.p) f.val q1.val hlt ha
    (u64_lt _) (u64_lt _)
  have h1 : (val t + top.val * R N + val a * f.val + q1.val * val m.p)
      + 2^64 * (val a * s.val + q2.val * val m.p) = 2^64 * (2^64 * (val out3 + top'.val * R N)) := by
    rw [← mul_assoc, ← pow_add, key]; ring
  have hdiv : 2^64 ∣ val t + top.val * R N + val a * f.val + q1.val * val m.p :=
    (Nat.dvd_add_left (dvd_mul_right _ _)).mp (h1 ▸ dvd_mul_right _ _)
  obtain ⟨Y, hY⟩ := hdiv
  have hYlt : Y < 2 * val m.p := by
    rw [hY] at hX
    exact Nat.lt_of_mul_lt_mul_left hX
  have hY2 := round_bound Y (val a) (val m.p) s.val q2.val hYlt ha (u64_lt _) (u64_lt _)
  have key2 : 2^64 * (val out3 + top'.val * R N) = Y + val a * s.val + q2.val * val m.p := by
    rw [hY, ← mul_add] at h1
    have := Nat.eq_of_mul_eq_mul_left (by positivity) h1
    omega
  have hlt' : val out3 + top'.val * R N < 2 * val m.p := by
    rw [← key2] at hY2
    exact Nat.lt_of_mul_lt_mul_left hY2
  have hRp : val m.p < R N := hpR
  refine ⟨?_, hlt', q1.val + 2^64 * q2.val, key⟩
  by_contra hcon
  have : 2 * R N ≤ top'.val * R N := Nat.mul_le_mul_right _ (by omega)
  omega

/-! ## The product -/

/-- The accumulator `public::mul` reads at round `round`: the even rounds alternate between the
two buffers. -/
def pick {N : Std.Usize} (round : Nat) (even odd : Array Std.U64 N) : Array Std.U64 N :=
  if round % 4 = 0 then even else odd

theorem public_mul_loop_spec {N : Std.Usize} (a b : Array Std.U64 N) (m : modulus.Modulus N)
    (even odd : Array Std.U64 N) (top : Std.U64) (round : Std.Usize) (hN128 : N.val ≤ 128)
    (hinv : NegInv (val m.p) m.inv) (ha : val a < val m.p) (hr : round.val ≤ N.val)
    (hr2 : round.val % 2 = 0) (htop : top.val ≤ 1)
    (hlt : val (pick round.val even odd) + top.val * R N < 2 * val m.p)
    (hQ : ∃ Q, 2^(64*round.val) * (val (pick round.val even odd) + top.val * R N)
      = val a * limbSum b.val round.val + Q * val m.p) :
    public.mul_loop a b m even odd top round ⦃ r =>
      N.val ≤ r.2.2.2.val + 1 ∧ r.2.2.2.val ≤ N.val ∧ r.2.2.2.val % 2 = 0 ∧ r.2.2.1.val ≤ 1 ∧
      val (pick r.2.2.2.val r.1 r.2.1) + r.2.2.1.val * R N < 2 * val m.p ∧
      ∃ Q, 2^(64*r.2.2.2.val) * (val (pick r.2.2.2.val r.1 r.2.1) + r.2.2.1.val * R N)
        = val a * limbSum b.val r.2.2.2.val + Q * val m.p ⦄ := by
  unfold public.mul_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.U64 N × Array Std.U64 N × Std.U64 × Std.Usize) => N.val - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ N.val ∧ x.2.2.2.val % 2 = 0 ∧ x.2.2.1.val ≤ 1 ∧
      val (pick x.2.2.2.val x.1 x.2.1) + x.2.2.1.val * R N < 2 * val m.p ∧
      ∃ Q, 2^(64*x.2.2.2.val) * (val (pick x.2.2.2.val x.1 x.2.1) + x.2.2.1.val * R N)
        = val a * limbSum b.val x.2.2.2.val + Q * val m.p)
  · rintro ⟨even, odd, top, round⟩ ⟨hr, hr2, htop, hlt, Q, hQ⟩
    simp only at hr hr2 htop hlt hQ ⊢
    unfold public.mul_loop.body
    step as ⟨i, hi⟩
    split
    · rename_i hiN
      step as ⟨b0, hb0⟩
      step as ⟨b1, hb1⟩
      step as ⟨i3, hi3⟩
      have hN2 : 2 ≤ N.val := by scalar_tac
      -- the pair of rounds on the current buffer, whichever it is
      have hround : ∀ (cur : Array Std.U64 N) (hcur : val cur + top.val * R N < 2 * val m.p)
          (hQc : 2^(64*round.val) * (val cur + top.val * R N)
            = val a * limbSum b.val round.val + Q * val m.p) (other : Array Std.U64 N),
          public.mul_round_pair cur other top a (b0, b1) m ⦃ r => r.1.val ≤ 1 ∧
            val r.2 + r.1.val * R N < 2 * val m.p ∧
            ∃ Q', 2^(64*(round.val + 2)) * (val r.2 + r.1.val * R N)
              = val a * limbSum b.val (round.val + 2) + Q' * val m.p ⦄ := by
        intro cur hcur hQc other
        apply spec_mono (public_mul_round_pair_spec cur other top a b0 b1 m hN2 hinv htop hcur ha)
        rintro ⟨top', out'⟩ ⟨ht', hl', q, hq⟩
        refine ⟨ht', hl', Q + 2^(64*round.val) * q, ?_⟩
        have hb0' : b0.val = (b.val.getD round.val 0#u64).val := by
          rw [hb0, getElem_eq_getD]
        have hb1' : b1.val = (b.val.getD (round.val + 1) 0#u64).val := by
          rw [hb1, getElem_eq_getD, show i.val = round.val + 1 by scalar_tac]
        rw [limbSum_succ, limbSum_succ, ← hb0', ← hb1']
        have e : 2^(64*(round.val + 2)) = 2^(64*round.val) * 2^128 := by
          rw [← pow_add]; congr 1
        have e1 : 2^(64*(round.val + 1)) = 2^(64*round.val) * 2^64 := by
          rw [← pow_add]; congr 1
        rw [e, e1, mul_assoc, hq]
        zify at hQc ⊢
        linear_combination hQc
      by_cases h0 : i3 = 0#usize
      · have hm0 : round.val % 4 = 0 := by
          have := congrArg UScalar.val h0; scalar_tac
        simp only [pick, hm0, ↓reduceIte] at hlt hQ
        simp only [h0, ↓reduceIte]
        step with hround even hlt hQ odd as ⟨r, ht', hl', Q', hQ'⟩
        obtain ⟨top', odd'⟩ := r
        step as ⟨round1, hround1⟩
        have hm2 : round1.val % 4 = 2 := by scalar_tac
        simp only [pick, hm2]
        refine ⟨by scalar_tac, by scalar_tac, ht', by simpa using hl', ?_, by scalar_tac⟩
        rw [show round1.val = round.val + 2 by scalar_tac]
        exact ⟨Q', by simpa using hQ'⟩
      · have hm2 : round.val % 4 = 2 := by
          have : i3.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simp [h]))
          scalar_tac
        simp only [pick, hm2] at hlt hQ
        simp only [h0, ↓reduceIte]
        step with hround odd hlt hQ even as ⟨r, ht', hl', Q', hQ'⟩
        obtain ⟨top', even'⟩ := r
        step as ⟨round1, hround1⟩
        have hm0 : round1.val % 4 = 0 := by scalar_tac
        simp only [pick, hm0]
        refine ⟨by scalar_tac, by scalar_tac, ht', by simpa using hl', ?_, by scalar_tac⟩
        rw [show round1.val = round.val + 2 by scalar_tac]
        exact ⟨Q', by simpa using hQ'⟩
    · rw [WP.spec_ok]
      exact ⟨by scalar_tac, hr, hr2, htop, hlt, Q, hQ⟩
  · exact ⟨hr, hr2, htop, hlt, hQ⟩

/-- The last step of `public::mul`, as of `mont::mul`: one subtraction of `p`. -/
theorem public_mul_finish {N : Std.Usize} (a b t : Array Std.U64 N) (top : Std.U64)
    (p : Array Std.U64 N) (hp : 0 < val p) (htop : top.val ≤ 1)
    (hlt : val t + top.val * R N < 2 * val p)
    (hQ : ∃ Q, R N * (val t + top.val * R N) = val a * val b + Q * val p) :
    mont.reduce_once t top p ⦃ r => val r < val p ∧ val r * R N % val p = val a * val b % val p ⦄ := by
  obtain ⟨Q, hQ⟩ := hQ
  step with reduce_once_spec t top p htop hp hlt as ⟨r, hr⟩
  refine ⟨by rw [hr]; exact Nat.mod_lt _ hp, ?_⟩
  rw [hr, Nat.mod_mul_mod, mul_comm, hQ, Nat.add_mul_mod_self_right]

/-- **`public::mul` is Montgomery's product** `a b R^-1 mod p`, like `mont::mul`, for `a` below
`p` and an odd `p` with `inv = -p^-1 mod 2^64`. -/
theorem public_mul_spec {N : Std.Usize} (a b : Array Std.U64 N) (m : modulus.Modulus N)
    (hN : 0 < N.val) (hN128 : N.val ≤ 128) (hinv : NegInv (val m.p) m.inv) (ha : val a < val m.p) :
    public.mul a b m ⦃ r => val r < val m.p ∧ val r * R N % val m.p = val a * val b % val m.p ⦄ := by
  unfold public.mul
  have hp : 0 < val m.p := by omega
  step with public_mul_loop_spec a b m (Array.repeat N 0#u64) (Array.repeat N 0#u64) 0#u64
    0#usize hN128 hinv ha (by simp) (by simp) (by simp)
    (by simp [pick, val_repeat_zero]; omega)
    ⟨0, by simp [pick, val_repeat_zero, limbSum_zero]⟩
    as ⟨t, t1, top, round, hN1, hrN, hr2, htop, hlt, Q, hQ⟩
  step as ⟨i, hi⟩
  have hpick : (if i = 2#usize then t1 else t) = pick round.val t t1 := by
    unfold pick
    by_cases h2 : round.val % 4 = 0
    · have : i ≠ 2#usize := fun h => by have := congrArg UScalar.val h; scalar_tac
      simp [this, h2]
    · have : i = 2#usize := UScalar.eq_of_val_eq (by scalar_tac)
      simp [this, h2]
  have hite : (if i = 2#usize then ok t1 else ok t) = ok (pick round.val t t1) := by
    rw [← hpick]
    split <;> rfl
  simp only [hite, bind_ok]
  split
  · rename_i hlt'
    have hround : round.val + 1 = N.val := by scalar_tac
    step as ⟨d, hd⟩
    step with public_mul_round_spec (pick round.val t t1) (Array.repeat N 0#u64) top a d m hN hinv
      htop hlt ha as ⟨top', out', ht', hl', q, hq, hkey⟩
    apply public_mul_finish a b out' top' m.p hp ht' hl'
    refine ⟨Q + 2^(64*round.val) * q, ?_⟩
    have e : R N = 2^(64*round.val) * 2^64 := by
      unfold R; rw [← pow_add]; congr 1; omega
    rw [show R N * (val out' + top'.val * R N)
        = 2^(64*round.val) * (2^64 * (val out' + top'.val * R N)) by rw [← mul_assoc, ← e], hkey]
    have hb : val b = limbSum b.val round.val + d.val * 2^(64*round.val) := by
      unfold val
      rw [← hround, limbSum_succ, hd, getElem_eq_getD]
    rw [hb]
    zify at hQ ⊢
    linear_combination hQ
  · have hround : round.val = N.val := by scalar_tac
    apply public_mul_finish a b _ top m.p hp htop hlt
    refine ⟨Q, ?_⟩
    have hR : R N = 2^(64*round.val) := by unfold R; rw [hround]
    have hvb : val b = limbSum b.val round.val := by unfold val; rw [hround]
    nth_rewrite 1 [hR]
    rw [hvb]
    exact hQ

/-- `public::mul` on Montgomery forms. -/
theorem public_mul_repr {N : Std.Usize} (m : modulus.Modulus N) (hN : 0 < N.val)
    (hN128 : N.val ≤ 128) (hinv : NegInv (val m.p) m.inv) (hodd : val m.p % 2 = 1) (x y : Array Std.U64 N)
    (X Y : Nat) (hx : val x = X * R N % val m.p) (hy : val y = Y * R N % val m.p) :
    public.mul x y m ⦃ r => val r = X * Y * R N % val m.p ⦄ := by
  have hP : 0 < val m.p := by omega
  step with public_mul_spec x y m hN hN128 hinv (by rw [hx]; exact Nat.mod_lt _ hP) as ⟨r, hr1, hr2⟩
  exact mont_repr _ _ _ X Y _ hodd hr1 hx hy hr2

/-! ## Constants and small loops -/

theorem word_bits_eq : public.WORD_BITS = 64#usize := by unfold public.WORD_BITS; rfl

theorem r2_squarings_eq : public.R2_SQUARINGS = 5#usize := by unfold public.R2_SQUARINGS; rfl

theorem max_public_limbs_eq : public.MAX_PUBLIC_LIMBS = 128#usize := by
  unfold public.MAX_PUBLIC_LIMBS; rfl

/-- `squared`: five Montgomery squarings take the form of `X` to that of `X^32`. -/
theorem public_squared_loop_spec {N : Std.Usize} (m : modulus.Modulus N) (hN : 0 < N.val)
    (hN128 : N.val ≤ 128) (hinv : NegInv (val m.p) m.inv) (hodd : val m.p % 2 = 1) (X : Nat)
    (acc : Array Std.U64 N) (round : Std.Usize) (hr : round.val ≤ 5)
    (hacc : val acc = X^(2^round.val) * R N % val m.p) :
    public.squared_loop m acc round ⦃ r => val r = X^(2^5) * R N % val m.p ⦄ := by
  unfold public.squared_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.Usize) => 5 - x.2.val)
    (fun x => x.2.val ≤ 5 ∧ val x.1 = X^(2^x.2.val) * R N % val m.p)
  · rintro ⟨acc, round⟩ ⟨hr, hacc⟩
    simp only at hr hacc ⊢
    unfold public.squared_loop.body
    rw [r2_squarings_eq]
    split
    · step with public_mul_repr m hN hN128 hinv hodd acc acc _ _ hacc hacc as ⟨acc1, hacc1⟩
      step as ⟨round1, hround1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hacc1, ← pow_add, show 2^round.val + 2^round.val = 2^round1.val by
        rw [hround1, pow_succ]; ring]
    · have : round.val = 5 := by scalar_tac
      rw [WP.spec_ok, ← this]
      exact hacc
  · exact ⟨hr, hacc⟩

theorem public_squared_spec {N : Std.Usize} (value : Array Std.U64 N) (m : modulus.Modulus N)
    (hN : 0 < N.val) (hN128 : N.val ≤ 128) (hinv : NegInv (val m.p) m.inv)
    (hodd : val m.p % 2 = 1) (X : Nat) (hx : val value = X * R N % val m.p) :
    public.squared value m ⦃ r => val r = X^(2^5) * R N % val m.p ⦄ := by
  unfold public.squared
  exact public_squared_loop_spec m hN hN128 hinv hodd X value 0#usize (by simp) (by simpa using hx)

/-- `doubled`: `to - from` doublings modulo `p` multiply by `2^(to - from)`. -/
theorem public_doubled_loop_spec {N : Std.Usize} (hi : Std.Usize) (p acc : Array Std.U64 N)
    (step : Std.Usize) (V lo : Nat) (hp : 3 ≤ val p) (hs : lo ≤ step.val) (hst : step.val ≤ hi.val)
    (hacc : val acc = V * 2^(step.val - lo) % val p) :
    public.doubled_loop hi p acc step ⦃ r => val r = V * 2^(hi.val - lo) % val p ⦄ := by
  unfold public.doubled_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.Usize) => hi.val - x.2.val)
    (fun x => lo ≤ x.2.val ∧ x.2.val ≤ hi.val ∧ val x.1 = V * 2^(x.2.val - lo) % val p)
  · rintro ⟨acc, step⟩ ⟨hs, hst, hacc⟩
    simp only at hs hst hacc ⊢
    unfold public.doubled_loop.body
    split
    · step with double_mod_spec acc p (by omega) (by rw [hacc]; exact Nat.mod_lt _ (by omega))
        as ⟨acc1, hacc1⟩
      step as ⟨step1, hstep1⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [hacc1, hacc, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        show step1.val - lo = (step.val - lo) + 1 by scalar_tac, pow_succ]
      congr 1; ring
    · have : step.val = hi.val := by scalar_tac
      rw [WP.spec_ok, ← this]
      exact hacc
  · exact ⟨hs, hst, hacc⟩

theorem public_doubled_spec {N : Std.Usize} (value : Array Std.U64 N) (lo hi : Std.Usize)
    (p : Array Std.U64 N) (hp : 3 ≤ val p) (hv : val value < val p) (hlh : lo.val ≤ hi.val) :
    public.doubled value lo hi p ⦃ r => val r = val value * 2^(hi.val - lo.val) % val p ⦄ := by
  unfold public.doubled
  exact public_doubled_loop_spec hi p value lo (val value) lo.val hp (le_refl _) hlh
    (by rw [Nat.sub_self, pow_zero, mul_one, Nat.mod_eq_of_lt hv])

/-! ## `bit_length` -/

theorem bit_length_loop0_spec {N : Std.Usize} (value : Array Std.U64 N) (top : Std.Usize)
    (ht : top.val ≤ N.val) (hz : val value = limbSum value.val top.val) :
    public.bit_length_loop0 value top ⦃ r => r.val ≤ N.val ∧ val value = limbSum value.val r.val ∧
      (0 < r.val → (value.val.getD (r.val - 1) 0#u64).val ≠ 0) ⦄ := by
  unfold public.bit_length_loop0
  apply loop.spec_decr_nat (fun (x : Std.Usize) => x.val)
    (fun x => x.val ≤ N.val ∧ val value = limbSum value.val x.val)
  · rintro top ⟨ht, hz⟩
    unfold public.bit_length_loop0.body
    split
    · step as ⟨i, hi⟩
      step as ⟨w, hw⟩
      have hw' : w.val = (value.val.getD (top.val - 1) 0#u64).val := by
        rw [hw, getElem_eq_getD, hi]
      split
      · rename_i h0
        have hw0 : w.val = 0 := by rw [h0]; rfl
        rw [WP.spec_ok]
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hz, show top.val = i.val + 1 by scalar_tac, limbSum_succ, hi, ← hw', hw0]
        simp
      · rename_i h0
        rw [WP.spec_ok]
        refine ⟨ht, hz, fun _ => ?_⟩
        rw [← hw']
        intro hw0
        exact h0 (UScalar.eq_of_val_eq (by rw [hw0]; rfl))
    · rw [WP.spec_ok]
      refine ⟨ht, hz, fun h => absurd h (by scalar_tac)⟩
  · exact ⟨ht, hz⟩

theorem bit_length_loop1_spec (word : Std.U64) (bits : Std.Usize) (hb : bits.val ≤ 64)
    (hlow : 0 < bits.val → 2^(bits.val - 1) ≤ word.val) :
    public.bit_length_loop1 word bits ⦃ r => r.val ≤ 64 ∧ word.val < 2^r.val ∧
      (0 < r.val → 2^(r.val - 1) ≤ word.val) ⦄ := by
  unfold public.bit_length_loop1
  apply loop.spec_decr_nat (fun (x : Std.Usize) => 64 - x.val)
    (fun x => x.val ≤ 64 ∧ (0 < x.val → 2^(x.val - 1) ≤ word.val))
  · rintro bits ⟨hb, hlow⟩
    unfold public.bit_length_loop1.body
    rw [word_bits_eq]
    split
    · step as ⟨i, hi⟩
      have hiv : i.val = word.val / 2^bits.val := by rw [hi, Nat.shiftRight_eq_div_pow]
      split
      · rename_i hne
        have hne' : i.val ≠ 0 := by rw [bne_zero] at hne; simpa using hne
        step as ⟨b1, hb1⟩
        refine ⟨by scalar_tac, fun _ => ?_, by scalar_tac⟩
        rw [hb1, Nat.add_sub_cancel]
        rw [hiv] at hne'
        by_contra hc
        exact hne' (Nat.div_eq_of_lt (Nat.lt_of_not_le hc))
      · rename_i heq
        have heq' : i.val = 0 := by simpa [bne_zero] using heq
        rw [WP.spec_ok]
        refine ⟨hb, ?_, hlow⟩
        rw [hiv] at heq'
        by_contra hc
        have := Nat.div_pos (Nat.le_of_not_lt hc) (by positivity)
        omega
    · rw [WP.spec_ok]
      have : bits.val = 64 := by scalar_tac
      refine ⟨hb, ?_, hlow⟩
      rw [this]; exact u64_lt word
  · exact ⟨hb, hlow⟩

/-- `bit_length`: the length of `value` in bits, `0` for zero. -/
theorem bit_length_spec {N : Std.Usize} (value : Array Std.U64 N) (hN128 : N.val ≤ 128) :
    public.bit_length value ⦃ r => r.val ≤ 64 * N.val ∧ val value < 2^r.val ∧
      (0 < r.val → 2^(r.val - 1) ≤ val value) ⦄ := by
  unfold public.bit_length
  rw [word_bits_eq]
  step with bit_length_loop0_spec value N (le_refl _) rfl as ⟨top, ht, hz, hnz⟩
  split
  · rename_i h0
    have : top.val = 0 := by rw [h0]; rfl
    rw [this, limbSum_zero] at hz
    rw [WP.spec_ok, hz]
    simp
  · rename_i h0
    have htop : 0 < top.val := by
      by_contra hc
      exact h0 (UScalar.eq_of_val_eq (by simp; omega))
    step as ⟨i, hi⟩
    step as ⟨w, hw⟩
    have hw' : w.val = (value.val.getD (top.val - 1) 0#u64).val := by
      rw [hw, getElem_eq_getD, hi]
    have hwne : w.val ≠ 0 := by rw [hw']; exact hnz htop
    step with bit_length_loop1_spec w 0#usize (by simp) (by simp) as ⟨bits, hb, hlt, hge⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨r, hr⟩
    have hbits : 0 < bits.val := by
      by_contra hc
      have : bits.val = 0 := by omega
      rw [this] at hlt
      simp at hlt
      exact hwne hlt
    have hval : val value = limbSum value.val (top.val - 1) + w.val * 2^(64*(top.val - 1)) := by
      rw [hz, hw']
      conv => lhs; rw [show top.val = (top.val - 1) + 1 by omega]
      rw [limbSum_succ]
    have hlow := limbSum_lt value.val (top.val - 1)
    have hrv : r.val = 64 * (top.val - 1) + bits.val := by scalar_tac
    refine ⟨by scalar_tac, ?_, fun _ => ?_⟩
    · rw [hrv, pow_add, hval, mul_comm (2^(64*(top.val - 1)))]
      have : (w.val + 1) * 2^(64*(top.val - 1)) ≤ 2^bits.val * 2^(64*(top.val - 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · rw [hrv, show 64 * (top.val - 1) + bits.val - 1 = 64 * (top.val - 1) + (bits.val - 1) by
        omega, pow_add, hval, mul_comm (2^(64*(top.val - 1)))]
      have := Nat.mul_le_mul_right (2^(64*(top.val - 1))) (hge hbits)
      omega

/-! ## `Modulus::new_public` -/

/-- A zero array with one limb set holds that limb's value at its place. -/
theorem val_single {N : Std.Usize} (k : Std.Usize) (hk : k.val < N.val) (x : Std.U64) :
    val ((Array.repeat N 0#u64).set k x) = x.val * 2^(64*k.val) := by
  unfold val limbSum
  rw [Finset.sum_eq_single k.val]
  · simp [Array.set_val_eq, List.getD_eq_getElem?_getD, Array.repeat_val, hk]
  · intro j _ hj
    simp [Array.set_val_eq, List.getD_eq_getElem?_getD, Array.repeat_val, Ne.symm hj]
  · intro h
    simp at h
    omega

/-- **`Modulus::new_public`** returns a valid modulus for every odd `p ≥ 3` of `1` to `128` limbs,
whatever its top limbs, and `None` for every other `p`. -/
theorem new_public_spec {N : Std.Usize} (p : Array Std.U64 N) (hN : 0 < N.val)
    (hN128 : N.val ≤ 128) :
    public.Modulus.new_public p ⦃ r => match r with
      | none => ¬ (val p % 2 = 1 ∧ 3 ≤ val p)
      | some m => m.p = p ∧ Valid m ⦄ := by
  unfold public.Modulus.new_public
  rw [max_public_limbs_eq, word_bits_eq]
  have hpR := val_lt p
  step
  step
  step with bit_length_spec p hN128 as ⟨bits, hbits, hlt, hge⟩
  step as ⟨i, hi⟩
  have hi0 : i.val = (p.val.getD 0 0#u64).val := by rw [hi, getElem_eq_getD]
  have hlow := val_mod_word p hN
  step as ⟨i1, hi1⟩
  have hpar : i1.val = val p % 2 := by
    rw [hi1, UScalar.val_and, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, hi0, ← hlow,
      Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2^64)]
  split
  · rename_i h0
    rw [WP.spec_ok]
    have : i1.val = 0 := by rw [h0]; rfl
    omega
  · rename_i h0
    have hodd : val p % 2 = 1 := by
      have : i1.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      omega
    have hiodd : i.val % 2 = 1 := by
      rw [hi0, ← hlow, Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2^64)]; exact hodd
    split
    · rename_i hb2
      rw [WP.spec_ok]
      intro ⟨_, h3⟩
      have : bits.val < 2 := by scalar_tac
      have : 2^bits.val ≤ 2 := by
        rcases (by omega : bits.val = 0 ∨ bits.val = 1) with h | h <;> rw [h] <;> norm_num
      omega
    · rename_i hb2
      have hb2' : 2 ≤ bits.val := by scalar_tac
      have hge' := hge (by omega)
      have h2le : 2 ≤ 2^(bits.val - 1) := by
        calc 2 = 2^1 := by norm_num
          _ ≤ 2^(bits.val - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hp3 : 3 ≤ val p := by omega
      step as ⟨two1, htwo⟩
      have hval2 : val two1 = 2 := by rw [htwo, val_unit hN]; rfl
      step as ⟨pm2, br, hbr, hpm2⟩
      rw [hval2] at hpm2
      have hbr0 : br.val = 0 := by
        rcases (by omega : br.val = 0 ∨ br.val = 1) with h | h
        · exact h
        · rw [h] at hpm2; have := val_lt pm2; omega
      have hbr0' : br = 0#u64 := UScalar.eq_of_val_eq (by rw [hbr0]; rfl)
      step
      step with neg_inverse_word_spec i hiodd as ⟨inv, hinv⟩
      have hneg : NegInv (val p) inv := by
        unfold NegInv
        have hc : (val p % 2^64 * inv.val + 1) % 2^64 = (val p * inv.val + 1) % 2^64 :=
          ((Nat.mod_modEq _ _).mul_right _).add_right 1
        rw [← hc, hlow, ← hi0]; exact hinv
      step with low_four_spec p as ⟨lo, hlo⟩
      step with modulus256_new_spec lo (by rw [hlo 0 (by norm_num), ← hi0]; exact hiodd)
        as ⟨sg, hsv, hsinv, hscan⟩
      have hsg : N.val ≤ 4 → SafegcdFor sg (val p) := fun hN4 => by
        refine ⟨hsv.trans (by rw [low_four_val p lo hlo hN4]), ?_, hscan⟩
        rw [hlo 0 (by norm_num), ← hi0, hi0, ← hlow] at hsinv
        rw [← hsinv, Nat.mul_mod, Nat.mul_mod (val p % 2^64),
          Nat.mod_mod_of_dvd _ (by norm_num : 2^62 ∣ 2^64)]
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      have hi6N : i6.val < N.val := by
        rw [hi6, hi3]
        have : bits.val - 1 < 64 * N.val := by omega
        omega
      step as ⟨start1, hstart⟩
      have hi5v : i5.val = 2^i4.val := by
        rw [hi5, Nat.shiftLeft_eq, one_mul, u64_size_eq, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by scalar_tac))]
      have hstartv : val start1 = 2^(bits.val - 1) := by
        rw [hstart, val_single i6 hi6N, hi5v, ← pow_add, hi4, hi6, hi3]
        congr 1
        omega
      step as ⟨i7, hi7⟩
      have hstart_lt : val start1 < val p := by
        rw [hstartv]
        have : 2^(bits.val - 1) ≠ val p := by
          intro h
          have : 2^(bits.val - 1) % 2 = 0 := by
            rw [show bits.val - 1 = (bits.val - 2) + 1 by omega, pow_succ]; simp
          omega
        omega
      step with public_doubled_spec start1 i3 i7 p hp3 hstart_lt (by scalar_tac) as ⟨a1, ha1⟩
      have hone : val a1 = R N % val p := by
        rw [ha1, hstartv, ← pow_add]
        unfold R
        congr 2
        scalar_tac
      step as ⟨i8, hi8⟩
      step with public_doubled_spec a1 0#usize i8 p hp3 (by rw [hone]; exact Nat.mod_lt _ (by omega))
        (by simp) as ⟨r2n, hr2n⟩
      have hr2n' : val r2n = 2^(2*N.val) * R N % val p := by
        rw [hr2n, hone, hi8]
        simp only [Nat.sub_zero]
        rw [Nat.mod_mul_mod, mul_comm]
      step with public_squared_spec r2n ⟨p, inv, a1, Array.repeat N 0#u64, pm2, sg⟩ hN hN128 hneg hodd
        (2^(2*N.val)) hr2n' as ⟨r2, hr2⟩
      refine ⟨hN, hN128, hp3, hodd, hneg, hone, ?_, ?_, hsg⟩
      · rw [hr2, ← pow_mul]
        unfold R
        rw [← pow_add]
        congr 2
        ring
      · show val pm2 = val p - 2
        rw [hbr0, zero_mul, add_zero] at hpm2
        omega

/-! ## `Modulus::pow_public` -/

theorem bit_digit (E q r : Nat) (hr : r < 64) :
    (E / 2^(64*q) % 2^64) / 2^r % 2 = E / 2^(64*q + r) % 2 := by
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _
      (by rw [show 2^64 = 2^r * 2 * 2^(63 - r) by
            rw [← pow_succ, ← pow_add]; congr 1; omega]
          exact Dvd.intro _ rfl),
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add]

theorem pow_bits_loop_spec {N : Std.Usize} (base exponent : Array Std.U64 N)
    (m : modulus.Modulus N) (hN : 0 < N.val) (hN128 : N.val ≤ 128)
    (hinv : NegInv (val m.p) m.inv) (hodd : val m.p % 2 = 1) (B : Nat)
    (hbase : val base = B * R N % val m.p) (acc : Array Std.U64 N) (bit : Std.Usize)
    (hbit : bit.val ≤ 64 * N.val)
    (hacc : val acc = B^(val exponent / 2^bit.val) * R N % val m.p) :
    public.pow_bits_loop base exponent m acc bit ⦃ r => val r = B^(val exponent) * R N % val m.p ⦄ := by
  unfold public.pow_bits_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.Usize) => x.2.val)
    (fun x => x.2.val ≤ 64 * N.val ∧ val x.1 = B^(val exponent / 2^x.2.val) * R N % val m.p)
  · rintro ⟨acc, bit⟩ ⟨hbit, hacc⟩
    simp only at hbit hacc ⊢
    unfold public.pow_bits_loop.body
    rw [word_bits_eq]
    split
    · step as ⟨bit1, hbit1⟩
      step with public_mul_repr m hN hN128 hinv hodd acc acc _ _ hacc hacc as ⟨acc1, hacc1⟩
      step as ⟨i, hi⟩
      have hiN : i.val < N.val := by
        rw [hi]; have : bit1.val < 64 * N.val := by scalar_tac
        omega
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have hd : i4.val = val exponent / 2^bit1.val % 2 := by
        have h1 : i1.val = val exponent / 2^(64*i.val) % 2^64 := by
          rw [hi1, getElem_eq_getD _ _ (by simp; omega)]
          exact (limbSum_limb _ _ _ hiN).symm
        rw [hi4, UScalar.val_and, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, hi3,
          Nat.shiftRight_eq_div_pow, h1, bit_digit _ _ _ (by rw [hi2]; omega), hi, hi2,
          Nat.div_add_mod]
      have hsplit : val exponent / 2^bit1.val
          = 2 * (val exponent / 2^bit.val) + i4.val := by
        rw [hd, show bit.val = bit1.val + 1 by scalar_tac, pow_succ, ← Nat.div_div_eq_div_mul]
        have := Nat.div_add_mod (val exponent / 2^bit1.val) 2
        omega
      split
      · rename_i h1
        have h1v : i4.val = 1 := by rw [h1]; rfl
        step with public_mul_repr m hN hN128 hinv hodd acc1 base _ _ hacc1 hbase as ⟨acc2, hacc2⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hacc2, hsplit, h1v, pow_succ, pow_mul, sq, mul_pow]
      · rename_i h1
        have h0v : i4.val = 0 := by
          have : i4.val < 2 := by rw [hd]; exact Nat.mod_lt _ (by norm_num)
          have : i4.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
          omega
        rw [WP.spec_ok]
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hacc1, hsplit, h0v, add_zero, pow_mul, sq, mul_pow]
    · have : bit.val = 0 := by scalar_tac
      rw [WP.spec_ok]
      rw [this, pow_zero, Nat.div_one] at hacc
      exact hacc
  · exact ⟨hbit, hacc⟩

/-- **`Modulus::pow_public`** returns `base^exponent mod p` for `base` below `p`, the value
RSAVP1 takes, and `None` for any other `base`. -/
theorem pow_public_spec {N : Std.Usize} (m : modulus.Modulus N) (hv : Valid m)
    (base exponent : Array Std.U64 N) :
    public.Modulus.pow_public m base exponent ⦃ r => match r with
      | none => val m.p ≤ val base
      | some x => val base < val m.p ∧ val x = val base ^ val exponent % val m.p ⦄ := by
  unfold public.Modulus.pow_public
  have hN := hv.hN
  have hN128 := hv.hN128
  have hp3 := hv.hp3
  step as ⟨c, hc, hci⟩
  split
  · rename_i h0
    rw [WP.spec_ok]
    have : ¬ (c.val ≠ 0) := by rw [h0]; simp
    rw [hci] at this
    omega
  · rename_i h0
    have hlt : val base < val m.p := hci.mp (fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl)))
    step as ⟨x, back, hx, hback⟩
    step with bit_length_spec exponent hN128 as ⟨bits, hbits, helt, hege⟩
    have hunit : val (back 1#u64) = 1 := by rw [hback, val_unit hN]; rfl
    split
    · rename_i hb0
      rw [WP.spec_ok]
      refine ⟨hlt, ?_⟩
      have : bits.val = 0 := by rw [hb0]; rfl
      rw [this, pow_zero] at helt
      have he : val exponent = 0 := by omega
      rw [hunit, he, pow_zero, Nat.mod_eq_of_lt (by omega)]
    · rename_i hb0
      have hb1 : 0 < bits.val := by
        by_contra h
        exact hb0 (UScalar.eq_of_val_eq (by simp; omega))
      step with public_mul_spec base m.r2 m hN hN128 hv.hinv hlt as ⟨mt, hmt1, hmt2⟩
      have hmt : val mt = val base * R N % val m.p := by
        have h : val mt * R N % val m.p = val base * R N * R N % val m.p := by
          rw [hmt2, hv.hr2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
        have := cancel_r (N := N) _ _ _ hv.hodd h
        rwa [Nat.mod_eq_of_lt hmt1] at this
      unfold public.pow_bits
      rw [word_bits_eq]
      step
      step as ⟨i, hi⟩
      step
      step as ⟨bit, hbit⟩
      have he1 : val exponent / 2^bit.val = 1 := by
        have h1 := hege hb1
        rw [hbit]
        have h2 : val exponent < 2 * 2^(bits.val - 1) := by
          rw [← pow_succ', show bits.val - 1 + 1 = bits.val by omega]; exact helt
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      step with pow_bits_loop_spec mt exponent m hN hN128 hv.hinv hv.hodd (val base) hmt mt bit
        (by scalar_tac) (by rw [he1, pow_one]; exact hmt) as ⟨pw, hpw⟩
      step with public_mul_spec pw (back 1#u64) m hN hN128 hv.hinv
        (by rw [hpw]; exact Nat.mod_lt _ (by omega)) as ⟨a, ha1, ha2⟩
      refine ⟨hlt, ?_⟩
      rw [hunit, mul_one, hpw, Nat.mod_mod] at ha2
      have := cancel_r (N := N) _ _ _ hv.hodd ha2
      rwa [Nat.mod_eq_of_lt ha1] at this

end ecc_field
