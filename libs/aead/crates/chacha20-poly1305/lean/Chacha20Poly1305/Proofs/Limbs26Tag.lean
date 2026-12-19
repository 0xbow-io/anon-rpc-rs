import Chacha20Poly1305.Proofs.Limbs26

/-!
# Poly1305 in five 26-bit limbs: the key and the tag

`Limbs26::new` (`src/poly1305/limbs26.rs`) clamps `r` and meets `Inv`, `reduced` returns the
accumulator modulo `p` from any state that meets `Inv`, and `tag` returns section 2.5.1's
`(a + s) mod 2^128` in little-endian order.
-/

open Aeneas Aeneas.Std Result
open chacha20_poly1305

namespace Chacha20Poly1305.Limbs26
open Chacha20Poly1305.Limbs64 (P leNum leNat leNat_append leNat_lt)
open Chacha20Poly1305.Poly1305 (keyVec bytesOf leBytes_slice)

/-! ## The reduction -/

/-- The five limbs `reduced`'s loop carries, bounded, and congruent to `v` modulo `p`. After the
first pass the second limb is within 26 bits too. -/
structure Pass (v : Nat) (h0 h1 h2 h3 h4 : Std.U32) (pass : Std.I32) : Prop where
  lo : 0 ≤ pass.val
  hi : pass.val ≤ 2
  b0 : h0.val < 2 ^ 26
  b1 : h1.val < 2 ^ 26 + 64
  b2 : h2.val < 2 ^ 26
  b3 : h3.val < 2 ^ 26
  b4 : h4.val < 2 ^ 26
  carried : 1 ≤ pass.val → h1.val < 2 ^ 26
  value : num h0.val h1.val h2.val h3.val h4.val % P = v % P

theorem masked (x m y : Std.U32) (hm : m.val = 2 ^ 26 - 1) (hy : y.val = (x &&& m).val) :
    y.val = x.val % 2 ^ 26 := by
  rw [hy, UScalar.val_and, hm, and_mask]

theorem reduced_loop_spec (v : Nat) (h0 h1 h2 h3 h4 : Std.U32) (pass : Std.I32)
    (h : Pass v h0 h1 h2 h3 h4 pass) :
    poly1305.limbs26.Limbs26.reduced_loop h0 h1 h2 h3 h4 pass
      ⦃ p => Pass v p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 2#i32 ⦄ := by
  unfold poly1305.limbs26.Limbs26.reduced_loop
  apply loop.spec_decr_nat
    (fun (p : Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.I32) =>
      (2 - p.2.2.2.2.2.val).toNat)
    (fun p => Pass v p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
  · rintro ⟨a0, a1, a2, a3, a4, k⟩ hp
    simp only at hp ⊢
    obtain ⟨lo, hi, b0, b1, b2, b3, b4, hc, hv⟩ := hp
    unfold poly1305.limbs26.Limbs26.reduced_loop.body
    split
    · rename_i hlt
      have hk : k.val < 2 := by scalar_tac
      step as ⟨c1, hc1, _⟩
      rw [Nat.shiftRight_eq_div_pow] at hc1
      step as ⟨x2, hx2⟩
      step as ⟨mask, hmask⟩
      step as ⟨y1, hy1, _⟩
      have ey1 := masked a1 mask y1 hmask hy1
      step as ⟨c2, hc2, _⟩
      rw [Nat.shiftRight_eq_div_pow] at hc2
      step as ⟨x3, hx3⟩
      step as ⟨y2, hy2, _⟩
      have ey2 := masked x2 mask y2 hmask hy2
      step as ⟨c3, hc3, _⟩
      rw [Nat.shiftRight_eq_div_pow] at hc3
      step as ⟨x4, hx4⟩
      step as ⟨y3, hy3, _⟩
      have ey3 := masked x3 mask y3 hmask hy3
      step as ⟨c4, hc4, _⟩
      rw [Nat.shiftRight_eq_div_pow] at hc4
      step as ⟨t, ht⟩
      step as ⟨x0, hx0⟩
      step as ⟨y4, hy4, _⟩
      have ey4 := masked x4 mask y4 hmask hy4
      step as ⟨c0, hc0, _⟩
      rw [Nat.shiftRight_eq_div_pow] at hc0
      step as ⟨z1, hz1⟩
      step as ⟨y0, hy0, _⟩
      have ey0 := masked x0 mask y0 hmask hy0
      step as ⟨k1, hk1⟩
      have hz : z1.val < 2 ^ 26 := by omega
      refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun _ => hz, ?_⟩, by omega⟩
      rw [← hv, show num a0.val a1.val a2.val a3.val a4.val =
        num y0.val z1.val y2.val y3.val y4.val + P * c4.val by unfold num P; omega,
        Nat.add_mul_mod_self_left]
    · rename_i hge
      have hk : k.val = 2 := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨by simp, by simp, b0, b1, b2, b3, b4, fun _ => hc (by omega), hv⟩
  · exact h

theorem and_ones (x : Nat) (h : x < 2 ^ 32) : x &&& (2 ^ 32 - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem not_val (x : Std.U32) : (~~~x).val = 2 ^ 32 - 1 - x.val := by
  simp only [UScalar.val, UScalar.bv_not, BitVec.toNat_not]
  rfl

/-- One limb of the choice between `h` and `g`. -/
theorem choose_limb (h g m kh kg a b c r : Std.U32) (pick : Bool) (hm : m.val = 2 ^ 26 - 1)
    (ek : kg.val = if pick then 2 ^ 32 - 1 else 0) (en : kh.val = 2 ^ 32 - 1 - kg.val)
    (ha : a.val = (h &&& kh).val) (hb : b.val = (g &&& m).val) (hc : c.val = (b &&& kg).val)
    (hr : r.val = (a ||| c).val) : r.val = if pick then g.val % 2 ^ 26 else h.val := by
  have e := masked g m b hm hb
  rw [hr, UScalar.val_or, ha, hc, UScalar.val_and, UScalar.val_and, en, ek, e]
  cases pick
  · simp
  · simp only [↓reduceIte, Nat.sub_self, Nat.and_zero, Nat.zero_or]
    exact and_ones _ (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- `reduced()` from a state that meets `Inv`: the accumulator reduced into `[0, p)`, every limb
within 26 bits. -/
theorem reduced_spec (st : poly1305.limbs26.Limbs26) (inv : Small st.h) :
    poly1305.limbs26.Limbs26.reduced st ⦃ a => hval a = hval st.h % P ∧
      ∀ i < 5, a.val[i]!.val < 2 ^ 26 ⦄ := by
  unfold poly1305.limbs26.Limbs26.reduced
  have hhl : st.h.val.length = 5 := by simp
  obtain ⟨b0, b1, b2, b3, b4⟩ := inv
  step as ⟨a0, ha0⟩
  step as ⟨a1, ha1⟩
  step as ⟨a2, ha2⟩
  step as ⟨a3, ha3⟩
  step as ⟨a4, ha4⟩
  have hh : hval st.h = num a0.val a1.val a2.val a3.val a4.val := by
    unfold hval
    rw [getElem!_pos st.h.val 0 (by omega), getElem!_pos st.h.val 1 (by omega),
      getElem!_pos st.h.val 2 (by omega), getElem!_pos st.h.val 3 (by omega),
      getElem!_pos st.h.val 4 (by omega), ← ha0, ← ha1, ← ha2, ← ha3, ← ha4]
  rw [getElem!_pos st.h.val 0 (by omega), ← ha0] at b0
  rw [getElem!_pos st.h.val 1 (by omega), ← ha1] at b1
  rw [getElem!_pos st.h.val 2 (by omega), ← ha2] at b2
  rw [getElem!_pos st.h.val 3 (by omega), ← ha3] at b3
  rw [getElem!_pos st.h.val 4 (by omega), ← ha4] at b4
  step with reduced_loop_spec (hval st.h) a0 a1 a2 a3 a4 0#i32
    ⟨by simp, by simp, b0, b1, b2, b3, b4, by simp, by rw [hh]⟩ as ⟨h0, h1, h2, h3, h4, hp⟩
  obtain ⟨_, _, b0, _, b2, b3, b4, hc, hv⟩ := hp
  have b1 := hc (by simp)
  step as ⟨g0, hg0⟩
  step as ⟨c0, hc0, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hc0
  step as ⟨g1, hg1⟩
  step as ⟨c1, hc1, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hc1
  step as ⟨g2, hg2⟩
  step as ⟨c2, hc2, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hc2
  step as ⟨g3, hg3⟩
  step as ⟨c3, hc3, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hc3
  step as ⟨t4, ht4⟩
  step as ⟨one, hone⟩
  step as ⟨g4, hg4⟩
  have hone' : one.val = 2 ^ 26 := by rw [hone]; simp [U32.size, U32.numBits]
  have eg4 : g4.val = (t4.val + (2 ^ 32 - 2 ^ 26)) % 2 ^ 32 := by
    rw [hg4, core.num.U32.wrapping_sub_val_eq, hone']; simp [U32.size, U32.numBits]
  step as ⟨top, htop, _⟩
  rw [Nat.shiftRight_eq_div_pow] at htop
  step as ⟨kg, hkg⟩
  step as ⟨kh, hkh⟩
  obtain ⟨pick, hpick⟩ : ∃ pick : Bool, pick = decide (2 ^ 26 ≤ t4.val) := ⟨_, rfl⟩
  have ekg : kg.val = if pick then 2 ^ 32 - 1 else 0 := by
    rw [hkg, core.num.U32.wrapping_sub_val_eq]
    by_cases hp : 2 ^ 26 ≤ t4.val
    · have : top.val = 0 := by omega
      rw [this, hpick, decide_eq_true hp]; simp [U32.size, U32.numBits]
    · have : top.val = 1 := by omega
      rw [this, hpick, decide_eq_false hp]; simp [U32.size, U32.numBits]
  have ekh : kh.val = 2 ^ 32 - 1 - kg.val := by rw [hkh, not_val]
  step as ⟨u0, hu0, _⟩
  step as ⟨mask, hmask⟩
  step as ⟨v0, hv0, _⟩
  step as ⟨w0, hw0, _⟩
  step as ⟨o0, ho0, _⟩
  step as ⟨u1, hu1, _⟩
  step as ⟨v1, hv1, _⟩
  step as ⟨w1, hw1, _⟩
  step as ⟨o1, ho1, _⟩
  step as ⟨u2, hu2, _⟩
  step as ⟨v2, hv2, _⟩
  step as ⟨w2, hw2, _⟩
  step as ⟨o2, ho2, _⟩
  step as ⟨u3, hu3, _⟩
  step as ⟨v3, hv3, _⟩
  step as ⟨w3, hw3, _⟩
  step as ⟨o3, ho3, _⟩
  step as ⟨u4, hu4, _⟩
  step as ⟨v4, hv4, _⟩
  step as ⟨w4, hw4, _⟩
  step as ⟨o4, ho4, _⟩
  have e0 := choose_limb h0 g0 mask kh kg u0 v0 w0 o0 pick hmask ekg ekh hu0 hv0 hw0 ho0
  have e1 := choose_limb h1 g1 mask kh kg u1 v1 w1 o1 pick hmask ekg ekh hu1 hv1 hw1 ho1
  have e2 := choose_limb h2 g2 mask kh kg u2 v2 w2 o2 pick hmask ekg ekh hu2 hv2 hw2 ho2
  have e3 := choose_limb h3 g3 mask kh kg u3 v3 w3 o3 pick hmask ekg ekh hu3 hv3 hw3 ho3
  have e4 := choose_limb h4 g4 mask kh kg u4 v4 w4 o4 pick hmask ekg ekh hu4 hv4 hw4 ho4
  have hl : ∀ (a b c d e : Std.U32) h, hval (Array.make 5#usize [a, b, c, d, e] h) =
      num a.val b.val c.val d.val e.val := by intros; simp [hval, Array.make]
  have hb : o0.val < 2 ^ 26 ∧ o1.val < 2 ^ 26 ∧ o2.val < 2 ^ 26 ∧ o3.val < 2 ^ 26 ∧
      o4.val < 2 ^ 26 := by
    rw [e0, e1, e2, e3, e4]; cases pick <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  refine ⟨?_, ?_⟩
  · rw [hl, ← hv]
    by_cases hp : 2 ^ 26 ≤ t4.val
    · have e : num h0.val h1.val h2.val h3.val h4.val =
          P + num o0.val o1.val o2.val o3.val o4.val := by
        rw [hpick, decide_eq_true hp] at e0 e1 e2 e3 e4
        simp only [↓reduceIte] at e0 e1 e2 e3 e4
        rw [e0, e1, e2, e3, e4]; unfold num P; omega
      have hlt : num o0.val o1.val o2.val o3.val o4.val < P := by
        unfold num P at e ⊢; omega
      rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
    · rw [hpick, decide_eq_false hp] at e0 e1 e2 e3 e4
      simp only [Bool.false_eq_true, ↓reduceIte] at e0 e1 e2 e3 e4
      rw [e0, e1, e2, e3, e4, Nat.mod_eq_of_lt]
      unfold num P; omega
  · intro i hi
    obtain ⟨q0, q1, q2, q3, q4⟩ := hb
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with e | e | e | e | e <;>
      subst e <;> simpa [Array.make] using ‹_›

/-! ## The key -/

theorem and_split (k lo hi m0 m1 : Nat) (hlo : lo < 2 ^ k) (hm0 : m0 < 2 ^ k) :
    (lo + 2 ^ k * hi) &&& (m0 + 2 ^ k * m1) = (lo &&& m0) + 2 ^ k * (hi &&& m1) := by
  have hz := Nat.mod_add_div ((lo + 2 ^ k * hi) &&& (m0 + 2 ^ k * m1)) (2 ^ k)
  rw [Nat.and_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hm0,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt hlo, Nat.div_eq_of_lt hm0, Nat.zero_add, Nat.zero_add] at hz
  exact hz.symm

theorem and_low (x m : Nat) (h : m < 2 ^ 26) : x &&& m = (x % 2 ^ 26) &&& m := by
  rw [← and_mask x, Nat.and_assoc, Nat.and_comm (2 ^ 26 - 1), and_mask, Nat.mod_eq_of_lt h]

/-- The clamp split at bits 26, 52, 78 and 104. -/
theorem clamp_limbs (n : Nat) :
    n &&& Aead.Spec.Poly1305.clampMask =
      num (n % 2 ^ 26 &&& 67108863) (n / 2 ^ 26 % 2 ^ 26 &&& 67108611)
        (n / 2 ^ 52 % 2 ^ 26 &&& 67092735) (n / 2 ^ 78 % 2 ^ 26 &&& 66076671)
        (n / 2 ^ 104 &&& 1048575) := by
  have hm : Aead.Spec.Poly1305.clampMask =
      67108863 + 2 ^ 26 * (67108611 + 2 ^ 26 * (67092735 + 2 ^ 26 * (66076671 +
        2 ^ 26 * 1048575))) := by
    unfold Aead.Spec.Poly1305.clampMask; norm_num
  have hn : n = n % 2 ^ 26 + 2 ^ 26 * (n / 2 ^ 26 % 2 ^ 26 + 2 ^ 26 * (n / 2 ^ 52 % 2 ^ 26 +
      2 ^ 26 * (n / 2 ^ 78 % 2 ^ 26 + 2 ^ 26 * (n / 2 ^ 104)))) := by omega
  conv_lhs => rw [hn, hm]
  have hlt : ∀ x, x % 2 ^ 26 < 2 ^ 26 := fun x => Nat.mod_lt _ (by norm_num)
  rw [and_split _ _ _ _ _ (hlt _) (by norm_num), and_split _ _ _ _ _ (hlt _) (by norm_num),
    and_split _ _ _ _ _ (hlt _) (by norm_num), and_split _ _ _ _ _ (hlt _) (by norm_num)]
  unfold num; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- `new(key)`: the clamped `r`, `s`, and a zero accumulator. -/
theorem new_spec (key : Array Std.U8 32#usize) :
    poly1305.limbs26.Limbs26.new key ⦃ st => Inv st ∧ hval st.h = 0 ∧
      rval st = Aead.Spec.Poly1305.rOf (keyVec key) ∧
      sval st = Aead.Spec.Poly1305.sOf (keyVec key) ⦄ := by
  unfold poly1305.limbs26.Limbs26.new
  have hks : (key.to_slice).val = key.val := by simp
  obtain ⟨n, hn⟩ : ∃ n, n = leNum key.val := ⟨_, rfl⟩
  step as ⟨z0, hz0⟩
  step as ⟨w0, hw0⟩
  step as ⟨r0, hr0, _⟩
  step as ⟨z1, hz1⟩
  step as ⟨w1, hw1⟩
  step as ⟨x1, hx1, _⟩
  step as ⟨r1, hr1, _⟩
  step as ⟨z2, hz2⟩
  step as ⟨w2, hw2⟩
  step as ⟨x2, hx2, _⟩
  step as ⟨r2, hr2, _⟩
  step as ⟨z3, hz3⟩
  step as ⟨w3, hw3⟩
  step as ⟨x3, hx3, _⟩
  step as ⟨r3, hr3, _⟩
  step as ⟨z4, hz4⟩
  step as ⟨w4, hw4⟩
  step as ⟨x4, hx4, _⟩
  step as ⟨r4, hr4, _⟩
  step as ⟨z5, hz5⟩
  step as ⟨s0, hs0⟩
  step as ⟨z6, hz6⟩
  step as ⟨s1, hs1⟩
  step as ⟨z7, hz7⟩
  step as ⟨s2, hs2⟩
  step as ⟨z8, hz8⟩
  step as ⟨s3, hs3⟩
  rw [hz0, hks, ← hn] at hw0
  rw [hz1, hks, ← hn] at hw1
  rw [hz2, hks, ← hn] at hw2
  rw [hz3, hks, ← hn] at hw3
  rw [hz4, hks, ← hn] at hw4
  rw [hz5, hks, ← hn] at hs0
  rw [hz6, hks, ← hn] at hs1
  rw [hz7, hks, ← hn] at hs2
  rw [hz8, hks, ← hn] at hs3
  norm_num at hw0 hw1 hw2 hw3 hw4 hs0 hs1 hs2 hs3
  obtain ⟨N, hN⟩ : ∃ N, N = n % 2 ^ 128 := ⟨_, rfl⟩
  have er0 : r0.val = N % 2 ^ 26 &&& 67108863 := by
    rw [hr0, UScalar.val_and, show (67108863#u32).val = 67108863 by simp,
      and_low _ _ (by norm_num), hw0, hN]; congr 1; omega
  have er1 : r1.val = N / 2 ^ 26 % 2 ^ 26 &&& 67108611 := by
    rw [hr1, UScalar.val_and, show (67108611#u32).val = 67108611 by simp,
      and_low _ _ (by norm_num), hx1, Nat.shiftRight_eq_div_pow, hw1, hN]; congr 1; omega
  have er2 : r2.val = N / 2 ^ 52 % 2 ^ 26 &&& 67092735 := by
    rw [hr2, UScalar.val_and, show (67092735#u32).val = 67092735 by simp,
      and_low _ _ (by norm_num), hx2, Nat.shiftRight_eq_div_pow, hw2, hN]; congr 1; omega
  have er3 : r3.val = N / 2 ^ 78 % 2 ^ 26 &&& 66076671 := by
    rw [hr3, UScalar.val_and, show (66076671#u32).val = 66076671 by simp,
      and_low _ _ (by norm_num), hx3, Nat.shiftRight_eq_div_pow, hw3, hN]; congr 1; omega
  have er4 : r4.val = N / 2 ^ 104 &&& 1048575 := by
    rw [hr4, UScalar.val_and, show (1048575#u32).val = 1048575 by simp, hx4,
      Nat.shiftRight_eq_div_pow, hw4, hN]; congr 1; omega
  have br0 : r0.val ≤ 67108863 := by rw [er0]; exact Nat.and_le_right
  have br1 : r1.val ≤ 67108611 := by rw [er1]; exact Nat.and_le_right
  have br2 : r2.val ≤ 67092735 := by rw [er2]; exact Nat.and_le_right
  have br3 : r3.val ≤ 66076671 := by rw [er3]; exact Nat.and_le_right
  have br4 : r4.val ≤ 1048575 := by rw [er4]; exact Nat.and_le_right
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · simp [Array.make]; omega
  · simp [Array.make]; omega
  · simp [Array.make]; omega
  · simp [Array.make]; omega
  · simp [Array.make]; omega
  · simp [Array.repeat]
  · simp [Array.repeat]
  · simp [Array.repeat]
  · simp [Array.repeat]
  · simp [Array.repeat]
  · simp [hval, num, Array.repeat]
  · have hl : ∀ (a b c d e : Std.U32) h, hval (Array.make 5#usize [a, b, c, d, e] h) =
        num a.val b.val c.val d.val e.val := by intros; simp [hval, Array.make]
    simp only [rval]
    rw [hl, Aead.Spec.Poly1305.rOf, Aead.Spec.Poly1305.clamp]
    show _ = Aead.Spec.leBytesToNum (Aead.Spec.slice (bytesOf key.val) 0 16) &&& _
    rw [leBytes_slice, leNum_slice, ← hn, er0, er1, er2, er3, er4, hN, ← clamp_limbs]
    norm_num
  · have hl : ∀ (a b c d : Std.U32) h,
        (Array.make 4#usize [a, b, c, d] h).val[0]!.val +
          2 ^ 32 * (Array.make 4#usize [a, b, c, d] h).val[1]!.val +
          2 ^ 64 * (Array.make 4#usize [a, b, c, d] h).val[2]!.val +
          2 ^ 96 * (Array.make 4#usize [a, b, c, d] h).val[3]!.val =
        a.val + 2 ^ 32 * b.val + 2 ^ 64 * c.val + 2 ^ 96 * d.val := by
      intros; simp [Array.make]
    simp only [sval]
    rw [hl, Aead.Spec.Poly1305.sOf]
    show _ = Aead.Spec.leBytesToNum (Aead.Spec.slice (bytesOf key.val) 16 32)
    rw [leBytes_slice, leNum_slice, ← hn, hs0, hs1, hs2, hs3]
    norm_num
    omega

/-! ## The tag -/

theorem join32 (x y k : Nat) (hk : k ≤ 32) (h : x < 2 ^ k) :
    (x ||| (y <<< k) % 2 ^ 32) = x + 2 ^ k * (y % 2 ^ (32 - k)) := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm y, show (2 : Nat) ^ 32 = 2 ^ k * 2 ^ (32 - k) by
    rw [← Nat.pow_add]; congr 1; omega, Nat.mul_mod_mul_left, Nat.mul_comm (2 ^ k),
    ← Nat.shiftLeft_eq, or_add _ _ _ h, Nat.shiftLeft_eq, Nat.mul_comm (2 ^ k)]

theorem leNum_append (a b : List Std.U8) : leNum (a ++ b) = leNum a + 256 ^ a.length * leNum b := by
  simp only [leNum, List.map_append, leNat_append, List.length_map]

/-- `to_le_bytes`'s octets as a number. -/
theorem leNum_octets (x : Std.U32) :
    leNum (List.map (@UScalar.mk UScalarTy.U8) x.bv.toLEBytes) = x.val := by
  simp only [leNum, List.map_map]
  have : (U8.bv ∘ @UScalar.mk UScalarTy.U8) = id := rfl
  rw [this, List.map_id, ← Limbs64.fromLEBytes_toNat, BitVec.fromLEBytes_toLEBytes (by decide)]
  simp

/-- The sum of the first `i` words of `w` and `s`. -/
def part (w s : List Std.U32) : Nat → Nat
  | 0 => 0
  | i + 1 => part w s i + 2 ^ (32 * i) * (w[i]!.val + s[i]!.val)

theorem take_set4 (l : List Std.U8) (i : Nat) (a b c d : Std.U8) (h : i + 4 ≤ l.length) :
    ((((l.set i a).set (i + 1) b).set (i + 2) c).set (i + 3) d).take (i + 4) =
      l.take i ++ [a, b, c, d] := by
  apply List.ext_getElem
  · simp; omega
  · intro j hj hj'
    have hj4 : j < i + 4 := by simp at hj; omega
    have hlen : (l.take i).length = i := by simp; omega
    rw [List.getElem_take, List.getElem_set, List.getElem_set, List.getElem_set,
      List.getElem_set, List.getElem_append]
    rcases (by omega : j < i ∨ j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3) with e | e | e | e | e
    · simp [hlen, e, show i + 3 ≠ j by omega, show i + 2 ≠ j by omega, show i + 1 ≠ j by omega,
        show i ≠ j by omega]
    all_goals subst e; simp [hlen]

theorem tag_loop_spec (st : poly1305.limbs26.Limbs26) (words : Array Std.U32 4#usize)
    (out : Array Std.U8 16#usize) :
    poly1305.limbs26.Limbs26.tag_loop st words out 0#u64 0#usize
      ⦃ t => leNum t.val = part words.val st.s.val 4 % 2 ^ 128 ⦄ := by
  unfold poly1305.limbs26.Limbs26.tag_loop
  apply loop.spec_decr_nat
    (fun (p : Array Std.U8 16#usize × Std.U64 × Std.Usize) => 4 - p.2.2.val)
    (fun p => p.2.2.val ≤ 4 ∧ p.2.1.val ≤ 1 ∧
      leNum (p.1.val.take (4 * p.2.2.val)) + 2 ^ (32 * p.2.2.val) * p.2.1.val =
        part words.val st.s.val p.2.2.val)
  · rintro ⟨o, c, i⟩ ⟨hi, hc, hv⟩
    simp only at hi hc hv ⊢
    unfold poly1305.limbs26.Limbs26.tag_loop.body
    have hol : o.val.length = 16 := by simp
    have hwl : words.val.length = 4 := by simp
    have hsl : st.s.val.length = 4 := by simp
    split
    · rename_i hlt
      have hi4 : i.val < 4 := by scalar_tac
      step as ⟨w, hw⟩
      step as ⟨w', hw'⟩
      step as ⟨s, hs⟩
      step as ⟨s', hs'⟩
      have bw := u32_lt w
      have bs := u32_lt s
      step as ⟨t, ht⟩
      step as ⟨sum, hsum⟩
      step as ⟨lo, hlo⟩
      step as ⟨by4, hby⟩
      have hbl : by4.val.length = 4 := by simp
      step as ⟨b0, hb0⟩
      step as ⟨j0, hj0⟩
      step as ⟨o1, ho1⟩
      step as ⟨b1, hb1⟩
      step as ⟨j1, hj1⟩
      step as ⟨o2, ho2⟩
      step as ⟨b2, hb2⟩
      step as ⟨j2, hj2⟩
      step as ⟨o3, ho3⟩
      step as ⟨b3, hb3⟩
      step as ⟨j3, hj3⟩
      step as ⟨o4, ho4⟩
      step as ⟨c1, hc1, _⟩
      rw [Nat.shiftRight_eq_div_pow] at hc1
      step as ⟨i1, hi1⟩
      have hle : leNum by4.val = lo.val := by rw [hby]; exact leNum_octets lo
      have hbytes : [b0, b1, b2, b3] = by4.val := by
        apply List.ext_getElem (by simp)
        intro j hj _
        have : j < 4 := by simpa using hj
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with e | e | e | e <;> subst e <;>
          simp [hb0, hb1, hb2, hb3]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [ho4, ho3, ho2, ho1]
      simp only [Array.set_val_eq]
      rw [hj1, hj2, hj3, hj0, hi1, show 4 * (i.val + 1) = 4 * i.val + 4 by ring,
        take_set4 _ _ _ _ _ _ (by omega), hbytes, leNum_append, hle, hlo, hc1,
        part, ← hv, getElem!_pos words.val i.val (by omega), getElem!_pos st.s.val i.val (by omega),
        ← hw, ← hs, show (o.val.take (4 * i.val)).length = 4 * i.val by simp; omega,
        show (256 : Nat) ^ (4 * i.val) = 2 ^ (32 * i.val) by
          rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← Nat.pow_mul]; congr 1; ring,
        show 2 ^ (32 * (i.val + 1)) = 2 ^ (32 * i.val) * 2 ^ 32 by rw [Nat.mul_succ, Nat.pow_add]]
      have hdm := Nat.div_add_mod sum.val (2 ^ 32)
      have he : sum.val = w.val + s.val + c.val := by rw [hsum, ht, hw', hs']
      generalize leNum (o.val.take (4 * i.val)) = A
      generalize 2 ^ (32 * i.val) = M
      calc A + M * (sum.val % 2 ^ 32) + M * 2 ^ 32 * (sum.val / 2 ^ 32)
          = A + M * (2 ^ 32 * (sum.val / 2 ^ 32) + sum.val % 2 ^ 32) := by ring
        _ = A + M * (w.val + s.val + c.val) := by rw [hdm, he]
        _ = A + M * c.val + M * (w.val + s.val) := by ring
    · rename_i hge
      have hi4 : i.val = 4 := by scalar_tac
      simp only [WP.spec_ok]
      rw [hi4] at hv
      rw [← hv, List.take_of_length_le (by omega)]
      have := leNum_lt o.val
      rw [hol] at this
      norm_num at this ⊢
      omega
  · simp [part, leNum, leNat]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- `tag()` from a state that meets `Inv`: section 2.5.1's `(a + s) mod 2^128`, little-endian. -/
theorem tag_spec (st : poly1305.limbs26.Limbs26) (inv : Small st.h) :
    poly1305.limbs26.Limbs26.tag st
      ⦃ t => leNum t.val = (hval st.h % P + sval st) % 2 ^ 128 ⦄ := by
  unfold poly1305.limbs26.Limbs26.tag
  step with reduced_spec st inv as ⟨a, ha, hb⟩
  have hal : a.val.length = 5 := by simp
  have b0 := hb 0 (by norm_num)
  have b1 := hb 1 (by norm_num)
  have b2 := hb 2 (by norm_num)
  have b3 := hb 3 (by norm_num)
  have b4 := hb 4 (by norm_num)
  have hsz : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  step as ⟨h0, hh0⟩
  step as ⟨h1, hh1⟩
  step as ⟨h2, hh2⟩
  step as ⟨h3, hh3⟩
  step as ⟨h4, hh4⟩
  rw [getElem!_pos a.val 0 (by omega), ← hh0] at b0
  rw [getElem!_pos a.val 1 (by omega), ← hh1] at b1
  rw [getElem!_pos a.val 2 (by omega), ← hh2] at b2
  rw [getElem!_pos a.val 3 (by omega), ← hh3] at b3
  rw [getElem!_pos a.val 4 (by omega), ← hh4] at b4
  have hv : hval a = num h0.val h1.val h2.val h3.val h4.val := by
    unfold hval
    rw [getElem!_pos a.val 0 (by omega), getElem!_pos a.val 1 (by omega),
      getElem!_pos a.val 2 (by omega), getElem!_pos a.val 3 (by omega),
      getElem!_pos a.val 4 (by omega), ← hh0, ← hh1, ← hh2, ← hh3, ← hh4]
  step as ⟨x0, hx0, _⟩
  step as ⟨w0, hw0, _⟩
  step as ⟨y1, hy1, _⟩
  step as ⟨x1, hx1, _⟩
  step as ⟨w1, hw1, _⟩
  step as ⟨y2, hy2, _⟩
  step as ⟨x2, hx2, _⟩
  step as ⟨w2, hw2, _⟩
  step as ⟨y3, hy3, _⟩
  step as ⟨x3, hx3, _⟩
  step as ⟨w3, hw3, _⟩
  rw [hsz] at hx0 hx1 hx2 hx3
  rw [Nat.shiftRight_eq_div_pow] at hy1 hy2 hy3
  have e0 : w0.val = h0.val + 2 ^ 26 * (h1.val % 2 ^ 6) := by
    rw [hw0, UScalar.val_or, hx0, join32 _ _ 26 (by norm_num) b0]
  have e1 : w1.val = h1.val / 2 ^ 6 + 2 ^ 20 * (h2.val % 2 ^ 12) := by
    rw [hw1, UScalar.val_or, hx1, hy1, join32 _ _ 20 (by norm_num) (by omega)]
  have e2 : w2.val = h2.val / 2 ^ 12 + 2 ^ 14 * (h3.val % 2 ^ 18) := by
    rw [hw2, UScalar.val_or, hx2, hy2, join32 _ _ 14 (by norm_num) (by omega)]
  have e3 : w3.val = h3.val / 2 ^ 18 + 2 ^ 8 * (h4.val % 2 ^ 24) := by
    rw [hw3, UScalar.val_or, hx3, hy3, join32 _ _ 8 (by norm_num) (by omega)]
  apply WP.spec_mono (tag_loop_spec st _ _)
  intro t ht
  rw [ht, ← ha, hv]
  simp only [part, sval, Array.make]
  norm_num
  unfold num
  omega

end Chacha20Poly1305.Limbs26
