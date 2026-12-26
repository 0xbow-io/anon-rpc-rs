/-
`src/mlkem/poly.rs`'s forward NTT on the extracted code: `ntt_layer` against one layer of FIPS 203
Algorithm 9 (`ctLayer`, `NttSpec`), and `ntt` against `NTT`.

The layer spec is generic in `LEN` and `BLOCK`, since the extraction keeps one `ntt_layer` for the
seven instances. The twiddles are stored times `2^16`, so `fqmul`'s `2^-16` leaves the product
`ζ · x` (`ntt_mont_cancel`). Each layer adds a product in `(-q, q)`, so a bound `B` becomes
`B + 3328`, and `B + 3328 ≤ 32768` keeps every sum and difference inside `i16`; seven layers from
`(-q, q)` stay in `(-8q, 8q)`.
-/
import MlKemCrate.Proofs.NttSpec

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
open ml_kem

namespace MlKemCrate

abbrev NttArr := Array Std.I16 256#usize

theorem ntt_arr_get_set (r : NttArr) (i : Std.Usize) (x : Std.I16) (k : Nat) (hi : i.val < 256)
    (hk : k < 256) : (r.set i x).val[k]! = if i.val = k then x else r.val[k]! := by
  have hl : r.val.length = 256 := r.property
  rw [Array.set_val_eq]
  by_cases h : i.val = k
  · subst h; simp_lists
  · rw [List.set_getElem!_ne _ _ _ _ (by simp [Nat.not_eq]; omega)]; simp [h]

/-- The inner loop's invariant: positions `base ≤ k < j` hold their butterfly sums, the matching
positions `LEN` above hold the differences, and every other position is untouched. -/
def ctInv (LEN base : Nat) (w : Zq) (C : Int) (r0 r : NttArr) (j : Nat) : Prop :=
  ∀ k < 256,
    (base ≤ k ∧ k < j → coeff r.val[k]! = coeff r0.val[k]! + w * coeff r0.val[k + LEN]! ∧
      -C < r.val[k]!.val ∧ r.val[k]!.val < C) ∧
    (base + LEN ≤ k ∧ k < j + LEN → coeff r.val[k]! = coeff r0.val[k - LEN]! - w * coeff r0.val[k]! ∧
      -C < r.val[k]!.val ∧ r.val[k]!.val < C) ∧
    (¬ (base ≤ k ∧ k < j) → ¬ (base + LEN ≤ k ∧ k < j + LEN) → r.val[k]! = r0.val[k]!)

theorem ntt_inner_spec (LEN : Std.Usize) (r0 : NttArr) (zeta : Std.I16) (base : Std.Usize) (w : Zq)
    (B : Int) (hLEN : 0 < LEN.val) (hbase : base.val + 2 * LEN.val ≤ 256)
    (hz : -1664 ≤ zeta.val ∧ zeta.val ≤ 1664) (hw : ∀ x, coeff zeta * x * montInv = w * x)
    (hB : B + 3328 ≤ 32768)
    (hr0 : ∀ k, base.val ≤ k → k < base.val + 2 * LEN.val → -B < r0.val[k]!.val ∧ r0.val[k]!.val < B)
    (r : NttArr) (j : Std.Usize) (hj : base.val ≤ j.val ∧ j.val ≤ base.val + LEN.val)
    (hinv : ctInv LEN.val base.val w (B + 3328) r0 r j.val) :
    mlkem.poly.ntt_layer_loop0_loop0 LEN r zeta base j ⦃ r' =>
      ctInv LEN.val base.val w (B + 3328) r0 r' (base.val + LEN.val) ⦄ := by
  unfold mlkem.poly.ntt_layer_loop0_loop0
  apply loop.spec_decr_nat (fun (p : NttArr × Std.Usize) => base.val + LEN.val - p.2.val)
    (fun p => base.val ≤ p.2.val ∧ p.2.val ≤ base.val + LEN.val ∧
      ctInv LEN.val base.val w (B + 3328) r0 p.1 p.2.val)
  · rintro ⟨r, j⟩ ⟨hj1, hj2, hinv⟩
    simp only at hj1 hj2 hinv ⊢
    unfold mlkem.poly.ntt_layer_loop0_loop0.body
    have hrl : r.val.length = 256 := r.property
    step as ⟨i, hi⟩
    split
    · rename_i hlt
      have hlt' : j.val < base.val + LEN.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have e2 : i2 = r0.val[j.val + LEN.val]! := by
        rw [hi2, getElem_eq_getElem! _ _ (by omega), hi1]
        exact (hinv _ (by omega)).2.2 (by omega) (by omega)
      have b2 := hr0 (j.val + LEN.val) (by omega) (by omega)
      rw [← e2] at b2
      have m := mul_bound zeta.val i2.val 1664 (B - 1) (by omega) (by omega)
      step with fqmul_spec as ⟨t, ht1, ht2, _, ht4⟩
      step as ⟨i3, hi3⟩
      have e3 : i3 = r0.val[j.val]! := by
        rw [hi3, getElem_eq_getElem! _ _ (by omega)]
        exact (hinv _ (by omega)).2.2 (by omega) (by omega)
      have b3 := hr0 j.val (by omega) (by omega)
      rw [← e3] at b3
      step as ⟨i4, hi4⟩
      step as ⟨r1, hr1⟩
      step as ⟨i5, hi5⟩
      have hr1l : r1.val.length = 256 := r1.property
      have e5 : i5 = i3 := by
        rw [hi5, getElem_eq_getElem! _ _ (by omega), hr1, ntt_arr_get_set _ _ _ _ (by omega) (by omega),
          ntt_ite_f (by omega), e3]
        exact (hinv _ (by omega)).2.2 (by omega) (by omega)
      subst e5
      step as ⟨i6, hi6⟩
      step as ⟨a, ha⟩
      step as ⟨j1, hj1'⟩
      refine ⟨by omega, by omega, fun k hk => ?_, by omega⟩
      have hget : a.val[k]! = if j.val = k then i6 else if i1.val = k then i4 else r.val[k]! := by
        rw [ha, ntt_arr_get_set _ _ _ _ (by omega) hk, hr1, ntt_arr_get_set _ _ _ _ (by omega) hk]
      obtain ⟨h1, h2, h3⟩ := hinv k hk
      rw [hget]
      refine ⟨fun hkr => ?_, fun hkr => ?_, fun hn1 hn2 => ?_⟩
      · by_cases hkj : j.val = k
        · subst hkj
          rw [ntt_ite_t rfl]
          refine ⟨?_, by omega, by omega⟩
          unfold coeff at ht4 ⊢
          rw [hi6, zq_add, ← e3]
          unfold coeff at hw
          rw [ht4, hw, e2]
        · rw [ntt_ite_f hkj, ntt_ite_f (by omega)]
          exact h1 ⟨hkr.1, by omega⟩
      · by_cases hkj : i1.val = k
        · rw [ntt_ite_f (by omega), ntt_ite_t hkj]
          refine ⟨?_, by omega, by omega⟩
          unfold coeff at ht4 ⊢
          have hk' : k = j.val + LEN.val := by omega
          subst hk'
          rw [hi4, zq_sub, show j.val + LEN.val - LEN.val = j.val by omega, ← e3]
          unfold coeff at hw
          rw [ht4, hw, e2]
        · rw [ntt_ite_f (by omega), ntt_ite_f hkj]
          exact h2 ⟨hkr.1, by omega⟩
      · rw [ntt_ite_f (by omega), ntt_ite_f (by omega)]
        exact h3 (by omega) (by omega)
    · rename_i hge
      have : j.val = base.val + LEN.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [← this]; exact hinv
  · exact ⟨hj.1, hj.2, hinv⟩

/-- The outer loop's invariant: the blocks below `block` hold the layer's output, the rest the
input. -/
def ctOuter (LEN BLOCK : Nat) (Z : Nat → Zq) (C : Int) (r0 r : NttArr) (block : Nat) : Prop :=
  ∀ k < 256,
    (k < block * BLOCK → coeff r.val[k]! = ctVal LEN Z (polyOf r0) k ∧
      -C < r.val[k]!.val ∧ r.val[k]!.val < C) ∧
    (block * BLOCK ≤ k → r.val[k]! = r0.val[k]!)

theorem ntt_outer_spec (LEN BLOCK nb : Std.Usize) (zetas : Slice Std.I16) (Z : Nat → Zq) (B : Int)
    (r0 : NttArr) (hLEN : 0 < LEN.val) (hBL : BLOCK.val = 2 * LEN.val)
    (hnb : nb.val * BLOCK.val = 256) (hzl : zetas.length = nb.val)
    (hz : ∀ s < nb.val, -1664 ≤ (zetas.val[s]!).val ∧ (zetas.val[s]!).val ≤ 1664 ∧
      ∀ x, coeff zetas.val[s]! * x * montInv = Z s * x)
    (hB : B + 3328 ≤ 32768) (hr0 : Bounded r0 B) :
    mlkem.poly.ntt_layer_loop0 LEN BLOCK nb r0 zetas 0#usize ⦃ r' =>
      ∀ k < 256, coeff r'.val[k]! = ctVal LEN.val Z (polyOf r0) k ∧
        -(B + 3328) < r'.val[k]!.val ∧ r'.val[k]!.val < B + 3328 ⦄ := by
  unfold mlkem.poly.ntt_layer_loop0
  apply loop.spec_decr_nat (fun (p : NttArr × Std.Usize) => nb.val - p.2.val)
    (fun p => p.2.val ≤ nb.val ∧ ctOuter LEN.val BLOCK.val Z (B + 3328) r0 p.1 p.2.val)
  · rintro ⟨r, block⟩ ⟨hb, hinv⟩
    simp only at hb hinv ⊢
    unfold mlkem.poly.ntt_layer_loop0.body
    split
    · rename_i hlt
      have hlt' : block.val < nb.val := by scalar_tac
      have hbb : block.val * BLOCK.val + BLOCK.val ≤ 256 := by
        rw [← hnb, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt'
      have hzl' : zetas.val.length = nb.val := hzl
      step as ⟨zeta, hzeta⟩
      have hzeta' : zeta = zetas.val[block.val]! := by
        rw [hzeta, getElem_eq_getElem! _ _ (by omega)]
      obtain ⟨hz1, hz2, hzw⟩ := hz block.val hlt'
      rw [← hzeta'] at hz1 hz2 hzw
      step as ⟨base, hbase⟩
      step with ntt_inner_spec LEN r zeta base (Z block.val) B hLEN (by omega) ⟨hz1, hz2⟩ hzw hB
        (fun k h1 h2 => by
          rw [(hinv k (by omega)).2 (by omega)]
          exact hr0 k (by omega))
        r base ⟨le_refl _, by omega⟩
        (fun k hk => ⟨fun h => by omega, fun h => by omega, fun _ _ => rfl⟩) as ⟨r1, hr1⟩
      step as ⟨block1, hblock1⟩
      refine ⟨by omega, fun k hk => ⟨fun hlo => ?_, fun hhi => ?_⟩, by omega⟩
      · obtain ⟨h1, h2, h3⟩ := hr1 k hk
        obtain ⟨ho1, ho2⟩ := hinv k hk
        rw [hblock1, Nat.succ_mul] at hlo
        by_cases hk0 : k < block.val * BLOCK.val
        · rw [h3 (by omega) (by omega)]
          exact ho1 hk0
        · obtain ⟨hd, hmod⟩ := ntt_div_mod_block (2 * LEN.val) block.val k (by omega)
            (by rw [Nat.mul_comm, ← hBL]; omega) (by rw [Nat.mul_comm, ← hBL]; omega)
          unfold ctVal
          rw [hd, hmod, polyOf_getElem! _ _ hk]
          by_cases ht : k < base.val + LEN.val
          · obtain ⟨e, b1, b2⟩ := h1 ⟨by omega, ht⟩
            rw [ntt_ite_t (by rw [Nat.mul_comm, ← hBL]; omega), polyOf_getElem! _ _ (by omega), e,
              ho2 (by omega), (hinv (k + LEN.val) (by omega)).2 (by omega)]
            exact ⟨rfl, b1, b2⟩
          · obtain ⟨e, b1, b2⟩ := h2 ⟨by omega, by omega⟩
            rw [ntt_ite_f (by rw [Nat.mul_comm, ← hBL]; omega), polyOf_getElem! _ _ (by omega), e,
              ho2 (by omega), (hinv (k - LEN.val) (by omega)).2 (by omega)]
            exact ⟨rfl, b1, b2⟩
      · obtain ⟨h1, h2, h3⟩ := hr1 k hk
        rw [hblock1, Nat.succ_mul] at hhi
        rw [h3 (by omega) (by omega)]
        exact (hinv k hk).2 (by omega)
    · rename_i hge
      have : block.val = nb.val := by scalar_tac
      simp only [WP.spec_ok]
      intro k hk
      exact (hinv k hk).1 (by rw [this, hnb]; exact hk)
  · exact ⟨by simp, fun k hk => ⟨fun h => by simp at h, fun _ => rfl⟩⟩

/-- One forward layer (`ntt_layer`): FIPS 203 Algorithm 9's butterflies of half-length `LEN` on
every block, the twiddle `Z s` of block `s` stored as `Z s · 2^16`; each value grows by less than
`q`. -/
theorem ntt_layer_spec (LEN BLOCK : Std.Usize) (r : NttArr) (zetas : Slice Std.I16) (Z : Nat → Zq)
    (B : Int) (n : Nat) (hLEN : 0 < LEN.val) (hBL : BLOCK.val = 2 * LEN.val)
    (hdiv : n * BLOCK.val = 256) (hzl : zetas.length = n)
    (hz : ∀ s < n, -1664 ≤ (zetas.val[s]!).val ∧ (zetas.val[s]!).val ≤ 1664 ∧
      ∀ x, coeff zetas.val[s]! * x * montInv = Z s * x)
    (hB : B + 3328 ≤ 32768) (hr : Bounded r B) :
    mlkem.poly.ntt_layer LEN BLOCK r zetas ⦃ r' =>
      polyOf r' = ctLayer LEN.val Z (polyOf r) ∧ Bounded r' (B + 3328) ⦄ := by
  unfold mlkem.poly.ntt_layer
  have hN : mlkem.poly.N.val = 256 := by simp [mlkem.poly.N]
  step as ⟨i, hi⟩
  step
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok]
  have hm : (mlkem.poly.N.val % BLOCK.val == 0) = true := by
    rw [hN]; simp; rw [← hdiv]; exact Nat.mul_mod_left _ _
  rw [hm]
  step
  step as ⟨nb, hnb⟩
  rw [hN, ← hdiv, Nat.mul_div_cancel _ (by omega)] at hnb
  step
  apply WP.spec_mono (ntt_outer_spec LEN BLOCK nb zetas Z B r hLEN hBL (by rw [hnb]; exact hdiv)
    (by rw [hnb]; exact hzl) (by rw [hnb]; exact hz) hB hr)
  intro r' h
  refine ⟨polyOf_ext _ _ (fun k hk => ?_), fun k hk => ⟨(h k hk).2.1, (h k hk).2.2⟩⟩
  rw [(h k hk).1]
  simp [ctLayer]

theorem ntt_mont_cancel (z x : Zq) : z * toZq 65536 * x * montInv = z * x := by
  have hm : toZq 65536 * montInv = 1 := by decide
  have : z * toZq 65536 * x * montInv = z * x * (toZq 65536 * montInv) := by
    have : NeZero q := ⟨by decide⟩
    let _ : CommRing Zq := Fin.instCommRing q
    ring
  rw [this, hm, Fin.mul_one]

theorem ntt_bounded_mono (p : mlkem.poly.Poly) (a b : Int) (h : Bounded p a) (hab : a ≤ b) :
    Bounded p b := fun i hi => ⟨by have := (h i hi).1; omega, by have := (h i hi).2; omega⟩

/-- A slice `ZETAS[o .. o + n]`: entry `t` stands for `ζ^BitRev7(o + t) · 2^16`. -/
theorem zetas_slice (a : Array Std.I16 128#usize) (ha : ∀ i < 128, (a.val[i]!).val = zetaInt i)
    (s : Slice Std.I16) (o n : Nat) (hs : s.val = a.val.slice o (o + n)) (hon : o + n ≤ 128) :
    ∀ t < n, -1664 ≤ (s.val[t]!).val ∧ (s.val[t]!).val ≤ 1664 ∧
      ∀ x, coeff s.val[t]! * x * montInv = ctZ o t * x := by
  intro t ht
  have hal : a.val.length = 128 := a.property
  rw [hs, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
  have hv := ha (o + t) (by omega)
  refine ⟨by rw [hv]; exact (zetaInt_bounds _).1, by rw [hv]; exact (zetaInt_bounds _).2,
    fun x => ?_⟩
  unfold coeff
  rw [hv, zq_zetaInt]
  exact ntt_mont_cancel _ _

/-- FIPS 203 Algorithm 9: `ntt` computes the NTT of the polynomial its input stands for. From
inputs in `(-q, q)` each of the seven layers adds a product in `(-q, q)`, so the outputs lie in
`(-8q, 8q)` as the Rust states, and no intermediate value leaves `i16`. -/
@[step]
theorem ntt_spec (p : mlkem.poly.Poly) (h : Bounded p 3329) :
    mlkem.poly.ntt p ⦃ r => polyOf r = NTT (polyOf p) ∧ Bounded r (8 * 3329) ⦄ := by
  unfold mlkem.poly.ntt
  step as ⟨a, ha⟩
  step as ⟨s, hs1, hs2⟩
  step with ntt_layer_spec 128#usize 256#usize p s (ctZ 1) 3329 1 (by simp) (by simp) (by simp)
    (by simp at hs2 ⊢; exact hs2) (zetas_slice a ha s 1 1 (by rw [hs1, Array.val_to_slice]) (by omega)) (by omega) h
    as ⟨r, hr1, hr2⟩
  step as ⟨s1, hs11, hs12⟩
  step with ntt_layer_spec 64#usize 128#usize r s1 (ctZ 2) _ 2 (by simp) (by simp) (by simp)
    (by simp at hs12 ⊢; exact hs12) (zetas_slice a ha s1 2 2 (by rw [hs11, Array.val_to_slice]) (by omega)) (by omega) hr2
    as ⟨r1, hr11, hr12⟩
  step as ⟨s2, hs21, hs22⟩
  step with ntt_layer_spec 32#usize 64#usize r1 s2 (ctZ 4) _ 4 (by simp) (by simp) (by simp)
    (by simp at hs22 ⊢; exact hs22) (zetas_slice a ha s2 4 4 (by rw [hs21, Array.val_to_slice]) (by omega)) (by omega) hr12
    as ⟨r2, hr21, hr22⟩
  step as ⟨s3, hs31, hs32⟩
  step with ntt_layer_spec 16#usize 32#usize r2 s3 (ctZ 8) _ 8 (by simp) (by simp) (by simp)
    (by simp at hs32 ⊢; exact hs32) (zetas_slice a ha s3 8 8 (by rw [hs31, Array.val_to_slice]) (by omega)) (by omega) hr22
    as ⟨r3, hr31, hr32⟩
  step as ⟨s4, hs41, hs42⟩
  step with ntt_layer_spec 8#usize 16#usize r3 s4 (ctZ 16) _ 16 (by simp) (by simp) (by simp)
    (by simp at hs42 ⊢; exact hs42) (zetas_slice a ha s4 16 16 (by rw [hs41, Array.val_to_slice]) (by omega)) (by omega) hr32
    as ⟨r4, hr41, hr42⟩
  step as ⟨s5, hs51, hs52⟩
  step with ntt_layer_spec 4#usize 8#usize r4 s5 (ctZ 32) _ 32 (by simp) (by simp) (by simp)
    (by simp at hs52 ⊢; exact hs52) (zetas_slice a ha s5 32 32 (by rw [hs51, Array.val_to_slice]) (by omega)) (by omega) hr42
    as ⟨r5, hr51, hr52⟩
  step as ⟨s6, hs61, hs62⟩
  step with ntt_layer_spec 2#usize 4#usize r5 s6 (ctZ 64) _ 64 (by simp) (by simp) (by simp)
    (by simp at hs62 ⊢; exact hs62) (zetas_slice a ha s6 64 64 (by rw [hs61, Array.val_to_slice]) (by omega)) (by omega) hr52
    as ⟨r6, hr61, hr62⟩
  refine ⟨?_, ntt_bounded_mono _ _ _ hr62 (by omega)⟩
  rw [hr61, hr51, hr41, hr31, hr21, hr11, hr1, NTT_layers]

end MlKemCrate
