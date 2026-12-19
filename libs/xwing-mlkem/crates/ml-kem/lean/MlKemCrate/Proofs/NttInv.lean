/-
`src/mlkem/poly.rs`'s inverse NTT on the extracted code: `invntt_layer` against one layer of FIPS
203 Algorithm 10 (`gsLayer`, `NttSpec`), the last loop against the last layer fused with the
final factor, and `invntt_tomont` against `NTTInv` times `2^16`.

The layer spec is generic in `LEN`, `BLOCK` and `REDUCE`, as the extraction is. Its bound follows
`invntt_schedule_fits`: the products stay in `(-q, q)` and the sums double (`invSumBound`), unless
reduced into `[-(q - 1) / 2, (q - 1) / 2]`; `B ≤ 16384` keeps each sum and difference inside `i16`
and each `fqmul` product below `q · 2^15`. The last loop multiplies the sums by `F = 2^32 / 128` and
the differences by `ZETA_F = ζ^BitRev7(1) · F`, so `fqmul`'s `2^-16` leaves Algorithm 10's `128^-1`
and one `2^16`, and every output lies in `(-q, q)`.
-/
import MlKemCrate.Proofs.NttFwd

open Aeneas Aeneas.Std Result
open XwingMlkem.Spec XwingMlkem.Spec.MlKem
open ml_kem

namespace MlKemCrate

/-- The bound a layer's sums leave: reduced ones lie in `[-(q - 1) / 2, (q - 1) / 2]`, others in
`(-2B, 2B)`. -/
def invSumBound (REDUCE : Bool) (B : Int) : Int := if REDUCE then 3329 else 2 * B

theorem invSumBound_ge (REDUCE : Bool) (B : Int) (hB : 3329 ≤ B) : 3329 ≤ invSumBound REDUCE B := by
  unfold invSumBound; split <;> omega

theorem reduce_if_spec (REDUCE : Bool) (x : Std.I16) (B : Int) (h1 : -(2 * B) < x.val)
    (h2 : x.val < 2 * B) :
    (if REDUCE = true then mlkem.poly.barrett_reduce x else ok x) ⦃ y =>
      coeff y = coeff x ∧ -invSumBound REDUCE B < y.val ∧ y.val < invSumBound REDUCE B ⦄ := by
  cases REDUCE
  · simp [invSumBound, h1, h2]
  · simp only [ite_true, invSumBound]
    apply WP.spec_mono (barrett_reduce_spec x)
    rintro y ⟨b1, b2, e⟩
    exact ⟨e, by omega, by omega⟩

/-- The inverse inner loop's invariant: positions `base ≤ k < j` hold their sums, the matching
positions `LEN` above hold the twiddled differences, and every other position is untouched. -/
def gsInv (LEN base : Nat) (w : Zq) (C : Int) (r0 r : NttArr) (j : Nat) : Prop :=
  ∀ k < 256,
    (base ≤ k ∧ k < j → coeff r.val[k]! = coeff r0.val[k]! + coeff r0.val[k + LEN]! ∧
      -C < r.val[k]!.val ∧ r.val[k]!.val < C) ∧
    (base + LEN ≤ k ∧ k < j + LEN → coeff r.val[k]! = w * (coeff r0.val[k]! - coeff r0.val[k - LEN]!) ∧
      -C < r.val[k]!.val ∧ r.val[k]!.val < C) ∧
    (¬ (base ≤ k ∧ k < j) → ¬ (base + LEN ≤ k ∧ k < j + LEN) → r.val[k]! = r0.val[k]!)

theorem invntt_inner_spec (LEN : Std.Usize) (REDUCE : Bool) (r0 : NttArr) (zeta : Std.I16)
    (base : Std.Usize) (w : Zq) (B : Int) (hLEN : 0 < LEN.val) (hbase : base.val + 2 * LEN.val ≤ 256)
    (hz : -1664 ≤ zeta.val ∧ zeta.val ≤ 1664) (hw : ∀ x, coeff zeta * x * montInv = w * x)
    (hB1 : 3329 ≤ B) (hB2 : B ≤ 16384)
    (hr0 : ∀ k, base.val ≤ k → k < base.val + 2 * LEN.val → -B < r0.val[k]!.val ∧ r0.val[k]!.val < B)
    (r : NttArr) (j : Std.Usize) (hj : base.val ≤ j.val ∧ j.val ≤ base.val + LEN.val)
    (hinv : gsInv LEN.val base.val w (invSumBound REDUCE B) r0 r j.val) :
    mlkem.poly.invntt_layer_loop0_loop0 LEN REDUCE r zeta base j ⦃ r' =>
      gsInv LEN.val base.val w (invSumBound REDUCE B) r0 r' (base.val + LEN.val) ⦄ := by
  have hC := invSumBound_ge REDUCE B hB1
  unfold mlkem.poly.invntt_layer_loop0_loop0
  apply loop.spec_decr_nat (fun (p : NttArr × Std.Usize) => base.val + LEN.val - p.2.val)
    (fun p => base.val ≤ p.2.val ∧ p.2.val ≤ base.val + LEN.val ∧
      gsInv LEN.val base.val w (invSumBound REDUCE B) r0 p.1 p.2.val)
  · rintro ⟨r, j⟩ ⟨hj1, hj2, hinv⟩
    simp only at hj1 hj2 hinv ⊢
    unfold mlkem.poly.invntt_layer_loop0_loop0.body
    have hrl : r.val.length = 256 := r.property
    step as ⟨i, hi⟩
    split
    · rename_i hlt
      have hlt' : j.val < base.val + LEN.val := by scalar_tac
      step as ⟨x, hx⟩
      have ex : x = r0.val[j.val]! := by
        rw [hx, getElem_eq_getElem! _ _ (by omega)]
        exact (hinv _ (by omega)).2.2 (by omega) (by omega)
      have bx := hr0 j.val (by omega) (by omega)
      rw [← ex] at bx
      step as ⟨i1, hi1⟩
      step as ⟨y, hy⟩
      have ey : y = r0.val[j.val + LEN.val]! := by
        rw [hy, getElem_eq_getElem! _ _ (by omega), hi1]
        exact (hinv _ (by omega)).2.2 (by omega) (by omega)
      have by' := hr0 (j.val + LEN.val) (by omega) (by omega)
      rw [← ey] at by'
      step as ⟨sum, hsum⟩
      step as ⟨i2, hi2⟩
      have m := mul_bound zeta.val i2.val 1664 (2 * B - 2) (by omega) (by omega)
      step with fqmul_spec as ⟨t, ht1, ht2, _, ht4⟩
      step as ⟨r1, hr1⟩
      step with reduce_if_spec REDUCE sum B (by omega) (by omega) as ⟨sum1, hs1, hs2, hs3⟩
      step as ⟨a, ha⟩
      step as ⟨j1, hj1'⟩
      refine ⟨by omega, by omega, fun k hk => ?_, by omega⟩
      have hget : a.val[k]! = if j.val = k then sum1 else if i1.val = k then t else r.val[k]! := by
        rw [ha, ntt_arr_get_set _ _ _ _ (by omega) hk, hr1, ntt_arr_get_set _ _ _ _ (by omega) hk]
      obtain ⟨h1, h2, h3⟩ := hinv k hk
      rw [hget]
      refine ⟨fun hkr => ?_, fun hkr => ?_, fun hn1 hn2 => ?_⟩
      · by_cases hkj : j.val = k
        · subst hkj
          rw [ntt_ite_t rfl]
          refine ⟨?_, hs2, hs3⟩
          rw [hs1]
          unfold coeff
          rw [hsum, zq_add, ← ex, ← ey]
        · rw [ntt_ite_f hkj, ntt_ite_f (by omega)]
          exact h1 ⟨hkr.1, by omega⟩
      · by_cases hkj : i1.val = k
        · rw [ntt_ite_f (by omega), ntt_ite_t hkj]
          refine ⟨?_, by omega, by omega⟩
          have hk' : k = j.val + LEN.val := by omega
          subst hk'
          rw [show j.val + LEN.val - LEN.val = j.val by omega, ht4, ← hw]
          unfold coeff
          rw [hi2, zq_sub, ← ex, ← ey]
        · rw [ntt_ite_f (by omega), ntt_ite_f hkj]
          exact h2 ⟨hkr.1, by omega⟩
      · rw [ntt_ite_f (by omega), ntt_ite_f (by omega)]
        exact h3 (by omega) (by omega)
    · rename_i hge
      have : j.val = base.val + LEN.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [← this]; exact hinv
  · exact ⟨hj.1, hj.2, hinv⟩

/-- The inverse outer loop's invariant: the blocks below `block` hold the layer's output, the rest
the input. -/
def gsOuter (LEN BLOCK : Nat) (Z : Nat → Zq) (C : Int) (r0 r : NttArr) (block : Nat) : Prop :=
  ∀ k < 256,
    (k < block * BLOCK → coeff r.val[k]! = gsVal LEN Z (polyOf r0) k ∧
      -C < r.val[k]!.val ∧ r.val[k]!.val < C) ∧
    (block * BLOCK ≤ k → r.val[k]! = r0.val[k]!)

theorem invntt_outer_spec (LEN BLOCK nb : Std.Usize) (REDUCE : Bool) (zetas : Slice Std.I16)
    (Z : Nat → Zq) (B : Int) (r0 : NttArr) (hLEN : 0 < LEN.val) (hBL : BLOCK.val = 2 * LEN.val)
    (hnb : nb.val * BLOCK.val = 256) (hzl : zetas.length = nb.val)
    (hz : ∀ s < nb.val, -1664 ≤ (zetas.val[s]!).val ∧ (zetas.val[s]!).val ≤ 1664 ∧
      ∀ x, coeff zetas.val[s]! * x * montInv = Z s * x)
    (hB1 : 3329 ≤ B) (hB2 : B ≤ 16384) (hr0 : Bounded r0 B) :
    mlkem.poly.invntt_layer_loop0 LEN BLOCK REDUCE nb r0 zetas 0#usize ⦃ r' =>
      ∀ k < 256, coeff r'.val[k]! = gsVal LEN.val Z (polyOf r0) k ∧
        -invSumBound REDUCE B < r'.val[k]!.val ∧ r'.val[k]!.val < invSumBound REDUCE B ⦄ := by
  unfold mlkem.poly.invntt_layer_loop0
  apply loop.spec_decr_nat (fun (p : NttArr × Std.Usize) => nb.val - p.2.val)
    (fun p => p.2.val ≤ nb.val ∧ gsOuter LEN.val BLOCK.val Z (invSumBound REDUCE B) r0 p.1 p.2.val)
  · rintro ⟨r, block⟩ ⟨hb, hinv⟩
    simp only at hb hinv ⊢
    unfold mlkem.poly.invntt_layer_loop0.body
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
      step with invntt_inner_spec LEN REDUCE r zeta base (Z block.val) B hLEN (by omega) ⟨hz1, hz2⟩
        hzw hB1 hB2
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
          unfold gsVal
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

/-- One inverse layer (`invntt_layer`): FIPS 203 Algorithm 10's butterflies of half-length `LEN`
on every block, the twiddle `Z s` of block `s` stored as `Z s · 2^16`. The sums double the bound
unless `REDUCE`; the products stay in `(-q, q)`. `B ≤ 16384` keeps each sum and difference inside
`i16`. -/
theorem invntt_layer_spec (LEN BLOCK : Std.Usize) (REDUCE : Bool) (r : NttArr) (zetas : Slice Std.I16)
    (Z : Nat → Zq) (B : Int) (n : Nat) (hLEN : 0 < LEN.val) (hBL : BLOCK.val = 2 * LEN.val)
    (hdiv : n * BLOCK.val = 256) (hzl : zetas.length = n)
    (hz : ∀ s < n, -1664 ≤ (zetas.val[s]!).val ∧ (zetas.val[s]!).val ≤ 1664 ∧
      ∀ x, coeff zetas.val[s]! * x * montInv = Z s * x)
    (hB1 : 3329 ≤ B) (hB2 : B ≤ 16384) (hr : Bounded r B) :
    mlkem.poly.invntt_layer LEN BLOCK REDUCE r zetas ⦃ r' =>
      polyOf r' = gsLayer LEN.val Z (polyOf r) ∧ Bounded r' (invSumBound REDUCE B) ⦄ := by
  unfold mlkem.poly.invntt_layer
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
  apply WP.spec_mono (invntt_outer_spec LEN BLOCK nb REDUCE zetas Z B r hLEN hBL
    (by rw [hnb]; exact hdiv) (by rw [hnb]; exact hzl) (by rw [hnb]; exact hz) hB1 hB2 hr)
  intro r' h
  refine ⟨polyOf_ext _ _ (fun k hk => ?_), fun k hk => ⟨(h k hk).2.1, (h k hk).2.2⟩⟩
  rw [(h k hk).1]
  simp [gsLayer]

/-- A slice `INV_ZETAS[o .. o + n]`: entry `t` stands for `ζ^BitRev7(127 - o - t) · 2^16`. -/
theorem inv_zetas_slice (a : Array Std.I16 127#usize)
    (ha : ∀ i < 127, (a.val[i]!).val = zetaInt (127 - i))
    (s : Slice Std.I16) (o n b : Nat) (hs : s.val = a.val.slice o (o + n)) (hon : o + n ≤ 127)
    (hb : b + o = 127) :
    ∀ t < n, -1664 ≤ (s.val[t]!).val ∧ (s.val[t]!).val ≤ 1664 ∧
      ∀ x, coeff s.val[t]! * x * montInv = gsZ b t * x := by
  intro t ht
  have hal : a.val.length = 127 := a.property
  rw [hs, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
  have hv := ha (o + t) (by omega)
  refine ⟨by rw [hv]; exact (zetaInt_bounds _).1, by rw [hv]; exact (zetaInt_bounds _).2,
    fun x => ?_⟩
  unfold coeff
  rw [hv, zq_zetaInt, show 127 - (o + t) = b - t by omega]
  exact ntt_mont_cancel _ _

theorem invntt_F_sum (x : Zq) :
    x * (toZq 3303 * toZq 65536 * toZq 65536) * montInv = x * toZq 3303 * toZq 65536 := by
  have hm : toZq 65536 * montInv = 1 := by decide
  have : x * (toZq 3303 * toZq 65536 * toZq 65536) * montInv =
      x * toZq 3303 * toZq 65536 * (toZq 65536 * montInv) := by
    have : NeZero q := ⟨by decide⟩
    let _ : CommRing Zq := Fin.instCommRing q
    ring
  rw [this, hm, Fin.mul_one]

theorem invntt_F_diff (z x : Zq) :
    z * (toZq 3303 * toZq 65536 * toZq 65536) * x * montInv = z * x * toZq 3303 * toZq 65536 := by
  have hm : toZq 65536 * montInv = 1 := by decide
  have : z * (toZq 3303 * toZq 65536 * toZq 65536) * x * montInv =
      z * x * toZq 3303 * toZq 65536 * (toZq 65536 * montInv) := by
    have : NeZero q := ⟨by decide⟩
    let _ : CommRing Zq := Fin.instCommRing q
    ring
  rw [this, hm, Fin.mul_one]

/-- The last loop's invariant: below `low` the sums times `F`, from `128` to `128 + low` the
differences times `ζ^BitRev7(1) · F`, both as `fqmul` leaves them; the rest untouched. -/
def invLastInv (r0 r : NttArr) (low : Nat) : Prop :=
  ∀ k < 256,
    (k < low → coeff r.val[k]! = (coeff r0.val[k]! + coeff r0.val[k + 128]!) * toZq 3303 * toZq 65536 ∧
      -3329 < r.val[k]!.val ∧ r.val[k]!.val < 3329) ∧
    (128 ≤ k ∧ k < 128 + low → coeff r.val[k]! =
      zetaPow (BitRev7 1) * (coeff r0.val[k]! - coeff r0.val[k - 128]!) * toZq 3303 * toZq 65536 ∧
      -3329 < r.val[k]!.val ∧ r.val[k]!.val < 3329) ∧
    (¬ k < low → ¬ (128 ≤ k ∧ k < 128 + low) → r.val[k]! = r0.val[k]!)

/-- The last inverse layer (`len = 128`, twiddle `ζ^BitRev7(1)`) fused with FIPS 203 Algorithm
10's final factor `128^-1` and the Montgomery factor `2^16`: `F` and `ZETA_F` carry both. -/
theorem invntt_last_spec (r0 : NttArr) (hr0 : Bounded r0 3329) :
    mlkem.poly.invntt_tomont_loop r0 0#usize ⦃ r' => invLastInv r0 r' 128 ⦄ := by
  unfold mlkem.poly.invntt_tomont_loop
  apply loop.spec_decr_nat (fun (p : NttArr × Std.Usize) => 128 - p.2.val)
    (fun p => p.2.val ≤ 128 ∧ invLastInv r0 p.1 p.2.val)
  · rintro ⟨r, low⟩ ⟨hl, hinv⟩
    simp only at hl hinv ⊢
    unfold mlkem.poly.invntt_tomont_loop.body
    have hrl : r.val.length = 256 := r.property
    have hN : mlkem.poly.N.val = 256 := by simp [mlkem.poly.N]
    step as ⟨i, hi⟩
    rw [hN] at hi
    split
    · rename_i hlt
      have hlt' : low.val < 128 := by scalar_tac
      step as ⟨top, htop⟩
      have et : top = r0.val[low.val]! := by
        rw [htop, getElem_eq_getElem! _ _ (by omega)]
        exact (hinv _ (by omega)).2.2 (by omega) (by omega)
      have bt := hr0 low.val (by omega)
      rw [← et] at bt
      step as ⟨i1, hi1⟩
      step as ⟨bot, hbot⟩
      have eb : bot = r0.val[low.val + 128]! := by
        rw [hbot, getElem_eq_getElem! _ _ (by omega), hi1, hi]
        exact (hinv _ (by omega)).2.2 (by omega) (by omega)
      have bb := hr0 (low.val + 128) (by omega)
      rw [← eb] at bb
      step as ⟨i2, hi2⟩
      step as ⟨zf, hzf1, hzf2, hzf3⟩
      have m1 := mul_bound zf.val i2.val 3328 6656 (by omega) (by omega)
      step with fqmul_spec as ⟨i4, h41, h42, _, h44⟩
      step as ⟨i5, hi5⟩
      step as ⟨r1, hr1⟩
      step as ⟨i6, hi6⟩
      have hF := invntt_F_val
      have m2 := mul_bound i6.val mlkem.poly.invntt_tomont.F.val 6656 1441 (by omega) (by omega)
      step with fqmul_spec as ⟨i7, h71, h72, _, h74⟩
      step as ⟨a, ha⟩
      step as ⟨low1, hlow1⟩
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      have hget : a.val[k]! = if low.val = k then i7 else if i5.val = k then i4 else r.val[k]! := by
        rw [ha, ntt_arr_get_set _ _ _ _ (by omega) hk, hr1, ntt_arr_get_set _ _ _ _ (by omega) hk]
      obtain ⟨h1, h2, h3⟩ := hinv k hk
      rw [hget]
      refine ⟨fun hkr => ?_, fun hkr => ?_, fun hn1 hn2 => ?_⟩
      · by_cases hkj : low.val = k
        · subst hkj
          rw [ntt_ite_t rfl]
          refine ⟨?_, h71, h72⟩
          rw [h74, invntt_F_coeff, invntt_F_sum]
          unfold coeff
          rw [hi6, zq_add, ← et, ← eb]
        · rw [ntt_ite_f hkj, ntt_ite_f (by omega)]
          exact h1 (by omega)
      · by_cases hkj : i5.val = k
        · rw [ntt_ite_f (by omega), ntt_ite_t hkj]
          refine ⟨?_, h41, h42⟩
          have hk' : k = low.val + 128 := by omega
          subst hk'
          rw [show low.val + 128 - 128 = low.val by omega, h44, hzf3, invntt_F_coeff, invntt_F_diff]
          unfold coeff
          rw [hi2, zq_sub, ← et, ← eb]
        · rw [ntt_ite_f (by omega), ntt_ite_f hkj]
          exact h2 ⟨hkr.1, by omega⟩
      · rw [ntt_ite_f (by omega), ntt_ite_f (by omega)]
        exact h3 (by omega) (by omega)
    · rename_i hge
      have : low.val = 128 := by scalar_tac
      simp only [WP.spec_ok]
      rw [← this]; exact hinv
  · exact ⟨by simp, fun k hk => ⟨fun h => by simp at h, fun h => by simp at h; omega,
      fun _ _ => rfl⟩⟩

/-- FIPS 203 Algorithm 10 times the Montgomery factor: `invntt_tomont` computes `NTT⁻¹` of the
polynomial its input stands for, times `2^16`, so a product from `basemul_acc` comes back in normal
form. With `REDUCE` on layers 3 and 6 the bounds run `q, 2q, 4q, q, 2q, 4q, q` (sums double, products
stay below `q`), so every sum and difference stays inside `i16`, and the last layer's `fqmul`s
bring every output into `(-q, q)`. -/
@[step]
theorem invntt_tomont_spec (p : mlkem.poly.Poly) (h : Bounded p 3329) :
    mlkem.poly.invntt_tomont p ⦃ r =>
      polyOf r = (NTTInv (polyOf p)).map (· * toZq 65536) ∧ Bounded r 3329 ⦄ := by
  unfold mlkem.poly.invntt_tomont
  step as ⟨a, ha⟩
  step as ⟨s, hs1, hs2⟩
  step with invntt_layer_spec 2#usize 4#usize false p s (gsZ 127) 3329 64 (by simp) (by simp)
    (by simp) (by simp at hs2 ⊢; exact hs2)
    (inv_zetas_slice a ha s 0 64 127 (by rw [hs1, Array.val_to_slice]) (by omega) (by omega))
    (by omega) (by omega) h as ⟨r, hr1, hr2⟩
  step as ⟨s1, hs11, hs12⟩
  step with invntt_layer_spec 4#usize 8#usize false r s1 (gsZ 63) 6658 32 (by simp) (by simp)
    (by simp) (by simp at hs12 ⊢; exact hs12)
    (inv_zetas_slice a ha s1 64 32 63 (by rw [hs11, Array.val_to_slice]) (by omega) (by omega))
    (by omega) (by omega) (ntt_bounded_mono _ _ _ hr2 (by simp [invSumBound])) as ⟨r1, hr11, hr12⟩
  step as ⟨s2, hs21, hs22⟩
  step with invntt_layer_spec 8#usize 16#usize true r1 s2 (gsZ 31) 13316 16 (by simp) (by simp)
    (by simp) (by simp at hs22 ⊢; exact hs22)
    (inv_zetas_slice a ha s2 96 16 31 (by rw [hs21, Array.val_to_slice]) (by omega) (by omega))
    (by omega) (by omega) (ntt_bounded_mono _ _ _ hr12 (by simp [invSumBound])) as ⟨r2, hr21, hr22⟩
  step as ⟨s3, hs31, hs32⟩
  step with invntt_layer_spec 16#usize 32#usize false r2 s3 (gsZ 15) 3329 8 (by simp) (by simp)
    (by simp) (by simp at hs32 ⊢; exact hs32)
    (inv_zetas_slice a ha s3 112 8 15 (by rw [hs31, Array.val_to_slice]) (by omega) (by omega))
    (by omega) (by omega) (ntt_bounded_mono _ _ _ hr22 (by simp [invSumBound])) as ⟨r3, hr31, hr32⟩
  step as ⟨s4, hs41, hs42⟩
  step with invntt_layer_spec 32#usize 64#usize false r3 s4 (gsZ 7) 6658 4 (by simp) (by simp)
    (by simp) (by simp at hs42 ⊢; exact hs42)
    (inv_zetas_slice a ha s4 120 4 7 (by rw [hs41, Array.val_to_slice]) (by omega) (by omega))
    (by omega) (by omega) (ntt_bounded_mono _ _ _ hr32 (by simp [invSumBound])) as ⟨r4, hr41, hr42⟩
  step as ⟨s5, hs51, hs52⟩
  step with invntt_layer_spec 64#usize 128#usize true r4 s5 (gsZ 3) 13316 2 (by simp) (by simp)
    (by simp) (by simp at hs52 ⊢; exact hs52)
    (inv_zetas_slice a ha s5 124 2 3 (by rw [hs51, Array.val_to_slice]) (by omega) (by omega))
    (by omega) (by omega) (ntt_bounded_mono _ _ _ hr42 (by simp [invSumBound])) as ⟨r5, hr51, hr52⟩
  step with invntt_last_spec r5 (ntt_bounded_mono _ _ _ hr52 (by simp [invSumBound])) as ⟨r6, hr6⟩
  refine ⟨polyOf_ext _ _ (fun k hk => ?_), fun k hk => ?_⟩
  · rw [NTTInv_layers, ← hr1, ← hr11, ← hr21, ← hr31, ← hr41, ← hr51, Vector.getElem_map,
      Vector.getElem_map]
    simp only [gsLayer, Vector.getElem_ofFn]
    unfold gsVal gsZ
    obtain ⟨h1, h2, h3⟩ := hr6 k hk
    by_cases hlo : k < 128
    · rw [(h1 hlo).1, ntt_ite_t (by omega), polyOf_getElem! _ _ hk, polyOf_getElem! _ _ (by omega)]
    · rw [(h2 ⟨by omega, by omega⟩).1, ntt_ite_f (by omega), polyOf_getElem! _ _ hk,
        polyOf_getElem! _ _ (by omega), show k / (2 * 128) = 0 by omega]
  · obtain ⟨h1, h2, h3⟩ := hr6 k hk
    by_cases hlo : k < 128
    · exact (h1 hlo).2
    · exact (h2 ⟨by omega, by omega⟩).2

end MlKemCrate
