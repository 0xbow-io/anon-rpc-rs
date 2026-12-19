import Scrypt.Proofs.BlockMix

/-!
# scryptROMix

The table `V` is `N` rows of the lane's width in one slice: row `t` is `V[t]` of RFC 7914 section 5.
The first loop writes `scryptBlockMix (V[i - 1])` into row `i`, so row `t` is `scryptBlockMix`
applied `t` times to the lane, as the specification's table is. The second loop takes two of the
specification's steps a pass, from the lane to `next` and back, so `N / 2` passes are its `N`
steps.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec Sha2Hmac Sha2Hmac.Model

namespace Scrypt.ScryptP

/-- Row `t` of a table of rows `w` blocks wide. -/
def rowL (T : List Blk) (w t : Nat) : List Blk := List.slice (t * w) ((t + 1) * w) T

theorem rowL_length (T : List Blk) (w t : Nat) (h : (t + 1) * w ≤ T.length) :
    (rowL T w t).length = w := by
  simp only [rowL, List.slice, List.length_take, List.length_drop]
  rw [Nat.succ_mul] at h ⊢
  omega

/-- Rows before `i` are untouched by what follows the first `i` rows. -/
theorem rowL_take_append (T X : List Blk) (w i t : Nat) (hti : t < i) (hT : i * w ≤ T.length) :
    rowL (T.take (i * w) ++ X) w t = rowL T w t := by
  have hle : (t + 1) * w ≤ i * w := Nat.mul_le_mul_right w hti
  simp only [rowL, List.slice]
  rw [List.drop_append_of_le_length (by simp; rw [Nat.succ_mul] at hle; omega),
    List.take_append_of_le_length (by simp; rw [Nat.succ_mul] at hle ⊢; omega),
    List.drop_take, List.take_take]
  congr 1
  rw [Nat.succ_mul] at hle ⊢
  omega

/-- Row `i` after writing `s` over the rows from `i` on is `s`. -/
theorem rowL_set (T s : List Blk) (w i : Nat) (hs : s.length = w) (hT : (i + 1) * w ≤ T.length) :
    rowL (T.take (i * w) ++ (T.drop (i * w)).setSlice! 0 s) w i = s := by
  have hl : (T.take (i * w)).length = i * w := by simp; rw [Nat.succ_mul] at hT; omega
  subst hs
  simp only [rowL, List.slice]
  rw [Nat.succ_mul, Nat.add_sub_cancel_left, List.drop_left' hl]
  simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.zero_add, List.length_drop]
  rw [Nat.min_eq_left (by rw [Nat.succ_mul] at hT; omega), List.take_length, List.take_left]

theorem rowL_set0 (T s : List Blk) (w : Nat) (hs : s.length = w) (hT : w ≤ T.length) :
    rowL (T.setSlice! 0 s) w 0 = s := by
  simpa using rowL_set T s w 0 hs (by simpa using hT)

theorem slice_take (l : List Blk) (a b n : Nat) (h : b ≤ n) :
    List.slice a b (l.take n) = List.slice a b l := by
  simp only [List.slice, List.drop_take, List.take_take]
  congr 1
  omega

/-- After the first loop's pass `i`, rows `0` to `i - 1` hold `f` applied `0` to `i - 1` times
to `B`. -/
def Filled (f : ByteArray → ByteArray) (B : ByteArray) (T : List Blk) (w N i : Nat) : Prop :=
  1 ≤ i ∧ i ≤ N ∧ T.length = N * w ∧ ∀ t < i, lb (rowL T w t) = f^[t] B

theorem ro_mix_loop0_spec (table : Slice Blk) (rounds width : Std.Usize) (h : Nat) (hh : 1 ≤ h)
    (hw : width.val = 2 * h) (B : ByteArray)
    (hf : Filled (Scrypt.blockMix h) B table.val width.val rounds.val 1) :
    scrypt.ro_mix_loop0 table rounds width 1#usize ⦃ T =>
      Filled (Scrypt.blockMix h) B T.val width.val rounds.val rounds.val ⦄ := by
  unfold scrypt.ro_mix_loop0
  apply loop.spec_decr_nat (fun (x : Slice Blk × Std.Usize) => rounds.val - x.2.val)
    (fun x => Filled (Scrypt.blockMix h) B x.1.val width.val rounds.val x.2.val)
  · rintro ⟨T, i⟩ hf
    simp only at hf ⊢
    obtain ⟨hi1, hiN, hTl, hrows⟩ := hf
    unfold scrypt.ro_mix_loop0.body
    split
    case isTrue hlt =>
      have hlt' : i.val < rounds.val := by scalar_tac
      have hTmax : T.length ≤ Usize.max := T.property
      have hiw : (i.val + 1) * width.val ≤ T.val.length := by
        rw [hTl]; exact Nat.mul_le_mul_right _ hlt'
      step as ⟨i1, hi1'⟩
      step as ⟨done1, rest, bk, hd1, hr1, hd2, hr2, hbk⟩
      step as ⟨i2, hi2⟩
      have hm3 : i2.val * width.val ≤ Usize.max :=
        le_trans (Nat.mul_le_mul_right _ (by omega : i2.val ≤ i.val + 1)) (le_trans hiw hTmax)
      step as ⟨i3, hi3⟩
      have hi3' : i3.val = (i.val - 1) * width.val := by rw [hi3, hi2]
      have hle31 : i3.val ≤ i1.val := by rw [hi3', hi1']; exact Nat.mul_le_mul_right _ (by omega)
      step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := i3, «end» := i1 } done1 (by simpa using hle31) (by simp [hd1])
        as ⟨s, hs1, hs2⟩
      have hrl : width.val ≤ rest.length := by
        rw [hr1, hi1']; simp only [Slice.length]; rw [Nat.succ_mul] at hiw; omega
      step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
        { «end» := width } rest hrl as ⟨s1, back1, hs1a, hs1b, hback1⟩
      have hsrow : s.val = rowL T.val width.val (i.val - 1) := by
        rw [hs1, hd2, hi3', hi1', slice_take _ _ _ _ le_rfl, rowL,
          show i.val - 1 + 1 = i.val by omega]
      have hw1 : width.val ≤ i.val * width.val := Nat.le_mul_of_pos_left _ (by omega)
      step with block_mix_bytes s s1 h hh (by rw [hs2, hi1', hi3', Nat.sub_one_mul]; omega)
        (by rw [hs1b, hw]) as ⟨s2, hs2l, hs2b⟩
      have hi4m : i.val + 1 ≤ Usize.max := by
        have : rounds.val ≤ rounds.val * width.val := Nat.le_mul_of_pos_right _ (by omega)
        simp only [Slice.length] at hTmax; omega
      step as ⟨i4, hi4⟩
      have hrest : (back1 s2).length = T.length - i1.val := by
        have := congrArg List.length (hback1 s2)
        simp only [List.length_setSlice!] at this
        simp only [Slice.length, this]; exact hr1
      obtain ⟨hv, hl⟩ := hbk done1 (back1 s2) hd1 hrest
      have hval : (bk (done1, back1 s2)).val =
          T.val.take (i.val * width.val) ++ (T.val.drop (i.val * width.val)).setSlice! 0 s2.val := by
        rw [hv, hd2, hback1, hr2, hi1']
      have hiw' : i.val * width.val ≤ T.val.length := by rw [Nat.succ_mul] at hiw; omega
      have hi4v : i4.val = i.val + 1 := by scalar_tac
      refine ⟨⟨by omega, by omega, by
        rw [hval, List.length_append, List.length_take, List.length_setSlice!, List.length_drop,
          Nat.min_eq_left hiw', hTl]; rw [hTl] at hiw'; omega, ?_⟩, by omega⟩
      intro t ht
      rw [hval]
      rw [hi4v] at ht
      by_cases hti : t < i.val
      · rw [rowL_take_append _ _ _ _ _ hti (by rw [hTl]; exact Nat.mul_le_mul_right _ (by omega))]
        exact hrows t hti
      · have hte : t = i.val := by omega
        subst hte
        rw [rowL_set _ _ _ _ (by have : s2.val.length = 2 * h := hs2l; omega) hiw, hs2b, hsrow,
          hrows _ (by omega), ← Function.iterate_succ_apply' (Scrypt.blockMix h),
          Nat.succ_eq_add_one, show i.val - 1 + 1 = i.val by omega]
    case isFalse hge =>
      rw [WP.spec_ok]
      have : i.val = rounds.val := by scalar_tac
      exact ⟨by omega, le_rfl, hTl, fun t ht => hrows t (by omega)⟩
  · simpa using hf

/-- Step 3 of `scryptROMix` with the table `V`: `X = scryptBlockMix (X xor V[Integerify (X) mod N])`. -/
def romixStep (h N : Nat) (V : Array ByteArray) (X : ByteArray) : ByteArray :=
  Scrypt.blockMix h (xorBytes X V[Scrypt.integerify h X % N]!)

/-- The specification's table after step 2: `V[i]` is `scryptBlockMix` applied `i` times. -/
def tableV (h N : Nat) (B : ByteArray) : Array ByteArray :=
  ((List.range N).map fun i => (Scrypt.blockMix h)^[i] B).toArray

theorem tableV_get (h N : Nat) (B : ByteArray) (t : Nat) (ht : t < N) :
    (tableV h N B)[t]! = (Scrypt.blockMix h)^[t] B := by
  rw [getElem!_pos _ t (by simpa [tableV] using ht)]
  simp [tableV]

/-- One table read of the second loop: row `j` is the specification's `V[j]`. -/
theorem row_index (T : Slice Blk) (w : Std.Usize) (N h : Nat) (B : ByteArray)
    (hT : T.val.length = N * w.val)
    (hrows : ∀ t < N, lb (rowL T.val w.val t) = (Scrypt.blockMix h)^[t] B)
    (j : Nat) (hj : j < N) (i1 i3 : Std.Usize) (hi1 : i1.val = j * w.val)
    (hi3 : i3.val = (j + 1) * w.val) :
    core.slice.index.SliceIndexRangeUsizeSlice.index { start := i1, «end» := i3 } T ⦃ s =>
      s.length = w.val ∧ lb s.val = (tableV h N B)[j]! ⦄ := by
  have hjw : (j + 1) * w.val ≤ T.val.length := by rw [hT]; exact Nat.mul_le_mul_right _ hj
  have hle : i1.val ≤ i3.val := by rw [hi1, hi3]; exact Nat.mul_le_mul_right _ (by omega)
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := i1, «end» := i3 } T (by simpa using hle) (by simp only [Slice.length]; rw [hi3]; exact hjw)
    as ⟨s, hs1, hs2⟩
  refine ⟨by rw [hs2, hi3, hi1, Nat.succ_mul]; omega, ?_⟩
  rw [hs1, hi1, hi3, ← rowL, hrows _ hj, tableV_get _ _ _ _ hj]

/-- The offsets of row `j` fit in `usize` when the table does. -/
theorem row_bounds (N w j : Nat) (hj : j < N) (hw : 1 ≤ w) (hmax : N * w ≤ Usize.max) :
    j * w ≤ Usize.max ∧ j + 1 ≤ Usize.max ∧ (j + 1) * w ≤ Usize.max := by
  have h1 : (j + 1) * w ≤ N * w := Nat.mul_le_mul_right _ hj
  have h2 : j + 1 ≤ (j + 1) * w := Nat.le_mul_of_pos_right _ hw
  rw [Nat.succ_mul] at h1 h2 ⊢
  omega

theorem ro_mix_loop1_spec (table lane next : Slice Blk) (rounds width : Std.Usize) (h k : Nat)
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hN : rounds.val = 2 ^ k) (hw : width.val = 2 * h) (B : ByteArray)
    (hT : table.val.length = rounds.val * width.val)
    (hrows : ∀ t < rounds.val, lb (rowL table.val width.val t) = (Scrypt.blockMix h)^[t] B)
    (hl : lane.length = 2 * h) (hn : next.length = 2 * h) :
    scrypt.ro_mix_loop1 lane table next rounds width 0#usize ⦃ res =>
      res.1.length = 2 * h ∧ res.2.length = 2 * h ∧
      lb res.1.val = (romixStep h rounds.val (tableV h rounds.val B))^[rounds.val] (lb lane.val) ⦄ := by
  have hmax : table.length ≤ Usize.max := table.property
  have hw1 : 1 ≤ width.val := by omega
  have hNe : rounds.val = 2 * (rounds.val / 2) := by
    rw [hN]; obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; rw [Nat.pow_succ]; omega
  have hNpos : 0 < rounds.val := by rw [hN]; exact Nat.two_pow_pos k
  unfold scrypt.ro_mix_loop1
  apply loop.spec_decr_nat (fun (x : Slice Blk × Slice Blk × Std.Usize) => rounds.val / 2 - x.2.2.val)
    (fun x => x.2.2.val ≤ rounds.val / 2 ∧ x.1.length = 2 * h ∧ x.2.1.length = 2 * h ∧
      lb x.1.val = (romixStep h rounds.val (tableV h rounds.val B))^[2 * x.2.2.val] (lb lane.val))
  · rintro ⟨ln, nx, c⟩ ⟨hc, hln, hnx, hlb⟩
    simp only at hc hln hnx hlb ⊢
    unfold scrypt.ro_mix_loop1.body
    step as ⟨half, hhalf⟩
    have hTm : rounds.val * width.val ≤ Usize.max := by
      rw [← hT]; simp only [Slice.length] at hmax; exact hmax
    split
    case isTrue hlt =>
      have hc' : c.val < half.val := hlt
      step with integerify_spec ln h hh hln rounds k hN as ⟨j, hj⟩
      have hjN : j.val < rounds.val := by rw [hj]; exact Nat.mod_lt _ hNpos
      obtain ⟨b1, b2, b3⟩ := row_bounds _ _ _ hjN hw1 hTm
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have b3' : i2.val * width.val ≤ Usize.max := by rw [hi2]; exact b3
      step as ⟨i3, hi3⟩
      step with row_index table width rounds.val h B hT hrows j.val hjN i1 i3 hi1
        (by rw [hi3, hi2]) as ⟨sv, hsv1, hsv2⟩
      step with block_mix_masked_bytes ln sv nx h hh hln (by rw [hsv1, hw]) hnx as ⟨nx1, hnx1, hnb⟩
      step with integerify_spec nx1 h hh hnx1 rounds k hN as ⟨j1, hj1⟩
      have hj1N : j1.val < rounds.val := by rw [hj1]; exact Nat.mod_lt _ hNpos
      obtain ⟨b4, b5, b6⟩ := row_bounds _ _ _ hj1N hw1 hTm
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have b6' : i5.val * width.val ≤ Usize.max := by rw [hi5]; exact b6
      step as ⟨i6, hi6⟩
      step with row_index table width rounds.val h B hT hrows j1.val hj1N i4 i6 hi4
        (by rw [hi6, hi5]) as ⟨sv1, hsv11, hsv12⟩
      step with block_mix_masked_bytes nx1 sv1 ln h hh hnx1 (by rw [hsv11, hw]) hln
        as ⟨ln1, hln1, hlnb⟩
      have hcm : c.val + 1 ≤ Usize.max := by
        have : rounds.val ≤ rounds.val * width.val := Nat.le_mul_of_pos_right _ hw1
        omega
      step as ⟨c1, hc1⟩
      refine ⟨by omega, hln1, hnx1, ?_, by omega⟩
      rw [hlnb, hsv12, hj1, hnb, hsv2, hj, hlb, show 2 * c1.val = 2 * c.val + 1 + 1 by omega,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
      rfl
    case isFalse hge =>
      rw [WP.spec_ok]
      have hge' : ¬ c.val < half.val := hge
      have hcv : 2 * c.val = rounds.val := by omega
      exact ⟨hln, hnx, by rw [hlb, hcv]⟩
  · exact ⟨by simp, hl, hn, by simp⟩

theorem roMix_eq (h N : Nat) (B : ByteArray) :
    Scrypt.roMix h N B = (romixStep h N (tableV h N B))^[N] ((Scrypt.blockMix h)^[N] B) := by
  unfold Scrypt.roMix
  rw [table_fold]
  exact fold_iter _ _ _

/-- `ro_mix` is `scryptROMix` (RFC 7914 section 5) of the lane, with `N = rounds` a power of two
from 2 and the lane `2 * h` blocks. -/
theorem ro_mix_spec (lane table next : Slice Blk) (rounds : Std.Usize) (h k : Nat) (hh : 1 ≤ h)
    (hk : 1 ≤ k) (hN : rounds.val = 2 ^ k) (hl : lane.length = 2 * h)
    (hT : table.length = rounds.val * (2 * h)) (hn : next.length = 2 * h) :
    scrypt.ro_mix lane table next rounds ⦃ res =>
      lb res.1.val = Scrypt.roMix h rounds.val (lb lane.val) ∧ res.1.length = 2 * h ∧
        res.2.1.length = table.length ∧ res.2.2.length = 2 * h ⦄ := by
  have hmax : table.length ≤ Usize.max := table.property
  have h2 : 2 ≤ rounds.val := by
    rw [hN]; calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hlen : (Slice.len lane).val = 2 * h := by rw [Slice.len_val]; exact hl
  have hll : lane.val.length = 2 * h := hl
  have hTl : table.val.length = rounds.val * (2 * h) := hT
  have hwT : 2 * h ≤ table.val.length := by rw [hTl]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hRW : rounds.val * (Slice.len lane).val ≤ Usize.max := by
    rw [hlen, ← hT]; exact hmax
  unfold scrypt.ro_mix
  step
  step with core.num.Usize.is_power_of_two.spec as ⟨b, hb⟩
  have hbt : b = true := by rw [hb, hN]; simp [Nat.isPowerOfTwo]
  step
  step as ⟨i1, hi1⟩
  step
  step
  have hwl : (Slice.len lane).val ≤ table.length := by simp only [Slice.length]; rw [hlen]; exact hwT
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
    { «end» := Slice.len lane } table hwl as ⟨s, back, hs1, hs2, hback⟩
  have hsl : s.length = lane.length := by rw [hs2, hlen]; exact hl.symm
  step with core.slice.Slice.copy_from_slice.step_spec _ s lane hsl as ⟨s1, hs1'⟩
  have hT1 : (back s1).val = table.val.setSlice! 0 lane.val := by rw [hback, hs1']
  have hf : Filled (Scrypt.blockMix h) (lb lane.val) (back s1).val (Slice.len lane).val rounds.val 1 := by
    refine ⟨le_rfl, by omega, by rw [hT1, List.length_setSlice!, hTl, hlen], ?_⟩
    intro t ht
    have : t = 0 := by omega
    subst this
    rw [hT1, hlen, rowL_set0 _ _ _ hll hwT]
    rfl
  step with ro_mix_loop0_spec (back s1) rounds (Slice.len lane) h hh hlen (lb lane.val) hf
    as ⟨T2, hT2⟩
  obtain ⟨-, -, hT2l, hT2r⟩ := hT2
  rw [hlen] at hT2l hT2r
  have hT2max : T2.length ≤ Usize.max := T2.property
  step as ⟨i3, hi3⟩
  have hm4 : i3.val * (Slice.len lane).val ≤ Usize.max := by
    rw [hi3, hlen]; simp only [Slice.length] at hT2max; rw [hT2l] at hT2max
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) hT2max
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have hrow : (rounds.val - 1 + 1) * (2 * h) ≤ T2.val.length := by
    rw [hT2l, show rounds.val - 1 + 1 = rounds.val by omega]
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := i4, «end» := i5 } T2
    (by simp only; rw [UScalar.le_equiv, hi4, hi5, hi3, hlen]; exact Nat.mul_le_mul_right _ (by omega))
    (by simp only [Slice.length]; rw [hi5, hlen, hT2l]) as ⟨s2, hs21, hs22⟩
  have hs2row : s2.val = rowL T2.val (2 * h) (rounds.val - 1) := by
    rw [hs21, hi4, hi5, hi3, hlen, rowL, show rounds.val - 1 + 1 = rounds.val by omega]
  have h2h : 2 * h ≤ rounds.val * (2 * h) := Nat.le_mul_of_pos_left _ (by omega)
  have hs2l : s2.length = 2 * h := by rw [hs22, hi5, hi4, hi3, hlen, Nat.sub_one_mul]; omega
  step with block_mix_bytes s2 lane h hh hs2l hl
    as ⟨lane1, hl1, hlb1⟩
  step with ro_mix_loop1_spec T2 lane1 next rounds (Slice.len lane) h k hh hk hN hlen (lb lane.val)
    (by rw [hlen]; exact hT2l) (by rw [hlen]; exact hT2r) hl1 hn as ⟨r1, r2, hr1, hr2, hr3⟩
  refine ⟨?_, hr1, ?_, hr2⟩
  · rw [hr3, hlb1, hs2row, hT2r _ (by omega), ← Function.iterate_succ_apply' (Scrypt.blockMix h),
      Nat.succ_eq_add_one, show rounds.val - 1 + 1 = rounds.val by omega, roMix_eq]
  · simp only [Slice.length, hT2l, hTl]

end Scrypt.ScryptP
