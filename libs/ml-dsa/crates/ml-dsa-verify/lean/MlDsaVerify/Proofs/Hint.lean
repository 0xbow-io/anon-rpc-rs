/-
The hint checks of `src/encode.rs` on the extracted code: `hint_is_valid` accepts exactly the
encodings FIPS 204's HintBitUnpack (Algorithm 21) accepts, and `hint_row` returns the positions of
row `i`'s ones, strictly increasing, so `use_hint_row` reads the hint HintBitUnpack returns.
-/
import MlDsaVerify.Proofs.Encode
import MlDsaVerify.Proofs.HintSpec
import MlDsaVerify.Proofs.Rounding

open Aeneas Aeneas.Std Result
open ml_dsa_verify
open MlDsa.Spec
open Classical

namespace MlDsaVerify

/-- The hint bytes as HintBitUnpack reads them. -/
def yArr (y : Slice Std.U8) : Array Nat := ((bytesOf y.val).map UInt8.toNat).toArray

theorem yArr_get (y : Slice Std.U8) (n : Nat) (h : n < y.length) :
    (yArr y)[n]! = (y.val[n]!).val := by
  have hl : n < (bytesOf y.val).length := by rw [bytesOf_length]; exact h
  rw [← bytesOf_get _ _ h, getElem!_pos (yArr y) n (by simpa [yArr] using hl)]
  simp [yArr, getElem!_pos (bytesOf y.val) n hl]

theorem increasing_spec (y : Slice Std.U8) (first e : Std.Usize) (he : e.val ≤ y.length)
    (hf : first.val < 256) :
    encode.increasing y first e ⦃ b =>
      b = decide (∀ idx, first.val < idx → idx < e.val → (y.val[idx - 1]!).val < (y.val[idx]!).val) ⦄ := by
  unfold encode.increasing encode.increasing_loop
  step as ⟨i0, hi0⟩
  apply loop.spec_decr_nat (fun (index : Std.Usize) => e.val + 1 - index.val)
    (fun index => first.val + 1 ≤ index.val ∧ index.val ≤ max e.val (first.val + 1) ∧
      ∀ idx, first.val < idx → idx < index.val → (y.val[idx - 1]!).val < (y.val[idx]!).val)
  · rintro index ⟨h1, h2, h3⟩
    unfold encode.increasing_loop.body
    split
    · rename_i hlt
      have hlt' : index.val < e.val := by scalar_tac
      have h1' : (1#usize : Std.Usize).val ≤ index.val := by simp; omega
      step as ⟨im, him⟩
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have hyl : y.val.length = y.length := rfl
      have hl1 : index.val - 1 < y.val.length := by omega
      have hl2 : index.val < y.val.length := by omega
      have hav : a = y.val[index.val - 1]! := by rw [ha]; simp [him, hl1]
      have hbv : b = y.val[index.val]! := by rw [hb]; simp [hl2]
      split
      · rename_i hge
        simp only [WP.spec_ok]
        have hge' : b.val ≤ a.val := by scalar_tac
        symm; rw [decide_eq_false_iff_not]
        intro hall
        have := hall index.val (by omega) hlt'
        rw [← hav, ← hbv] at this; omega
      · rename_i hlt2
        have hlt2' : a.val < b.val := by scalar_tac
        step as ⟨i1, hi1⟩
        refine ⟨by omega, by omega, fun idx h1 h2 => ?_, by omega⟩
        rcases Nat.lt_or_ge idx index.val with h | h
        · exact h3 idx h1 h
        · rw [show idx = index.val by omega, ← hav, ← hbv]; exact hlt2'
    · rename_i hge
      have hge' : e.val ≤ index.val := by scalar_tac
      simp only [WP.spec_ok]
      symm; rw [decide_eq_true_eq]
      intro idx h1' h2'
      exact h3 idx h1' (by omega)
  · refine ⟨by omega, by omega, fun idx h1 h2 => by omega⟩

theorem zero_from_spec (y : Slice Std.U8) (fr e : Std.Usize) (he : e.val ≤ y.length) :
    encode.zero_from y fr e ⦃ b =>
      b = decide (∀ idx, fr.val ≤ idx → idx < e.val → (y.val[idx]!).val = 0) ⦄ := by
  unfold encode.zero_from encode.zero_from_loop
  apply loop.spec_decr_nat (fun (index : Std.Usize) => e.val + 1 - index.val)
    (fun index => fr.val ≤ index.val ∧
      ∀ idx, fr.val ≤ idx → idx < index.val → (y.val[idx]!).val = 0)
  · rintro index ⟨h1, h2⟩
    unfold encode.zero_from_loop.body
    split
    · rename_i hlt
      have hlt' : index.val < e.val := by scalar_tac
      step as ⟨a, ha⟩
      have hl2 : index.val < y.val.length := by have : y.val.length = y.length := rfl; omega
      have hav : a = y.val[index.val]! := by rw [ha]; simp [hl2]
      split
      · rename_i hne
        simp only [WP.spec_ok]
        have hne' : a.val ≠ 0 := by
          intro h
          have : a = 0#u8 := UScalar.eq_of_val_eq (by simp [h])
          simp [this] at hne
        symm; rw [decide_eq_false_iff_not]
        intro hall
        exact hne' (by rw [hav]; exact hall index.val h1 hlt')
      · rename_i heq
        have heq' : a.val = 0 := by scalar_tac
        step as ⟨i1, hi1⟩
        refine ⟨by omega, fun idx h1' h2' => ?_, by omega⟩
        rcases Nat.lt_or_ge idx index.val with h | h
        · exact h2 idx h1' h
        · rw [show idx = index.val by omega, ← hav]; exact heq'
    · rename_i hge
      have hge' : e.val ≤ index.val := by scalar_tac
      simp only [WP.spec_ok]
      symm; rw [decide_eq_true_eq]
      intro idx h1' h2'
      exact h2 idx h1' (by omega)
  · exact ⟨le_refl _, fun idx h1 h2 => by omega⟩

theorem rowOK_iff (y : Slice Std.U8) (ω i : Nat) (hlen : ω < y.length) (index count : Nat)
    (hidx : index = hst (yArr y) ω i) (hcnt' : count = hcnt (yArr y) ω i) :
    rowOK (yArr y) ω i ↔ index ≤ count ∧ count ≤ ω ∧
      ∀ idx, index < idx → idx < count → (y.val[idx - 1]!).val < (y.val[idx]!).val := by
  unfold rowOK
  rw [← hidx, ← hcnt']
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun idx a b => ?_⟩
    have := h3 idx a b
    rwa [yArr_get _ _ (by omega), yArr_get _ _ (by omega)] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun idx a b => ?_⟩
    rw [yArr_get _ _ (by omega), yArr_get _ _ (by omega)]
    exact h3 idx a b

theorem hint_counts_end_spec (p : params.Params) (y : Slice Std.U8)
    (hω : p.omega.val < 256) (hk : p.k.val ≤ 8) (hlen : y.length = p.omega.val + p.k.val) :
    encode.hint_counts_end p y ⦃ r =>
      r.isSome = decide (∀ i < p.k.val, rowOK (yArr y) p.omega.val i) ∧
      ∀ e, r = some e → e.val = hst (yArr y) p.omega.val p.k.val ⦄ := by
  unfold encode.hint_counts_end encode.hint_counts_end_loop
  apply loop.spec_decr_nat (fun (st : Std.Usize × Std.Usize) => p.k.val - st.2.val)
    (fun st => st.2.val ≤ p.k.val ∧ st.1.val = hst (yArr y) p.omega.val st.2.val ∧
      st.1.val ≤ p.omega.val ∧ ∀ i' < st.2.val, rowOK (yArr y) p.omega.val i')
  · rintro ⟨index, i⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4 ⊢
    unfold encode.hint_counts_end_loop.body
    split
    · rename_i hlt
      have hlt' : i.val < p.k.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      simp only [lift, bind_ok]
      set count := core.convert.num.FromUsizeU8.from i2 with hcount
      have hcv : count.val = hcnt (yArr y) p.omega.val i.val := by
        rw [hcount, core.convert.num.FromUsizeU8.from_val_eq, hcnt, yArr_get _ _ (by omega), ← hi1, hi2]
        simp [show i1.val < y.val.length by have : y.val.length = y.length := rfl; omega]
      have hrow := rowOK_iff y p.omega.val i.val (by omega) index.val
        count.val h2 hcv
      have hnot : ∀ (h : ¬ rowOK (yArr y) p.omega.val i.val),
          ¬ ∀ i' < p.k.val, rowOK (yArr y) p.omega.val i' := fun h hall => h (hall _ hlt')
      split
      · rename_i hc
        have hc' : count.val < index.val := by scalar_tac
        simp only [WP.spec_ok, Option.isSome_none, reduceCtorEq, false_implies, implies_true,
          and_true]
        symm; rw [decide_eq_false_iff_not]
        exact hnot (fun h => by have := (hrow.mp h).1; omega)
      · rename_i hc
        have hc' : index.val ≤ count.val := by scalar_tac
        split
        · rename_i hc2
          have hc2' : p.omega.val < count.val := by scalar_tac
          simp only [WP.spec_ok, Option.isSome_none, reduceCtorEq, false_implies, implies_true,
            and_true]
          symm; rw [decide_eq_false_iff_not]
          exact hnot (fun h => by have := (hrow.mp h).2.1; omega)
        · rename_i hc2
          have hc2' : count.val ≤ p.omega.val := by scalar_tac
          step with increasing_spec y index count (by omega)
            (by omega) as ⟨b, hb⟩
          split
          · rename_i hbt
            rw [hbt, eq_comm, decide_eq_true_eq] at hb
            step as ⟨i3, hi3⟩
            refine ⟨by omega, ?_, by omega, fun i' hi' => ?_, by omega⟩
            · rw [hi3, hcv]; simp [hst, hcnt]
            · rcases Nat.lt_or_ge i' i.val with h | h
              · exact h4 i' h
              · rw [show i' = i.val by omega]; exact hrow.mpr ⟨hc', hc2', hb⟩
          · rename_i hbf
            rw [hb, decide_eq_true_eq] at hbf
            simp only [WP.spec_ok, Option.isSome_none, reduceCtorEq, false_implies, implies_true,
              and_true]
            symm; rw [decide_eq_false_iff_not]
            exact hnot (fun h => hbf (hrow.mp h).2.2)
    · rename_i hge
      have hge' : i.val = p.k.val := by scalar_tac
      simp only [WP.spec_ok, Option.isSome_some, Option.some.injEq]
      refine ⟨?_, fun e he => by rw [← he, h2, hge']⟩
      symm; rw [decide_eq_true_eq]; rw [← hge']; exact h4
  · refine ⟨by simp, by simp [hst], by simp, fun i' hi' => by simp at hi'⟩

theorem hint_is_valid_spec (p : params.Params) (y : Slice Std.U8)
    (hω : p.omega.val < 256) (hk : p.k.val ≤ 8) (hlen : y.length = p.omega.val + p.k.val) :
    encode.hint_is_valid p y ⦃ b => b = decide (hintValid (yArr y) p.omega.val p.k.val) ⦄ := by
  unfold encode.hint_is_valid
  step as ⟨i0, hi0⟩
  step as ⟨_⟩
  step with hint_counts_end_spec p y hω hk hlen as ⟨o, ho1, ho2⟩
  cases o with
  | none =>
    simp only [WP.spec_ok]
    symm; rw [decide_eq_false_iff_not]
    intro hv
    have := ho1.symm
    simp only [Option.isSome_none, decide_eq_false_iff_not] at this
    exact this hv.1
  | some e =>
    have hev := ho2 e rfl
    have hrows : ∀ i < p.k.val, rowOK (yArr y) p.omega.val i := by
      simpa using ho1.symm
    have hle : hst (yArr y) p.omega.val p.k.val ≤ p.omega.val := by
      unfold hst
      split
      · omega
      · have := (hrows (p.k.val - 1) (by omega)).2.1
        unfold hcnt at this
        rwa [show p.omega.val + (p.k.val - 1) = p.omega.val + p.k.val - 1 by omega] at this
    apply WP.spec_mono (zero_from_spec y e p.omega (by omega))
    intro b hb
    rw [hb, decide_eq_decide]
    unfold hintValid
    rw [← hev]
    constructor
    · intro h; refine ⟨hrows, fun idx h1 h2 => ?_⟩
      rw [yArr_get _ _ (by omega)]; exact h idx h1 h2
    · rintro ⟨-, h⟩ idx h1 h2
      have := h idx h1 h2
      rwa [yArr_get _ _ (by omega)] at this

theorem hint_row_spec (p : params.Params) (y : Slice Std.U8) (i : Std.Usize)
    (hω : p.omega.val < 256) (hk : p.k.val ≤ 8) (hlen : y.length = p.omega.val + p.k.val)
    (hi : i.val < p.k.val) (hrows : ∀ i < p.k.val, rowOK (yArr y) p.omega.val i) :
    encode.hint_row p y i ⦃ s =>
      s.val = y.val.slice (hst (yArr y) p.omega.val i.val) (hcnt (yArr y) p.omega.val i.val) ⦄ := by
  have hyl : y.val.length = y.length := rfl
  obtain ⟨r1, r2, -⟩ := hrows i.val hi
  unfold encode.hint_row
  split
  · rename_i h0
    have h0' : i.val = 0 := by rw [h0]; rfl
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    simp only [lift, bind_ok]
    have hev : (core.convert.num.FromUsizeU8.from i2).val = hcnt (yArr y) p.omega.val i.val := by
      rw [core.convert.num.FromUsizeU8.from_val_eq, hcnt, yArr_get _ _ (by omega), hi2]
      simp [hi1, List.getElem?_eq_getElem (show p.omega.val + i.val < y.val.length by omega)]
    have hst0 : hst (yArr y) p.omega.val i.val = 0 := by simp [hst, h0']
    step as ⟨s, hs, _⟩
    rw [hs, hev, hst0]
  · rename_i h0
    have h0' : i.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
    step as ⟨i1, hi1⟩
    have h1 : (1#usize : Std.Usize).val ≤ i1.val := by simp; omega
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    simp only [lift, bind_ok]
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have hsv : (core.convert.num.FromUsizeU8.from i3).val = hst (yArr y) p.omega.val i.val := by
      rw [core.convert.num.FromUsizeU8.from_val_eq, hst, ite_eq_right_of_eq_false _ _ (eq_false h0'),
        yArr_get _ _ (by omega), hi3]
      simp [hi2, hi1, List.getElem?_eq_getElem (show p.omega.val + i.val - 1 < y.val.length by omega)]
    have hev : (core.convert.num.FromUsizeU8.from i5).val = hcnt (yArr y) p.omega.val i.val := by
      rw [core.convert.num.FromUsizeU8.from_val_eq, hcnt, yArr_get _ _ (by omega), hi5]
      simp [hi4, List.getElem?_eq_getElem (show p.omega.val + i.val < y.val.length by omega)]
    step as ⟨s, hs, _⟩
    rw [hs, hev, hsv]

/-- The positions `hint_row` returns strictly increase. -/
theorem hint_row_pairwise (y : Slice Std.U8) (ω i : Nat) (hlen : ω < y.length)
    (hrow : rowOK (yArr y) ω i) :
    (y.val.slice (hst (yArr y) ω i) (hcnt (yArr y) ω i)).Pairwise (fun a b => a.val < b.val) := by
  obtain ⟨r1, r2, r3⟩ := hrow
  set a := hst (yArr y) ω i
  set e := hcnt (yArr y) ω i
  have hyl : y.val.length = y.length := rfl
  have hl : (y.val.slice a e).length = e - a := by simp [List.slice]; omega
  have hg : ∀ m (h : m < (y.val.slice a e).length), (y.val.slice a e)[m] = y.val[a + m]! := by
    intro m h
    simp [List.slice]
    rw [List.getElem?_eq_getElem (by rw [hl] at h; omega), Option.getD_some]
  rw [List.pairwise_iff_getElem]
  intro m1 m2 h1 h2 h12
  rw [hg, hg]
  induction m2 with
  | zero => omega
  | succ m2 ih =>
    have step : (y.val[a + m2]!).val < (y.val[a + (m2 + 1)]!).val := by
      have := r3 (a + m2 + 1) (by omega) (by rw [hl] at h2; omega)
      rwa [yArr_get _ _ (by rw [hl] at h2; omega), yArr_get _ _ (by rw [hl] at h2; omega),
        show a + m2 + 1 - 1 = a + m2 by omega] at this
    rcases Nat.lt_or_ge m1 m2 with h | h
    · exact Nat.lt_trans (ih (by omega) h) step
    · rw [show m1 = m2 by omega]; exact step

/-- The positions `hint_row` returns mark row `i` of the hint HintBitUnpack returns. -/
theorem hint_row_hintVal (y : Slice Std.U8) (ω k : Nat) (hlen : y.length = ω + k)
    (hv : hintValid (yArr y) ω k) (i : Nat) (hi : i < k) (j : Nat) (hj : j < 256) :
    hintAt (y.val.slice (hst (yArr y) ω i) (hcnt (yArr y) ω i)) j =
      ((hintVal (yArr y) ω k)[i]!)[j]! := by
  obtain ⟨r1, r2, -⟩ := hv.1 i hi
  rw [(hintVal_get _ _ _ hv.1).2 i hi j hj]
  unfold hintAt
  rw [decide_eq_decide]
  have hyl : y.val.length = y.length := rfl
  constructor
  · rintro ⟨q, hq, hqj⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hq
    have hl : (y.val.slice (hst (yArr y) ω i) (hcnt (yArr y) ω i)).length =
        hcnt (yArr y) ω i - hst (yArr y) ω i := by simp [List.slice]; omega
    refine ⟨hst (yArr y) ω i + m, by omega, by omega, ?_⟩
    rw [yArr_get _ _ (by omega), ← hqj]
    simp [List.slice, List.getElem?_eq_getElem (show hst (yArr y) ω i + m < y.val.length by omega)]
  · rintro ⟨idx, h1, h2, h3⟩
    refine ⟨y.val[idx]!, ?_, by rw [← yArr_get _ _ (by omega)]; exact h3⟩
    rw [getElem!_pos y.val idx (by omega)]
    simp only [List.slice]
    apply List.mem_iff_getElem.mpr
    refine ⟨idx - hst (yArr y) ω i, by simp; omega, ?_⟩
    simp [show hst (yArr y) ω i + (idx - hst (yArr y) ω i) = idx by omega]

end MlDsaVerify
