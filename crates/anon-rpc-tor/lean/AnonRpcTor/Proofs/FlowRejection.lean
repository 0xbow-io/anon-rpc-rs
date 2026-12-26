/-
`weighted_index`'s rejection step (`path::random::u64_rejection_inclusive`) against
`Spec.Rejection`: each attempt reads the generator's next word, and the draw is the pick of the
first accepted word among the 64 the loop may read (`firstPick`). With `weighted_count`, each
index `i` is the result of exactly `w i * (2^64 / T)` of the `2^64` words an attempt can read,
and the `2^64 mod T` others are refused and lead to the next word.
-/
import AnonRpcTor.Proofs.FlowWeighted
import AnonRpcTor.Spec.Rejection

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.FlowRejection

open AnonRpcTor.Spec AnonRpcTor.Spec.Rejection AnonRpcTor.Proofs.FlowWeighted

/-- The generator's next word and the generator after it. -/
noncomputable def word (g : rng.Drbg) : Std.U64 × rng.Drbg :=
  Classical.choose (spec_ok_eq (next_u64_spec g))

theorem next_u64_word (g : rng.Drbg) : path.random.next_u64 g = ok (word g) :=
  (Classical.choose_spec (spec_ok_eq (next_u64_spec g))).1

/-- The generator's next `n` words. -/
noncomputable def wordsFrom : Nat → rng.Drbg → List Nat
  | 0, _ => []
  | n + 1, g => (word g).1.val :: wordsFrom n (word g).2

/-- What the loop returns against the first accepted word's pick: `Err` when no word is
accepted, else `Ok(low + pick)`. -/
def RejOut (low : Nat) : Option Nat → (core.result.Result Std.U64 rng.RetriesExhausted) → Prop
  | none, r => r = .Err ()
  | some p, r => ∃ c, r = .Ok c ∧ c.val = low + p

theorem rejection_loop_words (low range th : Std.U64) (hr : 0 < range.val)
    (ht : th.val = thresh range.val) (hfit : low.val + range.val ≤ 2 ^ 64)
    (iter : core.ops.range.Range Std.U32) (hle : iter.start.val ≤ iter.end.val) (g : rng.Drbg) :
    path.random.u64_rejection_inclusive_loop iter g low range th ⦃ r =>
      RejOut low.val (firstPick range.val (wordsFrom (iter.end.val - iter.start.val) g)) r.1 ⦄ := by
  unfold path.random.u64_rejection_inclusive_loop
  apply loop.spec_decr_nat
    (fun (x : core.ops.range.Range Std.U32 × rng.Drbg) => iter.end.val - x.1.start.val)
    (fun x => x.1.end = iter.end ∧ x.1.start.val ≤ iter.end.val ∧
      firstPick range.val (wordsFrom (iter.end.val - x.1.start.val) x.2) =
        firstPick range.val (wordsFrom (iter.end.val - iter.start.val) g))
  · rintro ⟨it, g1⟩ ⟨hend, hs, hinv⟩
    simp only at hend hs hinv ⊢
    unfold path.random.u64_rejection_inclusive_loop.body
    step as ⟨o, it2, ho, he2⟩
    by_cases hlt : it.start.val < it.end.val
    · rw [if_pos hlt] at ho
      obtain ⟨rfl, hs2⟩ := ho
      have hsucc : iter.end.val - it.start.val = (iter.end.val - it2.start.val) + 1 := by
        rw [hend] at hlt; omega
      rw [hsucc, wordsFrom, firstPick] at hinv
      simp only [next_u64_word, bind_ok]
      rcases hw : word g1 with ⟨x, g2⟩
      rw [hw] at hinv
      simp only [Aeneas.Std.uncurry_apply_pair]
      step with wmul64_spec as ⟨ho1, lo1, hho, hlo⟩
      have hx : x.val < 2 ^ 64 := by scalar_tac
      have hpick : pick range.val x.val < range.val := by
        rcases pick_lt range.val _ (by rw [words_eq]; exact hx) with h | h
        · exact h
        · omega
      have hacc : (lo1 ≥ th) ↔ accepts range.val x.val = true := by
        simp only [accepts, decide_eq_true_iff, ← ht, words_eq, ← hlo]
        rfl
      by_cases ha : accepts range.val x.val = true
      · rw [if_pos (hacc.mpr ha)]
        rw [if_pos ha] at hinv
        simp only [lift, bind_ok, WP.spec_ok]
        rw [← hinv]
        refine ⟨_, rfl, ?_⟩
        have hp : ho1.val = pick range.val x.val := by
          rw [hho, pick, words_eq]
        rw [core.num.U64.wrapping_add_val_eq, usize64, hp, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg (fun h => ha (hacc.mp h))]
        rw [if_neg ha] at hinv
        simp only [WP.spec_ok]
        exact ⟨by rw [he2, hend], by rw [hend] at hlt; omega, hinv, by rw [hend] at hlt; omega⟩
    · rw [if_neg hlt] at ho
      obtain ⟨rfl, -⟩ := ho
      have h0 : iter.end.val - it.start.val = 0 := by rw [hend] at hlt; omega
      rw [h0] at hinv
      simp only [WP.spec_ok, ← hinv, wordsFrom, firstPick, RejOut]
  · exact ⟨rfl, hle, rfl⟩

/-- A draw from `[0, high]`, `high + 1` below `2^64`: the pick, with `T = high + 1`, of the first
of the generator's next 64 words that is accepted, or `Err` if none is. -/
theorem u64_rejection_inclusive_words (g : rng.Drbg) (high : Std.U64)
    (hh : high.val + 1 < 2 ^ 64) :
    path.random.u64_rejection_inclusive g 0#u64 high ⦃ r =>
      RejOut 0 (firstPick (high.val + 1) (wordsFrom 64 g)) r.1 ⦄ := by
  unfold path.random.u64_rejection_inclusive
  have hsub : (core.num.U64.wrapping_sub high 0#u64).val = high.val := by
    rw [core.num.U64.wrapping_sub_val_eq, usize64]
    have h0 : (0#u64).val = 0 := rfl
    rw [h0, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h1 : (1#u64).val = 1 := rfl
  step*
  · rename_i h0
    exfalso
    have hr : range.val = 0 := by rw [h0]; rfl
    rw [range_post, core.num.U64.wrapping_add_val_eq, usize64, i_post, hsub, h1,
      Nat.mod_eq_of_lt (by omega)] at hr
    omega
  · rename_i h0
    have hr : range.val = high.val + 1 := by
      rw [range_post, core.num.U64.wrapping_add_val_eq, usize64, i_post, hsub, h1,
        Nat.mod_eq_of_lt (by omega)]
    simp only [core.num.U64.wrapping_neg, bind_ok]
    step*
    have ht : thresh.val = Spec.Rejection.thresh range.val := by
      rw [thresh_post, Spec.Rejection.thresh, words_eq, core.num.U64.wrapping_sub_val_eq, usize64]
      have h0 : (0#u64).val = 0 := rfl
      rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (a := 2 ^ 64 - range.val) (b := 2 ^ 64) (by omega)]
      conv_rhs => rw [show (2 : Nat) ^ 64 = (2 ^ 64 - range.val) + range.val by omega]
      rw [Nat.add_mod_right]
    have := rejection_loop_words 0#u64 range thresh (by omega) ht (by simp; omega)
      { start := 0#u32, «end» := path.random.REJECTIONS_MAX } (by simp) g
    have e : path.random.REJECTIONS_MAX = 64#u32 := by unfold path.random.REJECTIONS_MAX; rfl
    have e2 : (64#u32).val - (0#u32).val = 64 := rfl
    have e3 : (0#u64).val = 0 := rfl
    rw [e, e2, e3, hr] at this
    rw [e]
    exact this

/-- `weighted_index` over weights `w` whose sum `T` is positive and fits a `u64`: the index is
the one `Spec.draw` gives the pick of the first accepted word among the generator's next 64
(`Err(RetriesExhausted)` if none is). By `Spec.Rejection.weighted_count`, index `i` is the pick of
`w i * (2^64 / T)` words, and the `2^64 mod T` others are refused (`rejected_count`). -/
theorem weighted_index_words {I : Type _} (inst : core.iter.traits.iterator.Iterator I Std.U64)
    (cl : core.clone.Clone I) (items : I → List Std.U64) (hl : ListIter inst cl items)
    (w : List Std.U64) (hw : w.length ≤ Std.Usize.max) (drbg : rng.Drbg) (weights : I)
    (hit : items weights = w) (hle : (nums w).sum ≤ Std.U64.max) (hpos : 0 < (nums w).sum) :
    path.random.weighted_index inst cl drbg weights ⦃ r =>
      match firstPick (nums w).sum (wordsFrom 64 drbg) with
      | none => r.1 = .Err .RetriesExhausted
      | some p => ∃ i, r.1 = .Ok i ∧ draw (nums w) p = some i.val ⦄ := by
  apply WP.spec_mono (weighted_index_spec inst cl items hl w hw drbg weights hit)
  rintro ⟨r1, r2⟩ ⟨-, -, -, hok⟩
  obtain ⟨high, x, hhigh, heq, hc, herr⟩ := hok hle hpos
  have hmax : Std.U64.max = 2 ^ 64 - 1 := by simp [U64.max_eq]
  obtain ⟨v, heq2, hv⟩ := spec_ok_eq (u64_rejection_inclusive_words drbg high (by omega))
  rw [heq] at heq2
  cases Result.ok_injective heq2
  have hT : high.val + 1 = (nums w).sum := by omega
  rw [hT] at hv
  simp only at hv ⊢
  revert hv
  cases firstPick (nums w).sum (wordsFrom 64 drbg) with
  | none =>
    intro hv
    exact herr hv
  | some p =>
    rintro ⟨c, rfl, hcv⟩
    obtain ⟨i, hi, hd⟩ := hc c rfl
    refine ⟨i, hi, ?_⟩
    rw [← hd, hcv, Nat.zero_add]

/-- For the weights `weighted_index` reads, each index `i` is the pick of
`w i * (2^64 / T)` accepted words. -/
theorem weighted_index_count (w : List Std.U64) (i : Nat) (hi : i < w.length)
    (hpos : 0 < (nums w).sum) :
    ((Finset.range WORDS).filter (fun x => accepts (nums w).sum x = true ∧
      draw (nums w) (pick (nums w).sum x) = some i)).card =
      (nums w).getD i 0 * (WORDS / (nums w).sum) :=
  weighted_count (nums w) i (by simpa using hi) hpos

end AnonRpcTor.Proofs.FlowRejection
