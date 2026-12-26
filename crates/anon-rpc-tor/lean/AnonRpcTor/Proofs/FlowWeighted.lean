/-
`path::random::weighted_index` (`src/path/random.rs`) against the weighted draw of path-spec
"Weighting node selection" (`Spec.draw`, `Spec/Fenwick.lean`).

`weighted_index` is generic over an iterator of `u64` weights that can be cloned. `ListIter`
says an iterator walks a list: `next` gives the list's head and an iterator over its tail,
`clone` an iterator over the same list, and `enumerate` is the trait's default.

`weighted_index_spec`: over weights `w` that fit in `usize`'s count,
- the sum past `u64::MAX` gives `Err(Overflow)`, with the generator untouched;
- no weights gives `Err(Empty)` and all-zero weights `Err(AllZero)`, the generator untouched;
- otherwise the result is that of `u64_rejection_inclusive(drbg, 0, total - 1)`: its `Err`
  gives `Err(RetriesExhausted)`, and its `Ok(c)` gives `Ok(i)` with `Spec.draw w c = some i`,
  the relay a draw of `c` picks.

`u64_rejection_inclusive_spec`: an `Ok(c)` from the sampler lies in `[low, high]`.
With `Spec.draw_count`, a uniform `c` below the total draws relay `i` with probability
`w i / total`.
-/
import AnonRpcTor.Funs
import AnonRpcTor.Spec.Fenwick
import AnonRpcTor.Proofs.Octets

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.FlowWeighted

open AnonRpcTor.Spec

/-- `inst` and `cl` walk `items it`: `next` gives its head and an iterator over its tail, `clone`
an iterator over the same list, and `enumerate` starts counting at zero. -/
def ListIter {I : Type _} (inst : core.iter.traits.iterator.Iterator I Std.U64)
    (cl : core.clone.Clone I) (items : I → List Std.U64) : Prop :=
  (∀ it, ∃ it', inst.next it = ok ((items it).head?, it') ∧ items it' = (items it).tail) ∧
  (∀ it, ∃ it', cl.clone it = ok it' ∧ items it' = items it) ∧
  (∀ it, inst.enumerate it = ok { iter := it, count := 0#usize })

theorem listIter_next_spec {I : Type _} {inst : core.iter.traits.iterator.Iterator I Std.U64}
    {cl : core.clone.Clone I} {items : I → List Std.U64} (hl : ListIter inst cl items) (it : I) :
    inst.next it ⦃ r => r.1 = (items it).head? ∧ items r.2 = (items it).tail ⦄ := by
  obtain ⟨it', hn, h⟩ := hl.1 it
  rw [hn]; simp [WP.spec_ok, h]

/-- The weights as numbers. -/
abbrev nums (l : List Std.U64) : List Nat := l.map (·.val)

theorem nums_drop_cons {l : List Std.U64} {k : Nat} {x : Std.U64} {r : List Std.U64}
    (h : l.drop k = x :: r) : k < l.length ∧ l[k]? = some x ∧ l.drop (k + 1) = r := by
  have hk : k < l.length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
  refine ⟨hk, ?_, ?_⟩
  · rw [← List.head?_drop, h]; rfl
  · rw [← List.drop_drop, h]; rfl

theorem prefixSum_nums_succ {l : List Std.U64} {k : Nat} {x : Std.U64} (hk : k < l.length)
    (hx : l[k]? = some x) : prefixSum (nums l) (k + 1) = prefixSum (nums l) k + x.val := by
  rw [prefixSum_succ _ _ (by simpa using hk)]
  simp [List.getD_eq_getElem?_getD, hx]

theorem prefixSum_nums_le_sum (l : List Std.U64) (k : Nat) :
    prefixSum (nums l) k ≤ (nums l).sum := by
  rcases Nat.lt_or_ge k (nums l).length with h | h
  · rw [← prefixSum_length (nums l) (le_refl _)]; exact prefixSum_mono _ (by omega)
  · rw [prefixSum_length _ h]

/-- What `weights_total`'s loop ends with: the overflow flag when the sum passes `u64::MAX`,
and otherwise the sum and the count. -/
def TotalDone (w : List Std.U64) (r : Std.U64 × Std.Usize × Bool) : Prop :=
  (r.2.2 = true ∧ Std.U64.max < (nums w).sum) ∨
    (r.2.2 = false ∧ (nums w).sum ≤ Std.U64.max ∧ r.1.val = (nums w).sum ∧ r.2.1.val = w.length)

theorem weights_total_loop_spec {I : Type _} (inst : core.iter.traits.iterator.Iterator I Std.U64)
    (cl : core.clone.Clone I) (items : I → List Std.U64) (hl : ListIter inst cl items)
    (w : List Std.U64) (hw : w.length ≤ Std.Usize.max) (it : I) (total : Std.U64)
    (count : Std.Usize) (hit : items it = w.drop count.val) (hc : count.val ≤ w.length)
    (ht : total.val = prefixSum (nums w) count.val) :
    path.random.weights_total_loop inst it total count ⦃ r => TotalDone w r ⦄ := by
  unfold path.random.weights_total_loop
  apply loop.spec_decr_nat
    (fun (x : I × Std.U64 × Std.Usize) => w.length - x.2.2.val)
    (fun x => items x.1 = w.drop x.2.2.val ∧ x.2.2.val ≤ w.length ∧
      x.2.1.val = prefixSum (nums w) x.2.2.val)
  · rintro ⟨it, total, count⟩ ⟨hit, hc, ht⟩
    unfold path.random.weights_total_loop.body
    dsimp only at hit hc ht ⊢
    step with listIter_next_spec hl it as ⟨o, it', ho, hit'⟩
    rw [hit] at ho hit'
    replace ho := ho.symm
    cases o with
    | none =>
      rw [List.head?_eq_none_iff, List.drop_eq_nil_iff] at ho
      simp only [WP.spec_ok]
      right
      refine ⟨rfl, ?_, ?_, by simp only; omega⟩
      · have := prefixSum_length (nums w) (show (nums w).length ≤ count.val by simpa using ho)
        rw [← this, ← ht]; scalar_tac
      · simp only; rw [ht]; exact prefixSum_length _ (by simpa using ho)
    | some x =>
      obtain ⟨hk, hx, hrest⟩ : count.val < w.length ∧ w[count.val]? = some x ∧
          w.drop (count.val + 1) = (w.drop count.val).tail := by
        cases h2 : w.drop count.val with
        | nil => rw [h2] at ho; cases ho
        | cons y r =>
          rw [h2] at ho; cases ho
          obtain ⟨a, b, c⟩ := nums_drop_cons h2
          exact ⟨a, b, by rw [c]; rfl⟩
      have hsum := prefixSum_nums_succ hk hx
      have hle := prefixSum_nums_le_sum w (count.val + 1)
      step as ⟨o1, o1_post⟩
      cases o1 with
      | none =>
        simp only [WP.spec_ok]
        left
        refine ⟨rfl, ?_⟩
        simp only at o1_post
        omega
      | some z =>
        obtain ⟨_, hz, _⟩ := o1_post
        step*
        refine ⟨?_, by omega, ?_, by omega⟩
        · rw [hit', count1_post, hrest]
        · rw [count1_post, hsum, hz, ht]
  · exact ⟨hit, hc, ht⟩

theorem weights_total_spec {I : Type _} (inst : core.iter.traits.iterator.Iterator I Std.U64)
    (cl : core.clone.Clone I) (items : I → List Std.U64) (hl : ListIter inst cl items)
    (w : List Std.U64) (hw : w.length ≤ Std.Usize.max) (it : I) (hit : items it = w) :
    path.random.weights_total inst it ⦃ r =>
      (Std.U64.max < (nums w).sum → r = .Err .Overflow) ∧
      ((nums w).sum ≤ Std.U64.max → w = [] → r = .Err .Empty) ∧
      ((nums w).sum ≤ Std.U64.max → w ≠ [] → (nums w).sum = 0 → r = .Err .AllZero) ∧
      ((nums w).sum ≤ Std.U64.max → 0 < (nums w).sum →
        ∃ t c, r = .Ok (t, c) ∧ t.val = (nums w).sum ∧ c.val = w.length) ⦄ := by
  unfold path.random.weights_total
  step with weights_total_loop_spec inst cl items hl w hw it 0#u64 0#usize
    (by simpa using hit) (by simp) (by simp [prefixSum]) as ⟨t, c, ov, hdone⟩
  rcases hdone with ⟨hov, hgt⟩ | ⟨hov, hle, ht, hc⟩
  · simp only at hov; subst hov
    simp only [ite_true, WP.spec_ok]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> first | trivial | omega
  · simp only at hov ht hc; subst hov
    simp only [Bool.false_eq_true, ite_false]
    by_cases h0 : c = 0#usize
    · have hw0 : w = [] := by
        rw [h0] at hc; exact List.length_eq_zero_iff.mp (by simpa using hc.symm)
      subst hw0
      simp only [h0, ite_true, WP.spec_ok]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> first | trivial | omega | simp_all
    · have hc0 : c.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have hw0 : w ≠ [] := by intro e; subst e; simp at hc; omega
      simp only [h0, ite_false]
      by_cases ht0 : t = 0#u64
      · have : t.val = 0 := by rw [ht0]; rfl
        simp only [ht0, ite_true, WP.spec_ok]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> first | trivial | omega | simp_all
      · have ht0' : t.val ≠ 0 := fun e => ht0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp only [ht0, ite_false, WP.spec_ok]
        refine ⟨?_, ?_, ?_, fun _ _ => ⟨t, c, rfl, ht, hc⟩⟩ <;> intros <;> first | trivial | omega | simp_all

theorem draw_position_loop_spec {I : Type _} (inst : core.iter.traits.iterator.Iterator I Std.U64)
    (cl : core.clone.Clone I) (items : I → List Std.U64) (hl : ListIter inst cl items)
    (w : List Std.U64) (hw : w.length ≤ Std.Usize.max) (hsum : (nums w).sum ≤ Std.U64.max)
    (chosen : Std.U64) (hch : chosen.val < (nums w).sum)
    (e : core.iter.adapters.enumerate.Enumerate I) (cum : Std.U64) (position : Std.Usize)
    (he : items e.iter = w.drop e.count.val) (hc : e.count.val ≤ w.length)
    (hcum : cum.val = prefixSum (nums w) e.count.val) (hle : cum.val ≤ chosen.val) :
    path.random.draw_position_loop inst e chosen cum position
      ⦃ y => draw (nums w) chosen.val = some y.val ⦄ := by
  unfold path.random.draw_position_loop
  apply loop.spec_decr_nat
    (fun (x : core.iter.adapters.enumerate.Enumerate I × Std.U64) => w.length - x.1.count.val)
    (fun x => items x.1.iter = w.drop x.1.count.val ∧ x.1.count.val ≤ w.length ∧
      x.2.val = prefixSum (nums w) x.1.count.val ∧ x.2.val ≤ chosen.val)
  · rintro ⟨e, cum⟩ ⟨he, hc, hcum, hle⟩
    unfold path.random.draw_position_loop.body
      core.iter.adapters.enumerate.IteratorEnumerate.next
    dsimp only at he hc hcum hle ⊢
    step with listIter_next_spec hl e.iter as ⟨r, ho, hit'⟩
    obtain ⟨o, it'⟩ := r
    dsimp only at ho hit' ⊢
    rw [he] at ho hit'
    replace ho := ho.symm
    cases o with
    | none =>
      exfalso
      rw [List.head?_eq_none_iff, List.drop_eq_nil_iff] at ho
      have := prefixSum_length (nums w) (show (nums w).length ≤ e.count.val by simpa using ho)
      omega
    | some x =>
      obtain ⟨hk, hx, hrest⟩ : e.count.val < w.length ∧ w[e.count.val]? = some x ∧
          w.drop (e.count.val + 1) = (w.drop e.count.val).tail := by
        cases h2 : w.drop e.count.val with
        | nil => rw [h2] at ho; cases ho
        | cons y r =>
          rw [h2] at ho; cases ho
          obtain ⟨a, b, c⟩ := nums_drop_cons h2
          exact ⟨a, b, by rw [c]; rfl⟩
      have hs := prefixSum_nums_succ hk hx
      have hle' := prefixSum_nums_le_sum w (e.count.val + 1)
      step*
      · rw [draw_iff]
        rename_i hgt
        have : chosen.val < cumulative1.val := hgt
        refine ⟨by simpa using hk, by omega, by omega⟩
      · rename_i hngt
        have : cumulative1.val ≤ chosen.val := by scalar_tac
        refine ⟨?_, by omega, ?_, by omega, by omega⟩
        · rw [hit', x_post, hrest]
        · rw [x_post, cumulative1_post, hs, hcum]
  · exact ⟨he, hc, hcum, hle⟩

theorem narrow64_spec (v : Std.U128) (h : v.val ≤ Std.U64.max) :
    path.random.narrow64 v ⦃ r => r.val = v.val ⦄ := by
  unfold path.random.narrow64 U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
    core.num.tryFromUScalar
  have h1 : UScalar.max UScalarTy.U64 = U64.max := by simp [U64.max]
  rw [h1]
  simp only [h, ite_true, bind_ok, WP.spec_ok, core.result.Result.unwrap_or, UScalar.cast_val_eq]
  have : U64.max < 2 ^ UScalarTy.U64.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt (by omega)]

@[step] theorem wmul64_spec (a b : Std.U64) :
    path.random.wmul64 a b ⦃ r =>
      r.1.val = a.val * b.val / 2 ^ 64 ∧ r.2.val = a.val * b.val % 2 ^ 64 ⦄ := by
  unfold path.random.wmul64
  have ha : a.val < 2 ^ 64 := by scalar_tac
  have hb : b.val < 2 ^ 64 := by scalar_tac
  have hab : a.val * b.val < 2 ^ 128 := by
    calc a.val * b.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by norm_num
  simp only [lift, bind_ok]
  step*
  rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq]
    at product_post
  have hhigh : high.val = a.val * b.val / 2 ^ 64 := by
    rw [high_post, Nat.shiftRight_eq_div_pow, product_post]
  have hmax : (core.convert.num.FromU128U64.from core.num.U64.MAX).val = 2 ^ 64 - 1 := by
    rw [core.convert.num.FromU128U64.from_val_eq]; rfl
  have hlow : (product &&& core.convert.num.FromU128U64.from core.num.U64.MAX).val =
      a.val * b.val % 2 ^ 64 := by
    rw [UScalar.val_and, hmax, Nat.and_two_pow_sub_one_eq_mod, product_post]
  step with narrow64_spec high (by rw [hhigh]; scalar_tac) as ⟨i3, h3⟩
  step with narrow64_spec _ (by rw [hlow]; scalar_tac) as ⟨i4, h4⟩
  exact ⟨by rw [h3, hhigh], by rw [h4, hlow]⟩

@[step] theorem next_u64_spec (g : rng.Drbg) : path.random.next_u64 g ⦃ _ => True ⦄ := by
  unfold path.random.next_u64 rng.Drbg.array
  simp [lift]

theorem rejection_loop_spec (low high range thresh : Std.U64) (hle : low.val ≤ high.val)
    (hr : range.val = high.val - low.val + 1) (iter : core.ops.range.Range Std.U32)
    (g : rng.Drbg) :
    path.random.u64_rejection_inclusive_loop iter g low range thresh ⦃ r =>
      ∀ c, r.1 = .Ok c → low.val ≤ c.val ∧ c.val ≤ high.val ⦄ := by
  unfold path.random.u64_rejection_inclusive_loop
  apply loop.spec_decr_nat
    (fun (x : core.ops.range.Range Std.U32 × rng.Drbg) => x.1.end.val - x.1.start.val)
    (fun x => x.1.end = iter.end)
  · rintro ⟨it, g⟩ hend
    unfold path.random.u64_rejection_inclusive_loop.body
    step*
    · intro c hc
      cases hc
      have hi : i.val < 2 ^ 64 := by scalar_tac
      have hho : high_order.val < range.val := by
        rw [high_order_post]
        apply Nat.div_lt_of_lt_mul
        have := Nat.mul_lt_mul_of_pos_right hi (show 0 < range.val by omega)
        exact this
      have hhi : high.val < 2 ^ 64 := by scalar_tac
      rw [i1_post, core.num.U64.wrapping_add_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
      omega
    · have hlt : it.start.val < it.end.val := by
        by_contra hc
        simp only [hc, ite_false] at o_post
        simp_all
      simp only [hlt, ite_true] at o_post
      refine ⟨by rw [o_post1]; exact hend, by rw [o_post1]; omega⟩
  · rfl

theorem usize64 : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]

/-- `u64_rejection_inclusive` returns a value in `[low, high]` when it succeeds. -/
theorem u64_rejection_inclusive_spec (g : rng.Drbg) (low high : Std.U64)
    (hle : low.val ≤ high.val) :
    path.random.u64_rejection_inclusive g low high ⦃ r =>
      ∀ c, r.1 = .Ok c → low.val ≤ c.val ∧ c.val ≤ high.val ⦄ := by
  unfold path.random.u64_rejection_inclusive
  have hhi : high.val < 2 ^ 64 := by scalar_tac
  have hsub : (core.num.U64.wrapping_sub high low).val = high.val - low.val := by
    rw [core.num.U64.wrapping_sub_val_eq, usize64]
    have hlo : low.val < 2 ^ 64 := by scalar_tac
    rw [show high.val + (2 ^ 64 - low.val) = (high.val - low.val) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  step*
  · intro c hc
    cases hc
    rename_i h0
    have hr : range.val = 0 := by rw [h0]; rfl
    rw [range_post, core.num.U64.wrapping_add_val_eq, usize64, i_post, hsub] at hr
    have hc : i1.val < 2 ^ 64 := by scalar_tac
    have : (high.val - low.val + (1#u64).val) % 2 ^ 64 = 0 := hr
    have h1 : (1#u64).val = 1 := rfl
    rw [h1] at this
    omega
  · rename_i h0
    have hr : range.val = high.val - low.val + 1 := by
      have h1 : (1#u64).val = 1 := rfl
      have hne : range.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      rw [range_post, core.num.U64.wrapping_add_val_eq, usize64, i_post, hsub, h1] at hne ⊢
      have : high.val - low.val + 1 ≤ 2 ^ 64 := by omega
      rcases Nat.lt_or_ge (high.val - low.val + 1) (2 ^ 64) with h | h
      · exact Nat.mod_eq_of_lt h
      · exfalso; apply hne; rw [show high.val - low.val + 1 = 2 ^ 64 by omega, Nat.mod_self]
    simp only [core.num.U64.wrapping_neg, bind_ok]
    step*
    exact rejection_loop_spec low high range _ hle hr _ g

theorem spec_ok_eq {α : Type _} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem draw_position_spec {I : Type _} (inst : core.iter.traits.iterator.Iterator I Std.U64)
    (cl : core.clone.Clone I) (items : I → List Std.U64) (hl : ListIter inst cl items)
    (w : List Std.U64) (hw : w.length ≤ Std.Usize.max) (hsum : (nums w).sum ≤ Std.U64.max)
    (weights : I) (hit : items weights = w) (chosen : Std.U64) (hch : chosen.val < (nums w).sum)
    (count : Std.Usize) (hc : count.val = w.length) :
    path.random.draw_position inst weights chosen count
      ⦃ y => draw (nums w) chosen.val = some y.val ⦄ := by
  unfold path.random.draw_position
  have hpos : 0 < w.length := by
    rcases Nat.eq_zero_or_pos w.length with h | h
    · rw [List.length_eq_zero_iff.mp h] at hch; simp at hch
    · exact h
  step*
  rw [hl.2.2 weights]
  simp only [bind_ok]
  exact draw_position_loop_spec inst cl items hl w hw hsum chosen hch _ 0#u64 position
    (by simpa using hit) (by simp) (by simp [prefixSum]) (by simp)

/-- `weighted_index` over weights `w`: `Overflow`, `Empty` and `AllZero` exactly as the weights'
sum and count say, with the generator untouched; otherwise the outcome of the rejection sampler
over `[0, total - 1]`, whose `Ok(c)` gives the relay `Spec.draw w c` picks. -/
theorem weighted_index_spec {I : Type _} (inst : core.iter.traits.iterator.Iterator I Std.U64)
    (cl : core.clone.Clone I) (items : I → List Std.U64) (hl : ListIter inst cl items)
    (w : List Std.U64) (hw : w.length ≤ Std.Usize.max) (drbg : rng.Drbg) (weights : I)
    (hit : items weights = w) :
    path.random.weighted_index inst cl drbg weights ⦃ r =>
      (Std.U64.max < (nums w).sum → r = (.Err .Overflow, drbg)) ∧
      ((nums w).sum ≤ Std.U64.max → w = [] → r = (.Err .Empty, drbg)) ∧
      ((nums w).sum ≤ Std.U64.max → w ≠ [] → (nums w).sum = 0 → r = (.Err .AllZero, drbg)) ∧
      ((nums w).sum ≤ Std.U64.max → 0 < (nums w).sum →
        ∃ high x, high.val = (nums w).sum - 1 ∧
          path.random.u64_rejection_inclusive drbg 0#u64 high = ok (x, r.2) ∧
          (∀ c, x = .Ok c → ∃ i, r.1 = .Ok i ∧ draw (nums w) c.val = some i.val) ∧
          (x = .Err () → r.1 = .Err .RetriesExhausted)) ⦄ := by
  unfold path.random.weighted_index
  obtain ⟨t, hcl, ht⟩ := hl.2.1 weights
  rw [hcl]
  simp only [bind_ok]
  obtain ⟨res, hres, hpost⟩ :=
    spec_ok_eq (weights_total_spec inst cl items hl w hw t (by rw [ht, hit]))
  rw [hres]
  simp only [bind_ok]
  obtain ⟨hov, hemp, hzero, hok⟩ := hpost
  have hfr : ∀ e : path.random.WeightError,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Std.Usize
        (core.convert.FromSame path.random.WeightError) (.Err e) = ok (.Err e) := by
    intro e
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
  by_cases hs : Std.U64.max < (nums w).sum
  · rw [hov hs]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hfr, WP.spec_ok]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> first | trivial | rfl | omega
  have hle : (nums w).sum ≤ Std.U64.max := by omega
  by_cases he : w = []
  · rw [hemp hle he]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hfr, WP.spec_ok]
    subst he
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> first | trivial | rfl | simp_all
  by_cases hz : (nums w).sum = 0
  · rw [hzero hle he hz]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hfr, WP.spec_ok]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> first | trivial | rfl | omega | simp_all
  obtain ⟨total, count, hres', htv, hcv⟩ := hok hle (by omega)
  rw [hres']
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step as ⟨i, hi⟩
  obtain ⟨⟨x, g'⟩, heq, hx⟩ :=
    spec_ok_eq (u64_rejection_inclusive_spec drbg 0#u64 i (by scalar_tac))
  rw [heq]
  simp only [bind_ok]
  cases x with
  | Ok chosen =>
    have hch : chosen.val < (nums w).sum := by have := (hx chosen rfl).2; omega
    step with draw_position_spec inst cl items hl w hw hle weights hit chosen hch count hcv
      as ⟨i1, hi1⟩
    refine ⟨?_, ?_, ?_, fun _ _ => ⟨i, .Ok chosen, by omega, heq, ?_, fun h => by cases h⟩⟩
    · intro h; omega
    · intro _ h; exact absurd h he
    · intro _ _ h; exact absurd h hz
    · intro c hc; cases hc; exact ⟨i1, rfl, hi1⟩
  | Err e =>
    step*

/-- With a zero threshold every word is accepted: a loop with a pass left returns `Ok`. -/
theorem rejection_loop_ok (low range : Std.U64) (iter : core.ops.range.Range Std.U32)
    (g : rng.Drbg) (hit : iter.start.val < iter.end.val) :
    path.random.u64_rejection_inclusive_loop iter g low range 0#u64 ⦃ r => ∃ c, r.1 = .Ok c ⦄ := by
  unfold path.random.u64_rejection_inclusive_loop
  apply loop.spec_decr_nat
    (fun (x : core.ops.range.Range Std.U32 × rng.Drbg) => x.1.end.val - x.1.start.val)
    (fun x => x.1.start.val < x.1.end.val)
  · rintro ⟨it, g⟩ hlt
    unfold path.random.u64_rejection_inclusive_loop.body
    dsimp only at hlt
    step*
  · exact hit

/-- A draw from `[0, 0]` always succeeds. -/
theorem u64_rejection_inclusive_zero (g : rng.Drbg) :
    path.random.u64_rejection_inclusive g 0#u64 0#u64 ⦃ r => ∃ c, r.1 = .Ok c ⦄ := by
  unfold path.random.u64_rejection_inclusive
  simp only [core.num.U64.wrapping_neg]
  step*
  have hr : range.val = 1 := by
    rw [range_post, core.num.U64.wrapping_add_val_eq, i_post, core.num.U64.wrapping_sub_val_eq]
    simp [U64.size, U64.numBits]
  have ht : thresh = 0#u64 := by
    apply UScalar.eq_of_val_eq; rw [thresh_post, hr, Nat.mod_one]; rfl
  rw [ht]
  exact rejection_loop_ok 0#u64 range _ g (by simp [path.random.REJECTIONS_MAX])

/-- An iterator over a list of weights: `next` pops the head. -/
def listWeights : core.iter.traits.iterator.Iterator (List Std.U64) Std.U64 where
  next := fun l => ok (l.head?, l.tail)

/-- Cloning a list iterator copies the list. -/
def listClone : core.clone.Clone (List Std.U64) where
  clone := fun l => ok l

theorem listWeights_listIter : ListIter listWeights listClone id :=
  ⟨fun it => ⟨it.tail, rfl, rfl⟩, fun it => ⟨it, rfl, rfl⟩, fun _ => rfl⟩

/-- A single relay of weight 1 is drawn, whatever the generator gives: `weighted_index` reaches
`Ok(0)`. -/
example (g : rng.Drbg) :
    path.random.weighted_index listWeights listClone g [1#u64] ⦃ r => r.1 = .Ok 0#usize ⦄ := by
  apply WP.spec_mono (weighted_index_spec listWeights listClone id listWeights_listIter [1#u64]
    (by scalar_tac) g [1#u64] rfl)
  rintro ⟨r, g'⟩ ⟨_, _, _, hok⟩
  obtain ⟨high, x, hhigh, heq, hc, _⟩ := hok (by simp; scalar_tac) (by simp)
  have h0 : high = 0#u64 := UScalar.eq_of_val_eq (by rw [hhigh]; rfl)
  subst h0
  obtain ⟨⟨y, g''⟩, heq', ⟨c, hy⟩⟩ := spec_ok_eq (u64_rejection_inclusive_zero g)
  rw [heq] at heq'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective heq')
  simp only at hy
  subst hy
  obtain ⟨i, hi, hd⟩ := hc c rfl
  have hc0 := (spec_ok_eq (u64_rejection_inclusive_spec g 0#u64 0#u64 (by simp)))
  obtain ⟨_, heq2, hb⟩ := hc0
  rw [heq] at heq2
  cases Result.ok_injective heq2
  have hcv : c.val = 0 := by have := (hb c rfl).2; simp at this; omega
  rw [hcv] at hd
  have : draw [(1#u64).val] 0 = some 0 := by decide
  simp only [nums, List.map] at hd
  rw [this] at hd
  rw [hi]
  congr 1
  apply UScalar.eq_of_val_eq
  simp only [Option.some.injEq] at hd
  rw [← hd]; rfl

end AnonRpcTor.Proofs.FlowWeighted
