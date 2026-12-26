/-
Small shipped functions with a possible panic, each proved total with its value:
- `TimePeriod::length_s`, `start_s` and `end_s` (`src/onion/keys.rs`): the period length in
  seconds, and the period's start and end, `num · length + offset` and one length later
  (rend-spec-v3 section 2.2.1), or `None` past `u64::MAX`.
- `q32` and `saturate_ms` (`src/path/cbt.rs`): a 32.32 fixed-point millisecond count, and a count
  saturated to `u32`.
- `fixed::log2`, `fixed::ln_ratio` and `cbt::quantile_ln_ratio` (`src/path/fixed.rs`,
  `src/path/cbt.rs`): never panic. `quantile_ln_ratio` takes the consensus percentage
  `cbtquantile`/`cbtclosequantile` (path-spec section 2.4.5) and clamps it below 100, so its ratio
  is at least one and both logarithms take a positive argument.
-/
import AnonRpcTor.Proofs.Cbt

open Aeneas Aeneas.Std Result anon_rpc_tor

namespace AnonRpcTor.Proofs.GapSpecs

theorem seconds_per_minute_val : onion.keys.SECONDS_PER_MINUTE.val = 60 := by
  unfold onion.keys.SECONDS_PER_MINUTE; rfl

theorem length_s_spec (self : onion.keys.TimePeriod) :
    onion.keys.TimePeriod.length_s self ⦃ r => r.val = self.length_minutes.val * 60 ⦄ := by
  unfold onion.keys.TimePeriod.length_s
  have hl := self.length_minutes.hBounds
  have h60 := seconds_per_minute_val
  simp only [lift, bind_ok]
  step*

theorem start_s_spec (self : onion.keys.TimePeriod) :
    onion.keys.TimePeriod.start_s self ⦃ r => r.map (·.val) =
      let v := self.length_minutes.val * 60 * self.interval_num.val + self.offset_s.val
      if v ≤ U64.max then some v else none ⦄ := by
  unfold onion.keys.TimePeriod.start_s
  apply WP.spec_bind (length_s_spec self)
  intro l hl
  simp only [lift, bind_ok]
  have hm := U64.checked_mul_bv_spec l self.interval_num
  have ho := core.convert.num.FromU64U32.from_val_eq self.offset_s
  cases hc : U64.checked_mul l self.interval_num with
  | none =>
    rw [hc] at hm
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok,
      Option.map_none]
    rw [if_neg (by rw [← hl]; omega)]
  | some z =>
    rw [hc] at hm
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, WP.spec_ok]
    have ha := U64.checked_add_bv_spec z (core.convert.num.FromU64U32.from self.offset_s)
    cases hd : U64.checked_add z (core.convert.num.FromU64U32.from self.offset_s) with
    | none =>
      rw [hd] at ha
      simp only [Option.map_none]
      rw [if_neg (by rw [← hl, ← hm.2.1, ← ho]; omega)]
    | some w =>
      rw [hd] at ha
      simp only [Option.map_some]
      rw [if_pos (by rw [← hl, ← hm.2.1, ← ho]; omega), ha.2.1, hm.2.1, hl, ho]

theorem end_s_spec (self : onion.keys.TimePeriod) :
    onion.keys.TimePeriod.end_s self ⦃ r => r.map (·.val) =
      let v := self.length_minutes.val * 60 * (self.interval_num.val + 1) + self.offset_s.val
      if v ≤ U64.max then some v else none ⦄ := by
  unfold onion.keys.TimePeriod.end_s
  apply WP.spec_bind (start_s_spec self)
  intro o ho
  cases o with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok,
      Option.map_none] at ho ⊢
    split at ho
    · cases ho
    · rw [if_neg (by rw [Nat.mul_add]; omega)]
  | some s =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, Option.map_some] at ho ⊢
    split at ho
    · have hs := Option.some.inj ho
      apply WP.spec_bind (length_s_spec self)
      intro l hl
      simp only [WP.spec_ok]
      have ha := U64.checked_add_bv_spec s l
      cases hd : U64.checked_add s l with
      | none =>
        rw [hd] at ha
        simp only [Option.map_none]
        rw [if_neg (by rw [Nat.mul_add]; omega)]
      | some w =>
        rw [hd] at ha
        simp only [Option.map_some]
        rw [if_pos (by rw [Nat.mul_add]; omega), ha.2.1]
        congr 1; rw [Nat.mul_add]; omega
    · cases ho

/-- `Rev<Range<u32>>::next`: the last element of a nonempty range, which shrinks by one. -/
theorem rev_next_spec (r : core.ops.range.Range Std.U32) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepU32) ⟨r⟩ ⦃ p =>
      match p.1 with
      | none => r.end.val ≤ r.start.val ∧ p.2.iter = r
      | some b => r.start.val < r.end.val ∧ b.val + 1 = r.end.val ∧
          p.2.iter = { r with «end» := b } ⦄ := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  simp only [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back]
  simp only [core.iter.range.StepU32, core.iter.range.UScalarStep, core.cmp.PartialOrdU32,
    liftFun2, core.cmp.impls.PartialOrdU32.lt, core.iter.range.UScalarStep.backward_checked]
  by_cases h : r.start.val < r.end.val
  · have h1 : (1#usize).val ≤ r.end.val := by simp; omega
    simp only [h, decide_true, ↓reduceIte, bind_ok, h1, ↓reduceDIte, Std.uncurry_apply_pair, WP.spec_ok]
    simp only [true_and, and_true, UScalar.ofNatCore_val_eq]
    simp at h1 ⊢; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, Std.uncurry_apply_pair, WP.spec_ok]
    simp only [and_true]; omega

theorem mantissa_bits_val : path.fixed.MANTISSA_BITS.val = 62 := by
  unfold path.fixed.MANTISSA_BITS; rfl

theorem fraction_bits_val : path.fixed.FRACTION_BITS.val = 64 := by
  unfold path.fixed.FRACTION_BITS; rfl

theorem log2_body_tot (it : core.iter.adapters.rev.Rev (core.ops.range.Range Std.U32))
    (m : Std.U64) (f : Std.U128) (h : it.iter.end.val ≤ 64) :
    path.fixed.log2_loop.body it m f ⦃ r => match r with
      | .done _ => True
      | .cont (it', _, _) => it'.iter.end.val ≤ 64 ∧ it'.iter.end.val < it.iter.end.val ⦄ := by
  obtain ⟨r⟩ := it
  unfold path.fixed.log2_loop.body
  apply WP.spec_bind (rev_next_spec r)
  rintro ⟨o, it1⟩ ho
  simp only [Std.uncurry_apply_pair] at ho ⊢
  dsimp only at h ho ⊢
  cases o with
  | none => simp only [WP.spec_ok]
  | some bit =>
    obtain ⟨hlt, hb, hit⟩ := ho
    dsimp only
    have hm := mantissa_bits_val
    have hmv : m.val < 2 ^ 64 := by scalar_tac
    simp only [lift, bind_ok]
    have e1 := core.convert.num.FromU128U64.from_val_eq m
    have hmul : (core.convert.num.FromU128U64.from m).val *
        (core.convert.num.FromU128U64.from m).val ≤ U128.max := by
      rw [e1]
      have : m.val * m.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hmv hmv
      simp [U128.max_eq]; omega
    have hc : ∀ b, (core.convert.num.FromU32Bool.from b).val ≤ 1 := by
      intro b; cases b <;> simp [core.convert.num.FromU32Bool.from]
    have hbit : bit.val < 64 := by omega
    step*
    all_goals first
      | (have := hc (decide (square ≥ i3)); omega)
      | omega

theorem ilog2_spec (x : Std.U64) (hx : 0 < x.val) :
    core.num.U64.ilog2 x ⦃ r => r.val = Nat.log 2 x.val ∧ r.val < 64 ⦄ := by
  unfold core.num.U64.ilog2
  have hl : Nat.log 2 x.val < 64 := Nat.log_lt_of_lt_pow (by omega) (by scalar_tac)
  rw [if_neg (by omega)]
  generalize Nat.log 2 x.val = n at hl ⊢
  simp only [WP.spec_ok, UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, hl⟩

theorem log2_tail_tot (i : Std.U32) (mant : Std.U64)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.U32))
    (hit : iter.iter.end.val ≤ 64) :
    (do
      let fraction ← path.fixed.log2_loop iter mant 0#u128
      let i2 ← lift (core.convert.num.FromU128U32.from i)
      let i3 ← i2 <<< 64#i32
      ok (i3 ||| fraction)) ⦃ _ => True ⦄ := by
  unfold path.fixed.log2_loop
  refine WP.spec_bind (Pₘ := fun _ => True) ?_ ?_
  · apply loop.spec_decr_nat
      (fun (s : core.iter.adapters.rev.Rev (core.ops.range.Range Std.U32) × Std.U64 × Std.U128) =>
        s.1.iter.end.val)
      (fun s => s.1.iter.end.val ≤ 64)
    · rintro ⟨it1, m1, f1⟩ hinv
      apply WP.spec_mono (log2_body_tot it1 m1 f1 hinv)
      intro res hr
      cases res with
      | done y => trivial
      | cont st => obtain ⟨a, b, c⟩ := st; exact hr
    · exact hit
  · intro v _
    simp only [lift, bind_ok]
    step*

/-- `fixed::log2` never panics on a positive argument. -/
theorem log2_tot (x : Std.U64) (hx : 0 < x.val) : path.fixed.log2 x ⦃ _ => True ⦄ := by
  unfold path.fixed.log2
  have hm := mantissa_bits_val
  have hf := fraction_bits_val
  simp only [massert, show x > 0#u64 from by scalar_tac, ↓reduceIte, bind_ok]
  apply WP.spec_bind (ilog2_spec x hx)
  rintro i ⟨-, hi⟩
  split
  · step*
    all_goals first
      | omega
      | (apply log2_tail_tot; simp only [iter_post, hf]; omega)
  · step*
    all_goals first
      | omega
      | (apply log2_tail_tot; simp only [iter_post, hf]; omega)

/-- `fixed::ln_ratio` never panics when `0 < denominator ≤ numerator`. -/
theorem ln_ratio_tot (n d : Std.U64) (hd : 0 < d.val) (h : d.val ≤ n.val) :
    path.fixed.ln_ratio n d ⦃ _ => True ⦄ := by
  unfold path.fixed.ln_ratio
  simp only [massert, show n ≥ d from by scalar_tac, ↓reduceIte, bind_ok]
  apply WP.spec_bind (log2_tot n (by omega))
  intro a _
  apply WP.spec_bind (log2_tot d hd)
  intro b _
  simp only [lift, bind_ok]
  apply WP.spec_bind (AnonRpcTor.Proofs.mul_spec _ _)
  intro c _
  simp only [WP.spec_ok]

theorem percent_val : path.cbt.PERCENT.val = 100 := by
  unfold path.cbt.PERCENT; rfl

/-- `cbt::quantile_ln_ratio` never panics, for every percentage the consensus can give. -/
theorem quantile_ln_ratio_tot (pct : Std.U32) : path.cbt.quantile_ln_ratio pct ⦃ _ => True ⦄ := by
  unfold path.cbt.quantile_ln_ratio
  have hp := percent_val
  have hmin := core.cmp.impls.OrdU32.min_val pct 99#u32
  have hq : (core.cmp.impls.OrdU32.min pct 99#u32).val ≤ 99 := by
    rw [hmin]; simp
  have hc := core.convert.num.FromU64U32.from_val_eq (core.cmp.impls.OrdU32.min pct 99#u32)
  simp only [lift, bind_ok]
  step*
  apply ln_ratio_tot
  · omega
  · omega


/-- `q32`: `ms` in 32.32 fixed point. -/
theorem q32_spec (ms : Std.U64) : path.cbt.q32 ms ⦃ r => r.val = ms.val * 2 ^ 32 ⦄ := by
  unfold path.cbt.q32
  have h := AnonRpcTor.Proofs.result_fraction_bits_val
  have hc := core.convert.num.FromU128U64.from_val_eq ms
  have hm := ms.hBounds
  simp only [lift, bind_ok]
  apply WP.spec_mono (U128.ShiftLeft_spec _ _ (by rw [h]; decide))
  intro r ⟨hr, _⟩
  rw [hr, Nat.shiftLeft_eq, hc, h]
  have hm' : ms.val < 2 ^ 64 := by simpa [UScalarTy.numBits] using hm
  have hs : U128.size = 2 ^ 128 := by rw [U128.size_def]; simp only [U128.numBits, UScalarTy.numBits]
  rw [hs, Nat.mod_eq_of_lt]
  calc ms.val * 2 ^ 32 < 2 ^ 64 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hm' (Nat.two_pow_pos 32)
    _ ≤ 2 ^ 128 := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

/-- `saturate_ms`: `ms` saturated to `u32::MAX`. -/
theorem saturate_ms_spec (ms : Std.U64) :
    path.cbt.saturate_ms ms ⦃ r => r.val = min ms.val U32.max ⦄ := by
  unfold path.cbt.saturate_ms
  have hU : U32.max = 2 ^ 32 - 1 := by simp only [U32.max_eq]; rfl
  simp only [U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar]
  split
  · rename_i hle
    simp only [bind_ok, core.result.Result.unwrap_or, WP.spec_ok]
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      simp only [UScalar.max, UScalarTy.numBits] at hle; simp only [UScalarTy.numBits]; omega)]
    simp only [UScalar.max, UScalarTy.numBits] at hle; omega
  · rename_i hle
    simp only [bind_ok, core.result.Result.unwrap_or, WP.spec_ok, core.num.U32.MAX]
    simp only [UScalar.max, UScalarTy.numBits] at hle
    have : (UScalar.ofNat U32.rMax : Std.U32).val = U32.max := by
      simp [U32.rMax, U32.max, U32.numBits]
    rw [this]; omega

end AnonRpcTor.Proofs.GapSpecs
