/-
The circuit build timeout arithmetic of `path::cbt` and `path::fixed` (`src/path/cbt.rs`,
`src/path/fixed.rs`) against `Spec.Cbt`.

Exact, for every input:
- `bucket_center_spec`: the bin midpoint `Spec.binCenter`.
- `timeout_scale_spec`: `2 * Actions(N)` for a build of `N` hops clamped to `[3, 64]`, the
  difference of two such for an extension, `2 * N` for a round trip and `N` for one way
  (`actionScale`). A build's timeout over the three-hop reference is `Actions(N) / Actions(3)`.
- `scaled_ms_spec`: `⌊v * scale / 2^32⌋`, saturated at `u128::MAX`, over `reference`, saturated
  at `u64::MAX`. `scaled_ms_build`: for a build, `⌊t * Actions(N) / Actions(3)⌋` with `t` the
  32.32 timeout (`Spec.scaledTimeout`).
- `mul_spec`: the 64.64 product `⌊a * b / 2^64⌋`, or `None` exactly when it exceeds `u128::MAX`.
- `exp_fraction_spec`: never panics; the result lies in `[2^64, 3 * 2^64]`.
- `exp2_scaled_spec`: for `0 < base < 2^62`, `⌊base * E * 2^w / 2^32⌋` saturated at `u128::MAX`,
  with `w` the whole part of the exponent and `E` the result of `exp_fraction` on its fraction.
- `quantile_spec`: `Xm * 2^X` in 32.32 with `X` the 64.64 product of `1 / alpha / ln 2` and
  `ln(1 / (1 - q))`, the form `Spec.quantile_log2_form` gives the Pareto quantile, or `u128::MAX`
  when the product overflows.

Not proved here: how close `fixed::log2` comes to `log2` and `exp_fraction` to
`2^64 * 2^(f / 2^64)`, so no bound ties the timeout to the real Pareto quantile. `Parity.lean`
checks the whole estimate against the crate.

Where the code departs from the section `Spec.Cbt` cites: it caps neither the timeout at the
largest build time observed nor the close timeout at twice that, and floors both at `cbtmintimeout`
rather than the close timeout at `cbtinitialtimeout`; before it has `cbtmincircs` times it uses a
fixed 60 s, not `cbtinitialtimeout`.
-/
import AnonRpcTor.Funs
import AnonRpcTor.Spec.Cbt
import Mathlib.Algebra.Order.Floor.Semifield

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs

open AnonRpcTor.Spec

theorem bucket_width_val : path.cbt.BUCKET_WIDTH_MS.val = 10 := by
  unfold path.cbt.BUCKET_WIDTH_MS; rfl

@[step] theorem build_scale_spec (n : Std.U8) :
    path.cbt.build_scale n ⦃ r => r.val = actions n.val ⦄ := by
  unfold path.cbt.build_scale
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have hn : n.val ≤ 255 := by scalar_tac
  have hf := core.convert.num.FromU64U8.from_val_eq n
  step*
  all_goals simp only [hf, U64.max, actions] at *
  · have : n.val * i.val ≤ 255 * 256 := Nat.mul_le_mul (by omega) (by omega)
    have : 2 ^ 16 ≤ 2 ^ U64.numBits := Nat.pow_le_pow_right (by norm_num) (by simp [U64.numBits])
    omega
  · rw [r_post, i1_post, i_post]

theorem bucket_center_spec (t : Std.U32) :
    path.cbt.bucket_center t ⦃ r => r.val = binCenter t.val ⦄ := by
  unfold path.cbt.bucket_center
  have hw := bucket_width_val
  have ht := t.hBounds
  step*
  simp only [hw] at *
  simp only [binCenter, binWidth] at *
  omega

@[step] theorem u8_clamp_spec (x lo hi : Std.U8) (h : lo.val ≤ hi.val) :
    core.cmp.impls.OrdU8.clamp x lo hi ⦃ r => r.val = min (max x.val lo.val) hi.val ⦄ := by
  unfold core.cmp.impls.OrdU8.clamp UScalar.clamp
  simp only [massert, h, ite_true]
  split_ifs <;> simp [WP.spec_ok] <;> omega

theorem action_len_max_val : path.cbt.ACTION_LEN_MAX.val = 64 := by
  unfold path.cbt.ACTION_LEN_MAX; rfl

theorem one_way_len_max_val : path.cbt.ONE_WAY_LEN_MAX.val = 128 := by
  unfold path.cbt.ONE_WAY_LEN_MAX; rfl

/-- The scale of each action: `2 * Actions(N)` for a build of `N` hops, clamped to `[3, 64]`. -/
def actionScale : path.cbt.Action → Nat
  | .BuildCircuit n => 2 * actions (min (max n.val 3) 64)
  | .ExtendCircuit i l =>
    2 * (actions (min (max l.val (min i.val 64)) 64) - actions (min i.val 64))
  | .RoundTrip n => 2 * min n.val 64
  | .OneWay n => min n.val 128

theorem actions_mono {a b : Nat} (h : a ≤ b) : actions a ≤ actions b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem timeout_scale_spec (a : path.cbt.Action) :
    path.cbt.Action.timeout_scale a ⦃ r => r.val = actionScale a ⦄ := by
  have hmax := action_len_max_val
  have hone := one_way_len_max_val
  unfold path.cbt.Action.timeout_scale
  have h64 : actions 64 = 2080 := rfl
  have hle : ∀ n, n ≤ 64 → actions n ≤ 2080 := fun n hn => h64 ▸ actions_mono hn
  cases a with
  | BuildCircuit n =>
    step*
    simp only [hmax] at *
    simp only [actionScale]; rw [r_post, i1_post, i_post, Nat.mul_comm]
  | ExtendCircuit i l =>
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
    step*
    all_goals simp only [hmax, core.cmp.impls.OrdU8.min_val] at *
    all_goals first
      | (simp only [actionScale]; rw [r_post, i2_post, i1_post, i_post, last1_post, Nat.mul_comm])
      | (rw [i_post, i1_post]; exact actions_mono (by omega))
  | RoundTrip n =>
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
    step*
    simp only [core.convert.num.FromU64U8.from_val_eq, core.cmp.impls.OrdU8.min_val,
      hmax] at *
    simp only [actionScale]; omega
  | OneWay n =>
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, WP.spec_ok]
    simp only [actionScale, core.convert.num.FromU64U8.from_val_eq,
      core.cmp.impls.OrdU8.min_val, hone]

@[step] theorem u128_saturating_mul_spec (x y : Std.U128) :
    core.num.U128.saturating_mul x y ⦃ r => r.val = min (x.val * y.val) U128.max ⦄ := by
  unfold core.num.U128.saturating_mul
  apply (WP.spec_ok _).mpr
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat]
  have : U128.max < 2 ^ UScalarTy.U128.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem u128_saturating_add_val (x y : Std.U128) :
    (core.num.U128.saturating_add x y).val = min (x.val + y.val) U128.max := by
  unfold core.num.U128.saturating_add UScalar.saturating_add
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat]
  have h1 : UScalar.max UScalarTy.U128 = U128.max := by simp [U128.max]
  have : U128.max < 2 ^ 128 := by scalar_tac
  rw [h1, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
  omega

@[step] theorem u64_try_from_u128_unwrap (x : Std.U128) :
    U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x ⦃ r =>
      (core.result.Result.unwrap_or r core.num.U64.MAX).val = min x.val U64.max ⦄ := by
  unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from core.num.tryFromUScalar
  have h1 : UScalar.max UScalarTy.U64 = U64.max := by simp [U64.max]
  have h2 : U64.max < 2 ^ UScalarTy.U64.numBits := by scalar_tac
  have h3 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
  split_ifs with h
  · simp only [WP.spec_ok, core.result.Result.unwrap_or, UScalar.cast_val_eq]
    rw [h1] at h
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [WP.spec_ok, core.result.Result.unwrap_or, h3]
    rw [h1] at h
    omega

theorem result_fraction_bits_val : path.fixed.RESULT_FRACTION_BITS.val = 32 := by
  unfold path.fixed.RESULT_FRACTION_BITS; rfl

/-- `⌊v / 2^32⌋ * s + ⌊(v mod 2^32) * s / 2^32⌋ = ⌊v * s / 2^32⌋`: splitting the 32.32 value into
its whole and fraction parts loses nothing. -/
theorem split_q32 (v s : Nat) : v / 2 ^ 32 * s + v % 2 ^ 32 * s / 2 ^ 32 = v * s / 2 ^ 32 := by
  conv_rhs => rw [← Nat.div_add_mod v (2 ^ 32)]
  rw [show (2 ^ 32 * (v / 2 ^ 32) + v % 2 ^ 32) * s = v % 2 ^ 32 * s + v / 2 ^ 32 * s * 2 ^ 32 by
    ring, Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm]

/-- `scaled_ms`: the 32.32 value times `scale / reference`, rounded down, saturated at `u128::MAX`
before the division and at `u64::MAX` after it. -/
theorem scaled_ms_spec (v : Std.U128) (scale reference : Std.U64) (hr : 0 < reference.val) :
    path.cbt.scaled_ms v scale reference ⦃ r =>
      r.val = min (min (v.val * scale.val / 2 ^ 32) U128.max / reference.val) U64.max ⦄ := by
  unfold path.cbt.scaled_ms
  have hb := result_fraction_bits_val
  simp only [massert, show reference > 0#u64 from hr, ite_true, Aeneas.Std.bind_ok,
    Aeneas.Std.lift]
  have hs := core.convert.num.FromU128U64.from_val_eq scale
  have hrf := core.convert.num.FromU128U64.from_val_eq reference
  have hsc : scale.val < 2 ^ 64 := by scalar_tac
  step*
  all_goals have hi : i.val = 2 ^ 32 := by rw [i_post, hb, U128.size_def]; simp [U128.numBits]
  · rw [UScalar.val_and, mask_post, hi, Nat.and_two_pow_sub_one_eq_mod, hs]
    have : v.val % 2 ^ 32 * scale.val < 2 ^ 32 * 2 ^ 64 :=
      Nat.mul_lt_mul'' (Nat.mod_lt _ (by positivity)) hsc
    scalar_tac
  rw [r_post, ms_post, u128_saturating_add_val, whole_post, fraction_post, i5_post, i1_post, hb,
    hrf, hs, UScalar.val_and, mask_post, hi, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hsplit := split_q32 v.val scale.val
  have hv : v.val / 2 ^ 32 * scale.val ≤ v.val * scale.val / 2 ^ 32 := by omega
  rcases Nat.lt_or_ge (v.val / 2 ^ 32 * scale.val) (U128.max + 1) with h | h
  · rw [Nat.min_eq_left (by omega : v.val / 2 ^ 32 * scale.val ≤ U128.max), hsplit]
  · rw [Nat.min_eq_right (by omega : U128.max ≤ v.val / 2 ^ 32 * scale.val),
      Nat.min_eq_right (by omega : U128.max ≤ U128.max + _),
      Nat.min_eq_right (by omega : U128.max ≤ v.val * scale.val / 2 ^ 32)]

/-- A timeout in 32.32 milliseconds scaled to a build of `N` hops: when nothing saturates,
`scaled_ms` is torspec's `t * Actions(N) / Actions(3)` rounded down (`Spec.scaledTimeout`). -/
theorem scaled_ms_build (v : Std.U128) (n : Std.U8) (scale reference : Std.U64)
    (hs : scale.val = actionScale (.BuildCircuit n))
    (hr : reference.val = actionScale (.BuildCircuit 3#u8))
    (hfit : v.val * scale.val / 2 ^ 32 ≤ U128.max) :
    path.cbt.scaled_ms v scale reference ⦃ r =>
      r.val = min ⌊scaledTimeout ((v.val : ℝ) / 2 ^ 32) (min (max n.val 3) 64)⌋₊ U64.max ⦄ := by
  have h3 : actionScale (.BuildCircuit 3#u8) = 12 := rfl
  apply WP.spec_mono (scaled_ms_spec v scale reference (by rw [hr, h3]; norm_num))
  intro r hr'
  rw [hr', Nat.min_eq_left hfit, Nat.div_div_eq_div_mul, hr, h3, hs]
  congr 1
  simp only [actionScale, scaledTimeout]
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  congr 1
  have : (actions 3 : ℝ) = 6 := by norm_num [actions]
  push_cast
  rw [this]
  field_simp
  ring

/-- The product of two 64.64 numbers: `a * b * 2^64 / 2^128` splits into four 64-bit
partial products. -/
theorem split_mul (a b : Nat) :
    a * b / 2 ^ 64 = a / 2 ^ 64 * (b / 2 ^ 64) * 2 ^ 64
      + (a / 2 ^ 64 * (b % 2 ^ 64) + a % 2 ^ 64 * (b / 2 ^ 64))
      + a % 2 ^ 64 * (b % 2 ^ 64) / 2 ^ 64 := by
  conv_lhs => rw [← Nat.div_add_mod a (2 ^ 64), ← Nat.div_add_mod b (2 ^ 64)]
  rw [show (2 ^ 64 * (a / 2 ^ 64) + a % 2 ^ 64) * (2 ^ 64 * (b / 2 ^ 64) + b % 2 ^ 64) =
      a % 2 ^ 64 * (b % 2 ^ 64) + (a / 2 ^ 64 * (b / 2 ^ 64) * 2 ^ 64
        + (a / 2 ^ 64 * (b % 2 ^ 64) + a % 2 ^ 64 * (b / 2 ^ 64))) * 2 ^ 64 by ring,
    Nat.add_mul_div_right _ _ (by positivity)]
  omega

theorem mul_spec (a b : Std.U128) :
    path.fixed.mul a b ⦃ r => r.map (·.val) =
      if a.val * b.val / 2 ^ 64 ≤ U128.max then some (a.val * b.val / 2 ^ 64) else none ⦄ := by
  unfold path.fixed.mul path.fixed.LOW_MASK path.fixed.ONE
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have hM : U128.max = 2 ^ 128 - 1 := by simp [U128.max_eq]
  have ha : a.val < 2 ^ 128 := by scalar_tac
  have hb : b.val < 2 ^ 128 := by scalar_tac
  have hsplit := split_mul a.val b.val
  step*
  have hx : x.val = 2 ^ 64 := by rw [x_post, U128.size_def]; simp [U128.numBits]
  have hmask : ∀ c : Std.U128, (c &&& i).val = c.val % 2 ^ 64 := by
    intro c; rw [UScalar.val_and, i_post, hx, Nat.and_two_pow_sub_one_eq_mod]
  have hah : a_high.val = a.val / 2 ^ 64 := by rw [a_high_post, Nat.shiftRight_eq_div_pow]
  have hbh : b_high.val = b.val / 2 ^ 64 := by rw [b_high_post, Nat.shiftRight_eq_div_pow]
  have hah' : a.val / 2 ^ 64 < 2 ^ 64 := by omega
  have hbh' : b.val / 2 ^ 64 < 2 ^ 64 := by omega
  have hal : a.val % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hbl : b.val % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have p1 : a.val / 2 ^ 64 * (b.val / 2 ^ 64) < 2 ^ 128 := by
    calc _ < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hah' hbh'
      _ = 2 ^ 128 := by norm_num
  have p2 : a.val / 2 ^ 64 * (b.val % 2 ^ 64) < 2 ^ 128 := by
    calc _ < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hah' hbl
      _ = 2 ^ 128 := by norm_num
  have p3 : a.val % 2 ^ 64 * (b.val / 2 ^ 64) < 2 ^ 128 := by
    calc _ < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hal hbh'
      _ = 2 ^ 128 := by norm_num
  have p4 : a.val % 2 ^ 64 * (b.val % 2 ^ 64) < 2 ^ 128 := by
    calc _ < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hal hbl
      _ = 2 ^ 128 := by norm_num
  have c1 := U128.checked_mul_bv_spec a_high b_high
  rcases e1 : a_high.checked_mul b_high with _ | v1 <;> simp only [e1] at c1
  · rw [hah, hbh] at c1; omega
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, Aeneas.Std.bind_ok]
  step*
  have hi1 : i1.val = 2 ^ 64 := by rw [i1_post, U128.size_def]; simp [U128.numBits]
  rw [hah, hbh] at c1
  have c2 := U128.checked_mul_bv_spec v1 i1
  rcases e2 : v1.checked_mul i1 with _ | v2 <;> simp only [e2] at c2 <;>
    simp only [Aeneas.Std.bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  · simp only [WP.spec_ok, Option.map_none]
    rw [c1.2.1, hi1] at c2
    split_ifs <;> first | rfl | (exfalso; omega)
  have hp2 : a_high.val * (b &&& i).val ≤ U128.max := by rw [hmask, hah]; omega
  have hp3 : (a &&& i).val * b_high.val ≤ U128.max := by rw [hmask, hbh]; omega
  have hp4 : (a &&& i).val * (b &&& i).val ≤ U128.max := by rw [hmask, hmask]; omega
  step*
  rw [c1.2.1, hi1] at c2
  rw [hmask, hah] at i2_post
  rw [hmask, hbh] at i3_post
  have c3 := U128.checked_add_bv_spec i2 i3
  rcases e3 : i2.checked_add i3 with _ | v3 <;> simp only [e3] at c3 <;>
    simp only [Aeneas.Std.bind_ok]
  · simp only [WP.spec_ok, Option.map_none]
    split_ifs <;> first | rfl | (exfalso; omega)
  step*
  rw [hmask, hmask] at i4_post
  have c4 := U128.checked_add_bv_spec v2 v3
  rcases e4 : v2.checked_add v3 with _ | v4 <;> simp only [e4] at c4 <;>
    simp only [Aeneas.Std.bind_ok]
  · simp only [WP.spec_ok, Option.map_none]
    split_ifs <;> first | rfl | (exfalso; omega)
  have c5 := U128.checked_add_bv_spec v4 bottom
  rw [bottom_post, i4_post, Nat.shiftRight_eq_div_pow] at c5
  simp only [WP.spec_ok]
  rcases e5 : v4.checked_add bottom with _ | v5 <;> simp only [e5] at c5
  · simp only [Option.map_none]
    split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [Option.map_some]
    split_ifs <;> (congr 1; omega)

/-- The loop state of `exp_fraction`: the terms `x^k / k!` in 64.64 fixed point never grow, and
the sum stays within `3 * 2^64`. -/
def ExpInv (x : Nat) (it : core.ops.range.RangeInclusive Std.U32) (sum term : Nat) : Prop :=
  it.end.val = 40 ∧ 1 ≤ it.start.val ∧ it.start.val ≤ 40 ∧ x < 2 ^ 64 ∧ 2 ^ 64 ≤ sum ∧
    term ≤ 2 ^ 64 ∧
    (if it.start.val = 1 ∧ it.exhausted = false then sum = 2 ^ 64 ∧ term = 2 ^ 64
     else sum + term ≤ 3 * 2 ^ 64)

def expMeasure (it : core.ops.range.RangeInclusive Std.U32) : Nat :=
  if it.exhausted then 0 else 41 - it.start.val

theorem exp_step {start sum term t3 : Nat} {ex : Bool} (hs1 : 1 ≤ start)
    (hk : if start = 1 ∧ ex = false then sum = 2 ^ 64 ∧ term = 2 ^ 64 else sum + term ≤ 3 * 2 ^ 64)
    (hexh : ex = false) (hdiv : t3 * start ≤ term) :
    sum + t3 ≤ 3 * 2 ^ 64 ∧ sum + 2 * t3 ≤ 3 * 2 ^ 64 := by
  split_ifs at hk with hc
  · obtain ⟨hc1, -⟩ := hc
    obtain ⟨h1, h2⟩ := hk
    rw [hc1] at hdiv; omega
  · have h2 : 2 ≤ start := by
      by_contra hlt
      exact hc ⟨by omega, hexh⟩
    have : 2 * t3 ≤ term := le_trans (Nat.mul_le_mul_right _ h2) (by rw [Nat.mul_comm]; exact hdiv)
    omega

theorem exp_body_spec (x : Std.U128) (it : core.ops.range.RangeInclusive Std.U32)
    (sum term : Std.U128) (h : ExpInv x.val it sum.val term.val) :
    path.fixed.exp_fraction_loop.body x it sum term ⦃ r =>
      match r with
      | .done y => 2 ^ 64 ≤ y.val ∧ y.val ≤ 3 * 2 ^ 64
      | .cont (it', sum', term') =>
          ExpInv x.val it' sum'.val term'.val ∧ expMeasure it' < expMeasure it ⦄ := by
  obtain ⟨he, hs1, hs40, hx, hsum, hterm, hk⟩ := h
  unfold path.fixed.exp_fraction_loop.body
  step*
  · refine ⟨hsum, ?_⟩
    split_ifs at hk <;> omega
  · have ho : o = some k := by assumption
    have hne : ¬ (it.exhausted = true ∨ it.end.val < it.start.val) := by
      intro hc; simp only [hc, ite_true] at o_post; rw [o_post.1] at ho; cases ho
    simp only [hne, ite_false] at o_post
    have hkv : k = it.start := by
      split_ifs at o_post <;> (rw [o_post.1] at ho; cases ho; rfl)
    subst hkv
    have hexh : it.exhausted = false := by simpa using (not_or.mp hne).1
    have htx : term.val * x.val < 2 ^ 128 := by
      calc term.val * x.val < 2 ^ 64 * 2 ^ 64 :=
            Nat.mul_lt_mul_of_le_of_lt hterm hx (by positivity)
        _ = 2 ^ 128 := by norm_num
    have hi1 : i1.val ≤ term.val := by
      rw [i1_post, Nat.shiftRight_eq_div_pow, i_post]
      exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hx.le)
    have hprod : product.val ≤ term.val := by
      rw [product_post, r_post]; omega
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
    have hkk := core.convert.num.FromU64U32.from_val_eq it.start
    have hk0 : (core.convert.num.FromU64U32.from it.start).val ≠ 0 := by rw [hkk]; omega
    step*
    all_goals have ht1 := core.convert.num.FromU128U64.from_val_eq i3
    all_goals have hdiv : i3.val * it.start.val ≤ term.val := by rw [i3_post, hkk]; exact le_trans (Nat.div_mul_le_self _ _) hprod
    · refine ⟨hsum, ?_⟩
      split_ifs at hk <;> omega
    all_goals obtain ⟨hsum3, hsum4⟩ := exp_step hs1 hk hexh hdiv
    · rw [ht1]; have : U128.max = 2 ^ 128 - 1 := by simp [U128.max_eq]
      omega
    · rw [ht1] at sum1_post
      have hi3 : i3.val ≤ term.val := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hdiv
      split_ifs at o_post with hlt
      · obtain ⟨-, hst, hend, hex⟩ := o_post
        refine ⟨⟨by rw [hend, he], by omega, by omega, hx, by omega, by rw [ht1]; omega, ?_⟩, ?_⟩
        · split_ifs with hc
          · omega
          · rw [sum1_post, ht1]; omega
        · simp only [expMeasure, hex, hexh, Bool.false_eq_true, ite_false]; omega
      · obtain ⟨-, hst, hend, hex⟩ := o_post
        refine ⟨⟨by rw [hend, he], by rw [hst]; omega, by rw [hst]; omega, hx, by omega,
          by rw [ht1]; omega, ?_⟩, ?_⟩
        · split_ifs with hc
          · simp [hex] at hc
          · rw [sum1_post, ht1]; omega
        · simp only [expMeasure, hex, hexh, Bool.false_eq_true, ite_false, ite_true]; omega

theorem ln2_val : path.fixed.LN2.val = 12786308645202655660 := by
  unfold path.fixed.LN2; rfl

/-- `exp_fraction` never panics, and its result lies in `[2^64, 3 * 2^64]`: one plus a sum of
terms none larger than the one before. -/
theorem exp_fraction_spec (f : Std.U128) (hf : f.val < 2 ^ 64) :
    path.fixed.exp_fraction f ⦃ r => 2 ^ 64 ≤ r.val ∧ r.val ≤ 3 * 2 ^ 64 ⦄ := by
  unfold path.fixed.exp_fraction path.fixed.ONE
  have hl := ln2_val
  step*
  have hi : i.val = 2 ^ 64 := by rw [i_post, U128.size_def]; simp [U128.numBits]
  have hend : iter.end.val = 40 := by
    rw [«anon_rpc_tor.path.fixed.EXP_TERMS_MAX_post»]; unfold path.fixed.EXP_TERMS_MAX; rfl
  have hx : exponent.val < 2 ^ 64 := by
    rw [exponent_post, i1_post, hl, Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    calc f.val * 12786308645202655660 < 2 ^ 64 * 12786308645202655660 :=
          Nat.mul_lt_mul_of_pos_right hf (by norm_num)
      _ ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_left _ (by norm_num)
  unfold path.fixed.exp_fraction_loop
  apply loop.spec_decr_nat
    (fun (s : core.ops.range.RangeInclusive Std.U32 × Std.U128 × Std.U128) => expMeasure s.1)
    (fun s => ExpInv exponent.val s.1 s.2.1.val s.2.2.val)
  · rintro ⟨it, sm, tm⟩ hinv
    apply WP.spec_mono (exp_body_spec exponent it sm tm hinv)
    intro res hr
    cases res with
    | done y => exact hr
    | cont st =>
      obtain ⟨it', sm', tm'⟩ := st
      exact hr
  · refine ⟨hend, ?_, ?_, hx, ?_, ?_, ?_⟩
    · rw [iter_post]; rfl
    · rw [iter_post]; decide
    · rw [hi]
    · rw [hi]
    · rw [iter_post, «Bool.false_post»]
      simp only [hi]
      split_ifs <;> simp

theorem u128_leading_zeros_val (v : Std.U128) :
    (core.num.U128.leading_zeros v).val = if v.val = 0 then 128 else 128 - Nat.log 2 v.val - 1 := by
  have hvb : v.val = v.bv.toNat := rfl
  have hl : (core.num.U128.leading_zeros v).val = BitVec.leadingZeros v.bv % 2 ^ 32 := by
    show (BitVec.ofNat 32 (BitVec.leadingZeros v.bv)).toNat = _
    rw [BitVec.toNat_ofNat]
  rw [hl, BitVec.leadingZeros]
  by_cases h0 : v.bv = 0
  · have : v.val = 0 := by rw [hvb, h0]; rfl
    simp [h0, this]
  · have : v.val ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by rw [← hvb, e]; rfl))
    simp only [h0, this, ↓reduceIte, ← hvb]
    omega

/-- `exp2_scaled`: `base * 2^(e / 2^64)` in 32.32 fixed point, saturated at `u128::MAX`, where
the fractional power `2^(e mod 2^64 / 2^64)` is `exp_fraction`'s `E / 2^64`. The whole part of the
exponent shifts exactly. -/
theorem exp2_scaled_spec (base : Std.U64) (e : Std.U128) (hb0 : 0 < base.val)
    (hb : base.val < 2 ^ 62) :
    path.fixed.exp2_scaled base e ⦃ r => ∃ E, 2 ^ 64 ≤ E ∧ E ≤ 3 * 2 ^ 64 ∧
      r.val = min (base.val * E * 2 ^ (e.val / 2 ^ 64) / 2 ^ 32) U128.max ⦄ := by
  unfold path.fixed.exp2_scaled path.fixed.LOW_MASK
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  step*
  have hx : x.val = 2 ^ 64 := by rw [x_post, U128.size_def]; simp [U128.numBits]
  have hm : (e &&& i1).val < 2 ^ 64 := by
    rw [UScalar.val_and, i1_post, hx, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
  step with exp_fraction_spec _ hm
  have hbv := core.convert.num.FromU128U64.from_val_eq base
  have hsc : base.val * i3.val < 2 ^ 128 := by
    calc base.val * i3.val < 2 ^ 62 * (3 * 2 ^ 64 + 1) :=
          Nat.mul_lt_mul_of_lt_of_le hb (by omega) (by positivity)
      _ ≤ 2 ^ 128 := by norm_num
  step*
  rw [hbv] at scaled_post
  have hW : whole.val = e.val / 2 ^ 64 := by rw [whole_post, Nat.shiftRight_eq_div_pow]
  have hspos : 0 < scaled.val := by rw [scaled_post]; positivity
  have hMax : U128.max = 2 ^ 128 - 1 := by simp [U128.max_eq]
  have hMX : core.num.U128.MAX.val = U128.max := by simp [core.num.U128.MAX, U128.max_eq, U128.rMax]
  have hfb : path.fixed.FRACTION_BITS.val = 64 := by unfold path.fixed.FRACTION_BITS; rfl
  have hrb := result_fraction_bits_val
  unfold U32.Insts.CoreConvertTryFromU128TryFromIntError.try_from core.num.tryFromUScalar
  have hU32 : UScalar.max UScalarTy.U32 = 2 ^ 32 - 1 := by simp [U32.max_eq]
  split_ifs with hw
  · simp only [Aeneas.Std.bind_ok]
    rw [hU32] at hw
    have hsh : (UScalar.cast UScalarTy.U32 whole).val = e.val / 2 ^ 64 := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega), hW]
    have hS : scaled.val < 2 ^ 128 := by rw [scaled_post]; exact hsc
    have hL := Nat.pow_log_le_self 2 hspos.ne'
    have hL' := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) scaled.val
    have hlz := u128_leading_zeros_val scaled
    simp only [hspos.ne', ite_false] at hlz
    have hLle : Nat.log 2 scaled.val < 128 := by
      by_contra hc
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.mp hc)
      omega
    step*
    · refine ⟨i3.val, i3_post, i3_post1, ?_⟩
      rw [r_post, Nat.shiftRight_eq_div_pow, i4_post, drop_post, hfb, hrb, hsh]
      have hs32 : e.val / 2 ^ 64 ≤ 32 := by
        have := i4_post1; rw [drop_post, hfb, hrb, hsh] at this; omega
      rw [← scaled_post, show 2 ^ 32 = 2 ^ (64 - 32 - e.val / 2 ^ 64) * 2 ^ (e.val / 2 ^ 64) by
        rw [← pow_add]; congr 1; omega, Nat.mul_div_mul_right _ _ (by positivity)]
      symm; apply Nat.min_eq_left
      have := Nat.div_le_self scaled.val (2 ^ (64 - 32 - e.val / 2 ^ 64))
      omega
    · refine ⟨i3.val, i3_post, i3_post1, ?_⟩
      have hgt : raise > core.num.U128.leading_zeros scaled := by assumption
      have hgt' : (core.num.U128.leading_zeros scaled).val < raise.val := hgt
      rw [hlz, raise_post, hsh, drop_post, hfb, hrb] at hgt'
      rw [hMX, ← scaled_post]
      symm; apply Nat.min_eq_right
      have hs32 : 32 ≤ e.val / 2 ^ 64 := by omega
      rw [show 2 ^ (e.val / 2 ^ 64) = 2 ^ (e.val / 2 ^ 64 - 32) * 2 ^ 32 by
        rw [← pow_add]; congr 1; omega, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
      have : 2 ^ 128 ≤ 2 ^ Nat.log 2 scaled.val * 2 ^ (e.val / 2 ^ 64 - 32) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul_right (2 ^ (e.val / 2 ^ 64 - 32)) hL
      omega
    · refine ⟨i3.val, i3_post, i3_post1, ?_⟩
      have hng : ¬raise > core.num.U128.leading_zeros scaled := by assumption
      have hng' : ¬ (core.num.U128.leading_zeros scaled).val < raise.val := hng
      rw [hlz, raise_post, hsh, drop_post, hfb, hrb] at hng'
      have hs32 : 32 ≤ e.val / 2 ^ 64 := by
        have := raise_post1; rw [drop_post, hfb, hrb, hsh] at this; omega
      have hfit : scaled.val * 2 ^ (e.val / 2 ^ 64 - 32) < 2 ^ 128 := by
        calc scaled.val * 2 ^ (e.val / 2 ^ 64 - 32)
            < 2 ^ (Nat.log 2 scaled.val + 1) * 2 ^ (e.val / 2 ^ 64 - 32) :=
              Nat.mul_lt_mul_of_pos_right hL' (by positivity)
          _ ≤ 2 ^ 128 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [r_post, Nat.shiftLeft_eq, raise_post, hsh, drop_post, hfb, hrb, U128.size_def,
        show U128.numBits = 128 by simp [U128.numBits], Nat.mod_eq_of_lt (by
          rw [show 64 - 32 = 32 by rfl] at *; omega)]
      rw [← scaled_post, show 2 ^ (e.val / 2 ^ 64) = 2 ^ (e.val / 2 ^ 64 - 32) * 2 ^ 32 by
        rw [← pow_add]; congr 1; omega, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
      symm; apply Nat.min_eq_left
      omega
  · simp only [Aeneas.Std.bind_ok, WP.spec_ok]
    refine ⟨i3.val, i3_post, i3_post1, ?_⟩
    rw [hMX]
    symm; apply Nat.min_eq_right
    rw [hU32] at hw
    have h1 : 2 ^ 128 ≤ 2 ^ (e.val / 2 ^ 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ 32 ≤ base.val * i3.val := le_trans (by norm_num) (Nat.mul_le_mul hb0 i3_post)
    calc U128.max ≤ 2 ^ 32 * 2 ^ 128 / 2 ^ 32 := by rw [hMax]; norm_num
      _ ≤ _ := Nat.div_le_div_right (Nat.mul_le_mul h2 h1)

/-- `quantile`: `Xm * 2^X` in 32.32 fixed point with `X = ⌊L * ln / 2^64⌋` the 64.64 product
of `1 / alpha / ln 2` and `ln(1 / (1 - q))`, the form `Spec.quantile_log2_form` gives the Pareto
quantile; `u128::MAX` when the product overflows. -/
theorem quantile_spec (xm : Std.U64) (inv ln : Std.U128) (hx0 : 0 < xm.val)
    (hx : xm.val < 2 ^ 62) :
    path.cbt.quantile xm inv ln ⦃ r =>
      if inv.val * ln.val / 2 ^ 64 ≤ U128.max then
        ∃ E, 2 ^ 64 ≤ E ∧ E ≤ 3 * 2 ^ 64 ∧
          r.val = min (xm.val * E * 2 ^ (inv.val * ln.val / 2 ^ 64 / 2 ^ 64) / 2 ^ 32) U128.max
      else r.val = U128.max ⦄ := by
  unfold path.cbt.quantile
  apply WP.spec_bind (mul_spec inv ln)
  intro o ho
  cases o with
  | none =>
    simp only [Option.map_none] at ho
    split_ifs at ho with h
    simp only [h, ite_false, core.option.Option.map_or, WP.spec_ok]
    simp [core.num.U128.MAX, U128.max_eq, U128.rMax]
  | some X =>
    simp only [Option.map_some] at ho
    split_ifs at ho with h
    simp only [Option.some.injEq] at ho
    simp only [h, ite_true, core.option.Option.map_or,
      path.cbt.quantile.closure.Insts.CoreOpsFunctionFnOnceTupleU128U128.call_once]
    rw [← ho]
    exact exp2_scaled_spec xm X hx0 hx

end AnonRpcTor.Proofs
