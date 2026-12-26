/-
`congestion::bucket::TokenBucket` (`refill`, `adjust`, `TokenBucket::admit`) and `StreamFlow::admit` against
`Spec.FlowBucket`: tor-spec congestion-control.md (proposal 324 §4.1), the token-bucket rules.
The clock is the host's monotonic one, so each theorem takes `added_at_us ≤ now_us` (now never
goes back past the last refill); under it no `assert!` of `refill` fails.
-/
import AnonRpcTor.Spec.FlowBucket
import AnonRpcTor.Proofs.DirVerify

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.FlowBucket

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open AnonRpcTor.Spec.FlowBucket AnonRpcTor.Proofs.Dir

theorem u64_max_val : U64.max = u64Max := by simp [U64.max_eq, u64Max]

theorem satmul_ok (x y : Std.U64) : ∃ z : Std.U64, core.num.U64.saturating_mul x y = ok z ∧
    z.val = min (x.val * y.val) u64Max := by
  refine ⟨_, rfl, ?_⟩
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat, u64_max_val]
  rw [Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits, u64Max]; omega)]
  omega

theorem satsub_val (x y : Std.U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  unfold core.num.U64.saturating_sub UScalar.saturating_sub
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat]
  have : x.val < 2 ^ 64 := by scalar_tac
  rw [Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
  omega

theorem satadd_val (x y : Std.U64) :
    (core.num.U64.saturating_add x y).val = min (x.val + y.val) u64Max := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat]
  have h1 : UScalar.max UScalarTy.U64 = u64Max := by simp [UScalar.max, U64.max_eq, u64Max]
  rw [h1, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits, u64Max]; omega)]
  omega

theorem gap_ok : ∃ g : Std.U64, congestion.bucket.REFILL_GAP_US_MAX = ok g ∧ g.val = refillGapMax := by
  unfold congestion.bucket.REFILL_GAP_US_MAX
  have h := spec_ok_exists (U32.div_spec core.num.U32.MAX (y := 4#u32) (by decide))
  obtain ⟨i, hi, hiv⟩ := h
  simp only [hi, bind_ok, lift]
  have hc : (UScalar.cast .U64 i).val = i.val := by
    simp [UScalar.cast_val_eq]; scalar_tac
  have hiv' : i.val = (2 ^ 32 - 1) / 4 := by
    rw [hiv]; simp [core.num.U32.MAX, U32.rMax]
  have := spec_ok_exists (U64.mul_spec (x := UScalar.cast .U64 i) (y := congestion.bucket.US_PER_S)
    (by rw [hc, hiv']; simp [congestion.bucket.US_PER_S, U64.max_eq]))
  obtain ⟨g, hg, hgv⟩ := this
  refine ⟨g, hg, ?_⟩
  rw [hgv, hc, hiv']; simp [refillGapMax, usPerS, congestion.bucket.US_PER_S]

/-- `us_to_tokens` is `tokensFor`. -/
theorem us_to_tokens_ok (e r : Std.U64) : ∃ t : Std.U64,
    congestion.bucket.us_to_tokens e r = ok t ∧ t.val = tokensFor r.val e.val := by
  unfold congestion.bucket.us_to_tokens
  obtain ⟨z, hz, hzv⟩ := satmul_ok r e
  simp only [hz, bind_ok]
  obtain ⟨t, ht, htv⟩ := spec_ok_exists (U64.div_spec z (y := congestion.bucket.US_PER_S)
    (by simp [congestion.bucket.US_PER_S]))
  exact ⟨t, ht, by rw [htv, hzv]; simp [tokensFor, usPerS, congestion.bucket.US_PER_S]⟩

/-- `tokens_to_us`: none at rate 0, else the microseconds `t` octets take, rounded up. -/
theorem tokens_to_us_ok (t r : Std.U64) : ∃ o, congestion.bucket.tokens_to_us t r = ok o ∧
    (r.val = 0 → o = none) ∧ (r.val ≠ 0 → ∃ z : Std.U64, o = some z ∧
      min (t.val * usPerS) u64Max ≤ z.val * r.val ∧
      z.val * r.val < min (t.val * usPerS) u64Max + r.val) := by
  unfold congestion.bucket.tokens_to_us
  by_cases hr : r = 0#u64
  · have : r.val = 0 := by rw [hr]; rfl
    simp [hr, this]
  · have hr' : r.val ≠ 0 := by intro h; apply hr; apply UScalar.eq_of_val_eq; rw [h]; rfl
    obtain ⟨y, hy, hyv⟩ := satmul_ok t congestion.bucket.US_PER_S
    simp only [hr, ↓reduceIte, hy, bind_ok]
    obtain ⟨z, hz, hzv⟩ := spec_ok_exists (UScalar.div_ceil.spec_bounds y r hr')
    simp only [core.num.U64.div_ceil, hz, bind_ok]
    refine ⟨_, rfl, fun h => absurd h hr', fun _ => ⟨z, rfl, ?_⟩⟩
    have e : y.val = min (t.val * usPerS) u64Max := by
      rw [hyv]; simp [usPerS, congestion.bucket.US_PER_S]
    rw [← e]; exact hzv

theorem le_aux (a f n : Nat) (h1 : f ≤ n - a) (h2 : a ≤ n) : a + f ≤ n := by omega

/-- `refill` is `refilled` over the time since the last refill, and keeps the refill time within
the clock. -/
theorem refill_ok (b : congestion.bucket.TokenBucket) (now : Std.U64)
    (hclk : b.added_at_us.val ≤ now.val) :
    ∃ b', congestion.bucket.TokenBucket.refill b now = ok b' ∧
      b'.rate_bytes_per_s = b.rate_bytes_per_s ∧ b'.bytes_max = b.bytes_max ∧
      b'.bytes.val = refilled b.bytes_max.val b.rate_bytes_per_s.val b.bytes.val
        (now.val - b.added_at_us.val) ∧
      b.added_at_us.val ≤ b'.added_at_us.val ∧ b'.added_at_us.val ≤ now.val := by
  unfold congestion.bucket.TokenBucket.refill
  obtain ⟨g, hg, hgv⟩ := gap_ok
  have hs := satsub_val now b.added_at_us
  simp only [lift, bind_ok, hg]
  by_cases hgap : core.num.U64.saturating_sub now b.added_at_us > g
  · have : refillGapMax < now.val - b.added_at_us.val := by
      have : g.val < (core.num.U64.saturating_sub now b.added_at_us).val := by scalar_tac
      omega
    simp only [hgap, ↓reduceIte, ok.injEq, exists_eq_left']
    simp [refilled, this, hclk]
  have hle : ¬ refillGapMax < now.val - b.added_at_us.val := by
    have : ¬ g.val < (core.num.U64.saturating_sub now b.added_at_us).val := by scalar_tac
    omega
  simp only [hgap, ↓reduceIte]
  obtain ⟨t, ht, htv⟩ := us_to_tokens_ok (core.num.U64.saturating_sub now b.added_at_us)
    b.rate_bytes_per_s
  obtain ⟨o, ho, ho0, ho1⟩ := tokens_to_us_ok t b.rate_bytes_per_s
  simp only [ht, ho, bind_ok]
  -- How far the refill time moves: at most the time since the last refill.
  have hadv : (core.option.Option.unwrap_or o 0#u64).val ≤ now.val - b.added_at_us.val := by
    by_cases hr : b.rate_bytes_per_s.val = 0
    · rw [ho0 hr]; simp [core.option.Option.unwrap_or]
    · obtain ⟨z, rfl, hz1, hz2⟩ := ho1 hr
      simp only [core.option.Option.unwrap_or]
      have hfit : t.val * usPerS ≤ b.rate_bytes_per_s.val * (now.val - b.added_at_us.val) := by
        have := tokensFor_le b.rate_bytes_per_s.val (now.val - b.added_at_us.val)
        rw [htv, hs]; exact this
      have hmin : min (t.val * usPerS) u64Max ≤ t.val * usPerS := Nat.min_le_left _ _
      have hlt : z.val * b.rate_bytes_per_s.val <
          (now.val - b.added_at_us.val + 1) * b.rate_bytes_per_s.val := by
        rw [Nat.succ_mul, Nat.mul_comm (now.val - _)]
        generalize z.val * b.rate_bytes_per_s.val = A at *
        generalize b.rate_bytes_per_s.val * (now.val - b.added_at_us.val) = B at *
        generalize t.val * usPerS = C at *
        omega
      have := Nat.lt_of_mul_lt_mul_right hlt
      omega
  have hnow : now.val < 2 ^ 64 := by scalar_tac
  have hadd := satadd_val b.added_at_us (core.option.Option.unwrap_or o 0#u64)
  have hfin : (core.num.U64.saturating_add b.added_at_us
      (core.option.Option.unwrap_or o 0#u64)).val ≤ now.val := by
    rw [hadd]; exact Nat.le_trans (Nat.min_le_left _ _) (le_aux _ _ _ hadv hclk)
  have hm : (core.num.U64.saturating_add b.added_at_us
      (core.option.Option.unwrap_or o 0#u64)) ≤ now := by scalar_tac
  simp only [massert, hm, decide_true, ↓reduceIte, bind_ok, ok.injEq, exists_eq_left']
  refine ⟨by first | trivial | rfl, by first | trivial | rfl, ?_, ?_, hfin⟩
  · rw [core.cmp.impls.OrdU64.min_val, satadd_val, htv, hs]
    simp [refilled, hle, u64Max]
  · rw [hadd]; simp only [u64Max]; omega

/-- `adjust` refills, then takes the new rate and capacity and keeps the credit up to the new
capacity (`adjusted`); the refill time is now. -/
theorem adjust_ok (b : congestion.bucket.TokenBucket) (now rate cap : Std.U64)
    (hclk : b.added_at_us.val ≤ now.val) :
    ∃ b', congestion.bucket.TokenBucket.adjust b now rate cap = ok b' ∧
      b'.rate_bytes_per_s = rate ∧ b'.bytes_max = cap ∧
      b'.bytes.val = adjusted (refilled b.bytes_max.val b.rate_bytes_per_s.val b.bytes.val
        (now.val - b.added_at_us.val)) cap.val ∧
      b'.added_at_us.val = now.val := by
  unfold congestion.bucket.TokenBucket.adjust
  obtain ⟨b1, h1, -, -, hb, -, hle⟩ := refill_ok b now hclk
  simp only [h1, bind_ok, lift, ok.injEq, exists_eq_left']
  refine ⟨by first | trivial | rfl, by first | trivial | rfl, ?_, ?_⟩
  · rw [core.cmp.impls.OrdU64.min_val, hb]; rfl
  · rw [core.cmp.impls.OrdU64.max_val]; omega

theorem tokens_available_ok (b : congestion.bucket.TokenBucket) (t : Std.U64) :
    ∃ r, congestion.bucket.TokenBucket.tokens_available_at_us b t = ok r ∧
      ∀ w : Std.U64, r = .Ok w → b.added_at_us.val ≤ w.val := by
  unfold congestion.bucket.TokenBucket.tokens_available_at_us
  simp only [lift, bind_ok]
  split
  · simp
  split
  · simp
  split
  · simp
  obtain ⟨o, ho, -, ho1⟩ := tokens_to_us_ok (core.num.U64.saturating_sub t b.bytes) b.rate_bytes_per_s
  rename_i h0 hr hx
  have hr' : b.rate_bytes_per_s.val ≠ 0 := by
    intro h; apply hr; apply UScalar.eq_of_val_eq; rw [h]; rfl
  obtain ⟨z, rfl, -⟩ := ho1 hr'
  simp only [ho, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
  cases hc : U64.checked_add b.added_at_us (core.cmp.impls.OrdU64.max z congestion.bucket.TOKEN_WAIT_US_MIN) with
  | none => simp [hc]
  | some w =>
    have := U64.checked_add_bv_spec b.added_at_us
      (core.cmp.impls.OrdU64.max z congestion.bucket.TOKEN_WAIT_US_MIN)
    rw [hc] at this
    simp only [hc, ok.injEq, exists_eq_left', core.result.Result.Ok.injEq]
    rintro w' rfl
    obtain ⟨_, hw, -⟩ := this
    omega

/-- `TokenBucket::admit` (tokens are taken as data is packaged): no octets for an empty request; else after a
refill, `granted` octets of the credit when there is some; with none, blocked at capacity 0 and
otherwise blocked or a time to retry no earlier than the refill. -/
theorem admit_ok (b : congestion.bucket.TokenBucket) (now w : Std.U64)
    (hclk : b.added_at_us.val ≤ now.val) :
    ∃ a b', congestion.bucket.TokenBucket.admit b now w = ok (a, b') ∧
      (w.val = 0 → a = .Bytes 0#u64 ∧ b' = b) ∧
      (w.val ≠ 0 →
        let c := refilled b.bytes_max.val b.rate_bytes_per_s.val b.bytes.val
          (now.val - b.added_at_us.val)
        b'.rate_bytes_per_s = b.rate_bytes_per_s ∧ b'.bytes_max = b.bytes_max ∧
        b.added_at_us.val ≤ b'.added_at_us.val ∧ b'.added_at_us.val ≤ now.val ∧
        (0 < c → ∃ g : Std.U64, a = .Bytes g ∧ g.val = granted w.val c ∧ b'.bytes.val = c - g.val) ∧
        (c = 0 → b'.bytes.val = 0 ∧ (b.bytes_max.val = 0 → a = .Blocked) ∧
          (a = .Blocked ∨ ∃ t : Std.U64, a = .RetryAtUs t ∧ b'.added_at_us.val ≤ t.val))) := by
  unfold congestion.bucket.TokenBucket.admit
  by_cases hw : w = 0#u64
  · have : w.val = 0 := by rw [hw]; rfl
    simp [hw, this]
  have hw' : w.val ≠ 0 := by intro h; apply hw; apply UScalar.eq_of_val_eq; rw [h]; rfl
  obtain ⟨b1, h1, hr1, hm1, hb1, ha1, hn1⟩ := refill_ok b now hclk
  simp only [hw, ↓reduceIte, h1, bind_ok, lift]
  have hwake : core.cmp.impls.OrdU64.min (core.cmp.impls.OrdU64.min w congestion.bucket.WAKE_BYTES_MAX)
      b1.bytes_max ≤ b1.bytes_max := by
    have := core.cmp.impls.OrdU64.min_val (core.cmp.impls.OrdU64.min w congestion.bucket.WAKE_BYTES_MAX)
      b1.bytes_max
    scalar_tac
  simp only [massert, hwake, decide_true, Bool.or_true, ↓reduceIte, bind_ok]
  by_cases hpos : b1.bytes > 0#u64
  · have hp' : 0 < b1.bytes.val := by scalar_tac
    have hg := core.cmp.impls.OrdU64.min_val w b1.bytes
    obtain ⟨d, hd, hdv⟩ := spec_ok_exists (U64.sub_spec (x := b1.bytes)
      (y := core.cmp.impls.OrdU64.min w b1.bytes) (by rw [hg]; omega))
    simp only [hpos, ↓reduceIte, hd, bind_ok]
    refine ⟨_, _, rfl, fun h => absurd h hw', fun _ => ?_⟩
    rw [← hb1]
    refine ⟨hr1, hm1, ha1, hn1, fun _ => ⟨_, rfl, by rw [hg]; rfl, by rw [hdv.1]⟩, fun h => by omega⟩
  have hz : b1.bytes.val = 0 := by scalar_tac
  simp only [hpos, ↓reduceIte]
  by_cases hmax : b1.bytes_max = 0#u64
  · simp only [hmax, ↓reduceIte]
    refine ⟨_, _, rfl, fun h => absurd h hw', fun _ => ?_⟩
    rw [← hb1]
    exact ⟨hr1, hm1, ha1, hn1, fun h => by omega, fun _ => ⟨hz, fun _ => by simp, by simp⟩⟩
  have hmax' : b.bytes_max.val ≠ 0 := by
    rw [← hm1]; intro h; apply hmax; apply UScalar.eq_of_val_eq; rw [h]; rfl
  simp only [hmax, ↓reduceIte]
  obtain ⟨r, hr, hrt⟩ := tokens_available_ok b1
    (core.cmp.impls.OrdU64.min (core.cmp.impls.OrdU64.min w congestion.bucket.WAKE_BYTES_MAX)
      b1.bytes_max)
  simp only [hr, bind_ok]
  cases r with
  | Ok t =>
    refine ⟨.RetryAtUs t, b1, ?_, fun h => absurd h hw', fun _ => ?_⟩
    · unfold core.result.Result.map_or
      simp [P.Insts.CoreOpsFunctionFnOnceTupleU64Admission,
        P.Insts.CoreOpsFunctionFnOnceTupleU64Admission.call_once,
        congestion.bucket.Admission.RetryAtUs.constructor]
    rw [← hb1]
    exact ⟨hr1, hm1, ha1, hn1, fun h => by omega, fun _ => ⟨hz, fun h => absurd h hmax',
      Or.inr ⟨t, rfl, by rw [← hb1] at *; exact hrt t rfl⟩⟩⟩
  | Err e =>
    simp only [core.result.Result.map_or]
    refine ⟨.Blocked, b1, by simp, fun h => absurd h hw', fun _ => ?_⟩
    rw [← hb1]
    exact ⟨hr1, hm1, ha1, hn1, fun h => by omega, fun _ => ⟨hz, fun h => absurd h hmax', by simp⟩⟩

/-- `StreamFlow::admit` first applies the rate an accepted XON or XOFF left (rate and capacity
both that rate, `adjust_ok`), then admits from the bucket; the pending rate is spent. -/
theorem stream_admit_ok (sf : congestion.flow.StreamFlow) (now w : Std.U64)
    (hclk : sf.bucket.added_at_us.val ≤ now.val) :
    ∃ a sf', congestion.flow.StreamFlow.admit sf now w = ok (a, sf') ∧
      sf'.mode = sf.mode ∧ sf'.pending_rate_bytes_per_s = none ∧
      ∃ tb, congestion.bucket.TokenBucket.admit tb now w = ok (a, sf'.bucket) ∧
        tb.added_at_us.val ≤ now.val ∧
        (sf.pending_rate_bytes_per_s = none → tb = sf.bucket) ∧
        (∀ R, sf.pending_rate_bytes_per_s = some R →
          tb.rate_bytes_per_s = R ∧ tb.bytes_max = R ∧ tb.added_at_us.val = now.val ∧
          tb.bytes.val = adjusted (refilled sf.bucket.bytes_max.val sf.bucket.rate_bytes_per_s.val
            sf.bucket.bytes.val (now.val - sf.bucket.added_at_us.val)) R.val) := by
  obtain ⟨mode, bucket, pend⟩ := sf
  cases pend with
  | none =>
    have e : congestion.flow.StreamFlow.admit ⟨mode, bucket, none⟩ now w =
        (ok bucket >>= fun tb => tb.admit now w >>= fun p => ok (p.1, ⟨mode, p.2, none⟩)) := rfl
    obtain ⟨a, b', h, -⟩ := admit_ok bucket now w hclk
    rw [e]
    simp only [bind_tc_ok, bind_ok, h]
    refine ⟨a, { mode := mode, bucket := b', pending_rate_bytes_per_s := none }, rfl, rfl, rfl,
      bucket, h, hclk, fun _ => rfl, fun R h => ?_⟩
    simp at h
  | some R =>
    have e : congestion.flow.StreamFlow.admit ⟨mode, bucket, some R⟩ now w =
        (bucket.adjust now R R >>= fun tb =>
          tb.admit now w >>= fun p => ok (p.1, ⟨mode, p.2, none⟩)) := rfl
    obtain ⟨tb, htb, h1, h2, h3, h4⟩ := adjust_ok bucket now R R hclk
    obtain ⟨a, b', h, -⟩ := admit_ok tb now w (by omega)
    rw [e, htb]
    simp only [bind_tc_ok, bind_ok, h]
    refine ⟨a, { mode := mode, bucket := b', pending_rate_bytes_per_s := none }, rfl, rfl, rfl,
      tb, h, by omega, fun h => ?_, fun R' hR => ?_⟩
    · simp at h
    · simp only [Option.some.injEq] at hR
      subst hR
      exact ⟨h1, h2, h4, h3⟩

/-- The clock premise holds whenever now is the last refill time or later: here, now itself. -/
example (b : congestion.bucket.TokenBucket) : b.added_at_us.val ≤ b.added_at_us.val := Nat.le_refl _

end AnonRpcTor.Proofs.FlowBucket
