/-
# The Adler-32 from any check

On x86_64, i686 and armv7 `arch::adler32` consumes nothing and `adler32` runs the portable code
alone. To show that equal to the host's as functions, this file runs both from every check, its
two sums reduced or not: the portable code and the NEON kernel each work from sums below `2^16`,
and RFC 1950's step reduces them on the first byte (`fold_run_any`). With fewer than 32 bytes the
kernel consumes nothing and both run the portable code on the same check.
-/
import Inflate.Proofs.Adler32Kernel
open Aeneas Aeneas.Std Result ControlFlow

namespace inflate_decoder

theorem adlerStep_mod (lo hi b : Nat) :
    adlerStep (lo, hi) b = adlerStep (lo % 65521, hi % 65521) b := by
  simp only [adlerStep, Nat.mod_add_mod, Nat.add_mod_mod]

theorem fold_mod (l : List Nat) (hl : l ≠ []) (lo hi : Nat) :
    l.foldl adlerStep (lo, hi) = l.foldl adlerStep (lo % 65521, hi % 65521) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b t => rw [List.foldl_cons, List.foldl_cons, adlerStep_mod]

/-- `fold_run` from any two sums, for a run of at least one byte. -/
theorem fold_run_any (l : List Nat) (hl : l ≠ []) (lo hi : Nat) :
    l.foldl adlerStep (lo, hi) =
      ((lo + l.sum) % 65521, (hi + l.length * (lo + l.sum) - isumFrom 0 l) % 65521) := by
  rw [fold_mod l hl, fold_sums]
  have := isumFrom_le 0 l
  simp only [Nat.zero_add] at this
  congr 2
  rw [Nat.mul_add]; omega

/-- Sums below `2^16` stay below it through the steps. -/
theorem fold_lt (l : List Nat) : ∀ s : Nat × Nat, s.1 < 65536 → s.2 < 65536 →
    (l.foldl adlerStep s).1 < 65536 ∧ (l.foldl adlerStep s).2 < 65536 := by
  induction l with
  | nil => intro s h1 h2; exact ⟨h1, h2⟩
  | cons b t ih =>
    intro s _ _
    exact ih _ (by simp only [adlerStep]; omega) (by simp only [adlerStep]; omega)

theorem fold_reduced_any (l : List Nat) (hl : l ≠ []) (s : Nat × Nat) :
    (l.foldl adlerStep s).1 < 65521 ∧ (l.foldl adlerStep s).2 < 65521 := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b t =>
    rw [List.foldl_cons]
    exact fold_reduced t _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

/-- The portable loop from any two sums below `2^16`. -/
theorem portable_loop_any (low high : Std.U64) (rest : Slice Std.U8)
    (hl : low.val < 65536) (hh : high.val < 65536) :
    adler32.portable_loop low high rest ⦃ r =>
      (r.1.val, r.2.val) = (nats rest.val).foldl adlerStep (low.val, high.val) ⦄ := by
  unfold adler32.portable_loop
  refine loop_run _ (fun x : PortableState => x.2.2.length)
    (fun x : PortableState => x.1.val < 65536 ∧ x.2.1.val < 65536)
    (fun (x : PortableState) (r : Std.U64 × Std.U64) =>
      (r.1.val, r.2.val) = (nats x.2.2.val).foldl adlerStep (x.1.val, x.2.1.val))
    ?_ (low, high, rest) ⟨hl, hh⟩
  rintro ⟨lo, hi, rest⟩ ⟨hl, hh⟩
  dsimp only at hl hh ⊢
  unfold adler32.portable_loop.body
  have hRB : adler32.RUN_BYTES.val = 5552 := by simp [adler32.RUN_BYTES]
  have hM : (core.convert.num.FromU64U32.from adler32.MODULUS).val = 65521 := by
    rw [core.convert.num.FromU64U32.from_val_eq]; simp [adler32.MODULUS]
  simp only [core.slice.Slice.is_empty, lift, Slice.len, core.cmp.impls.OrdUsize.min]
  by_cases he : rest.val.length = 0
  · have : rest.val = [] := List.eq_nil_of_length_eq_zero he
    simp [Steps, this]
  · simp only [he, decide_false, Bool.false_eq_true, ite_false, bind_ok]
    have hfrom := core.convert.num.FromU64U32.from_val_eq
    generalize hn : (if adler32.RUN_BYTES < Usize.ofNatCore rest.val.length _ then adler32.RUN_BYTES
      else Usize.ofNatCore rest.val.length _) = n
    have hn1 : n.val = min rest.length 5552 := by
      rw [← hn]; split <;> simp [Slice.length] at * <;> omega
    step*
    all_goals try subst r_post
    all_goals try simp only [core.result.Result.unwrap_or_ok, hfrom] at *
    all_goals (
      have hrl : (nats run.val).length = run.length := by simp [nats, Slice.length]
      have hb : ∀ x ∈ nats run.val, x ≤ 255 := by
        intro x hx; simp only [nats, List.mem_map] at hx; obtain ⟨b, _, rfl⟩ := hx; scalar_tac
      have htot := sum_le _ hb
      have hil := isumFrom_le 0 (nats run.val)
      rw [hrl] at htot hil
      simp only [Nat.zero_add] at hil
      have hr5 : run.length ≤ 5552 := by scalar_tac
      have hx : x.val = run.length := by rw [r_post1]; simp [Slice.length])
    all_goals try (
      have hxi : x.val * i4.val ≤ 5552 * (65536 + 255 * 5552) := Nat.mul_le_mul (by omega) (by omega)
      have hxs : run.length * (nats run.val).sum ≤ x.val * i4.val := by
        rw [hx]; exact Nat.mul_le_mul_left _ (by omega)
      scalar_tac)
    simp only [Steps]
    have hn0 : 1 ≤ n.val := by
      have : 0 < rest.length := by simp only [Slice.length]; omega
      omega
    have hsplit : nats rest.val = nats run.val ++ nats after.val := by
      rw [run_post2, run_post3, ← List.map_append, List.take_append_drop]
    have hne : nats run.val ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
    have hfold := fold_run_any (nats run.val) hne lo.val hi.val
    rw [hrl] at hfold
    have hlow : low1.val = (lo.val + (nats run.val).sum) % 65521 := by
      rw [low1_post, i11_post, hM, total_post]
    have hhigh : high1.val = (hi.val + run.length * (lo.val + (nats run.val).sum) -
        isumFrom 0 (nats run.val)) % 65521 := by
      rw [high1_post, i8_post, i6_post, i5_post, i4_post, hM, hx, total_post, total_post1]
    refine ⟨⟨?_, ?_⟩, ?_, fun y hy => ?_⟩
    · rw [hlow]; have := Nat.mod_lt (lo.val + (nats run.val).sum) (by omega : 65521 > 0); omega
    · rw [hhigh]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
    · scalar_tac
    · rw [hy, hsplit, fold_append, hfold, ← hlow, ← hhigh]

/-- The portable Adler-32 from any check, over at least one byte. -/
theorem portable_any (check : Std.U32) (bytes : Slice Std.U8)
    (hne : bytes.val ≠ []) :
    adler32.portable check bytes ⦃ r =>
      r.val = pack ((nats bytes.val).foldl adlerStep (check.val % 65536, check.val / 65536)) ⦄ := by
  unfold adler32.portable
  have hfrom := core.convert.num.FromU64U32.from_val_eq
  have hM : (core.convert.num.FromU64U32.from adler32.MODULUS).val = 65521 := by
    rw [hfrom]; simp [adler32.MODULUS]
  simp only [lift, bind_ok]
  have hand : (check &&& 65535#u32).val = check.val % 65536 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod check.val 16
  step*
  have hi1 : i1.val = check.val / 65536 := by rw [i1_post, Nat.shiftRight_eq_div_pow]
  have hc32 : check.val < 2 ^ 32 := check.hBounds
  apply WP.spec_bind (portable_loop_any _ _ bytes (by rw [hfrom, hand]; omega)
    (by rw [hfrom, hi1]; omega))
  rintro ⟨lo, hi⟩ hfold
  simp only [hfrom, hand, hi1] at hfold
  have hred := fold_reduced_any (nats bytes.val) (by simpa [nats] using hne)
    (check.val % 65536, check.val / 65536)
  rw [← hfold] at hred ⊢
  obtain ⟨hl, hh⟩ := hred
  simp only at hl hh ⊢
  step*
  have hor : (i4 ||| lo).val = hi.val * 65536 + lo.val := by
    have h : hi.val <<< 16 < U64.size := by
      rw [Nat.shiftLeft_eq]; simp [U64.size, U64.numBits]; omega
    rw [UScalar.val_or, i4_post, Nat.mod_eq_of_lt h,
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega : lo.val < 2 ^ 16), Nat.shiftLeft_eq]
  obtain ⟨x, hx, hxv⟩ := tryFrom_ok .U32 (i4 ||| lo) (by
    have h32 : UScalar.max .U32 = 4294967295 := by rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]
    rw [h32]; omega)
  simp only [U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from, hx, bind_ok, WP.spec_ok,
    core.result.Result.unwrap_or_ok, pack]
  rw [hxv, hor]

/-- The NEON kernel's loop from any two sums below `2^16`. -/
theorem blocks_loop_any (modulus low high : Std.U64) (rest : Slice Block32)
    (hM : modulus.val = 65521) (hl : low.val < 65536) (hh : high.val < 65536) :
    arch.aarch64.adler32_blocks_loop modulus low high rest ⦃ r =>
      (r.1.val, r.2.val) = (flatN rest.val).foldl adlerStep (low.val, high.val) ⦄ := by
  unfold arch.aarch64.adler32_blocks_loop
  refine loop_run _ (fun x : BlocksState => x.2.2.length)
    (fun x : BlocksState => x.1.val < 65536 ∧ x.2.1.val < 65536)
    (fun (x : BlocksState) (r : Std.U64 × Std.U64) =>
      (r.1.val, r.2.val) = (flatN x.2.2.val).foldl adlerStep (x.1.val, x.2.1.val))
    ?_ (low, high, rest) ⟨hl, hh⟩
  rintro ⟨lo, hi, rest⟩ ⟨hl, hh⟩
  dsimp only at hl hh ⊢
  unfold arch.aarch64.adler32_blocks_loop.body
  have hfrom := core.convert.num.FromU64U32.from_val_eq
  simp only [core.slice.Slice.is_empty, lift, Slice.len, core.cmp.impls.OrdUsize.min, bind_ok,
    run_blocks_ok]
  by_cases he : rest.val.length = 0
  · have : rest.val = [] := List.eq_nil_of_length_eq_zero he
    simp [Steps, this, flatN, nats]
  · simp only [he, decide_false, Bool.false_eq_true, ite_false]
    generalize hn : (if 173#usize < Usize.ofNatCore rest.val.length _ then 173#usize
      else Usize.ofNatCore rest.val.length _) = n
    have hn1 : n.val = min rest.length 173 := by
      rw [← hn]; split <;> simp [Slice.length] at * <;> omega
    step*
    have hr5 : run.length ≤ 173 := by rw [run_post, hn1]; omega
    step with blocks_run_spec run hr5 as ⟨total, weighted, ht, hw⟩
    have hBB : arch.aarch64.BLOCK_BYTES.val = 32 := by simp [arch.aarch64.BLOCK_BYTES]
    have hrl : (flatN run.val).length = 32 * run.length := flatN_length _
    have hb : ∀ x ∈ flatN run.val, x ≤ 255 := by
      intro x hx; simp only [flatN, nats, List.mem_map] at hx
      obtain ⟨b, _, rfl⟩ := hx; scalar_tac
    have htot := sum_le _ hb
    have hil := isumFrom_le 0 (flatN run.val)
    rw [hrl] at htot hil hw
    simp only [Nat.zero_add] at hil
    have hrn : (Usize.ofNatCore run.val.length (by scalar_tac)).val = run.length := by
      simp [Slice.length]
    step*
    all_goals try subst r_post
    all_goals try simp only [core.result.Result.unwrap_or_ok] at *
    all_goals try (
      have hx : x.val = 32 * run.length := by rw [r_post1, i4_post, hBB, hrn]
      have hxl : x.val * lo.val ≤ 5536 * 65536 := Nat.mul_le_mul (by omega) (by omega)
      have hLS : 32 * run.length * (flatN run.val).sum ≤ 5536 * (255 * 5536) :=
        Nat.mul_le_mul (by omega) (by omega))
    all_goals try scalar_tac
    simp only [Steps]
    have hn0 : 1 ≤ n.val := by
      have : 0 < rest.length := by simp only [Slice.length]; omega
      omega
    have hsplit : flatN rest.val = flatN run.val ++ flatN after.val := by
      rw [run_post2, run_post3, ← flatN_append, List.take_append_drop]
    have hne : flatN run.val ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
    have hfold := fold_run_any (flatN run.val) hne lo.val hi.val
    rw [hrl] at hfold
    have hlow : low1.val = (lo.val + (flatN run.val).sum) % 65521 := by
      rw [low1_post, i10_post, hM, hfrom, ht]
    have hhigh : high1.val = (hi.val + 32 * run.length * (lo.val + (flatN run.val).sum) -
        isumFrom 0 (flatN run.val)) % 65521 := by
      rw [high1_post, i8_post, i6_post, i5_post, hM, hx, hfrom, hw, Nat.mul_add]
      congr 1
      generalize 32 * run.length * lo.val = P at *
      generalize 32 * run.length * (flatN run.val).sum = Q at *
      omega
    refine ⟨⟨?_, ?_⟩, ?_, fun y hy => ?_⟩
    · rw [hlow]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
    · rw [hhigh]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
    · simp only [Slice.length] at run_post1 ⊢; omega
    · rw [hy, hsplit, fold_append, hfold, ← hlow, ← hhigh]

/-- The NEON kernel's blocks from any check. -/
theorem blocks_any (check : Std.U32) (blocks : Slice Block32) :
    arch.aarch64.adler32_blocks check blocks ⦃ r =>
      r.val = pack ((flatN blocks.val).foldl adlerStep
        (check.val % 65536, check.val / 65536)) ⦄ := by
  unfold arch.aarch64.adler32_blocks
  have hfrom := core.convert.num.FromU64U32.from_val_eq
  have hM : (core.convert.num.FromU64U32.from adler32.MODULUS).val = 65521 := by
    rw [hfrom]; simp [adler32.MODULUS]
  simp only [lift, bind_ok]
  have hand : (check &&& 65535#u32).val = check.val % 65536 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod check.val 16
  step*
  have hi1 : i1.val = check.val / 65536 := by rw [i1_post, Nat.shiftRight_eq_div_pow]
  have hc32 : check.val < 2 ^ 32 := check.hBounds
  apply WP.spec_bind (blocks_loop_any _ _ _ blocks hM (by rw [hfrom, hand]; omega)
    (by rw [hfrom, hi1]; omega))
  rintro ⟨lo, hi⟩ hfold
  simp only [hfrom, hand, hi1] at hfold
  have hred := fold_lt (flatN blocks.val) (check.val % 65536, check.val / 65536)
    (by simp only; omega) (by simp only; omega)
  rw [← hfold] at hred ⊢
  obtain ⟨hl, hh⟩ := hred
  simp only at hl hh ⊢
  step*
  have hor : (i2 ||| lo).val = hi.val * 65536 + lo.val := by
    have h : hi.val <<< 16 < U64.size := by
      rw [Nat.shiftLeft_eq]; simp [U64.size, U64.numBits]; omega
    rw [UScalar.val_or, i2_post, Nat.mod_eq_of_lt h,
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega : lo.val < 2 ^ 16), Nat.shiftLeft_eq]
  obtain ⟨x, hx, hxv⟩ := tryFrom_ok .U32 (i2 ||| lo) (by
    have h32 : UScalar.max .U32 = 4294967295 := by rw [UScalar.max_UScalarTy_U32_eq, U32.max_eq]
    rw [h32]; omega)
  simp only [U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from, hx, bind_ok, WP.spec_ok,
    core.result.Result.unwrap_or_ok, pack]
  rw [hxv, hor]

/-- The NEON kernel from any check: it consumes the whole 32-byte blocks and returns RFC 1950's
sums after them, from the check's two halves. -/
theorem adler32_kernel_any (check : Std.U32) (bytes : Slice Std.U8) :
    arch.aarch64.adler32_kernel check bytes ⦃ r =>
      r.1.val = bytes.length / 32 * 32 ∧
        r.2.val = pack ((nats (bytes.val.take r.1.val)).foldl adlerStep
          (check.val % 65536, check.val / 65536)) ⦄ := by
  unfold arch.aarch64.adler32_kernel
  have h32 : 0 < (32#usize : Std.Usize).val := by simp
  simp only [core.slice.Slice.as_chunks, dite_eq_left h32, bind_ok]
  apply WP.spec_bind (blocks_any check _)
  intro c hc
  have hlen : (chunksOf 32#usize h32 bytes.val).length = bytes.length / 32 := by
    rw [chunksOf_length]; simp [Slice.length]
  have hBB : arch.aarch64.BLOCK_BYTES.val = 32 := by simp [arch.aarch64.BLOCK_BYTES]
  step*
  have hi1 : i1.val = bytes.length / 32 * 32 := by
    rw [i1_post, hBB]; simp only [Slice.len_val]
    simp only [Slice.length, Slice.from_val, hlen]
  refine ⟨hi1, ?_⟩
  rw [hc, hi1]
  simp only [Slice.from_val, flatN]
  rw [chunksOf_flatten32]

/-- The host's `adler32`, its NEON kernel and then the portable code, is the portable code alone,
from every check. -/
theorem adler32_eq_portable : @adler32.adler32 = @adler32.portable := by
  funext check bytes
  unfold adler32.adler32 arch.adler32 arch.aarch64.adler32
  obtain ⟨⟨n, c⟩, hk, hn, hc⟩ := ok_of_spec (adler32_kernel_any check bytes)
  simp only at hn hc
  rw [hk, bind_ok]
  simp only [uncurry]
  have hd : n ≤ Usize.ofNatCore bytes.val.length (by scalar_tac) := by
    have := Nat.div_mul_le_self bytes.length 32; scalar_tac
  simp only [Slice.len, hd, massert, if_true, bind_ok, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  have hle : n.val ≤ bytes.length := by
    rw [hn]; exact Nat.div_mul_le_self _ _
  simp only [hle, ↓reduceIte, bind_ok, core.option.Option.unwrap_or_default]
  by_cases h0 : n.val = 0
  · have hcc : c = check := by
      apply UScalar.eq_of_val_eq
      rw [hc, h0, List.take_zero]
      simp only [nats, List.map_nil, List.foldl_nil, pack]
      omega
    have hdrop : bytes.drop n = bytes := by
      apply Slice.ext
      simp [Slice.drop, h0]
    rw [hcc, hdrop]
  · have hne : bytes.val ≠ [] := by
      intro h; simp [Slice.length, h] at hn; omega
    have htk : nats (bytes.val.take n.val) ≠ [] := by
      intro h; simp only [nats, List.map_eq_nil_iff, List.take_eq_nil_iff] at h
      rcases h with h | h
      · exact h0 h
      · exact hne h
    obtain ⟨hr1, hr2⟩ := fold_reduced_any _ htk (check.val % 65536, check.val / 65536)
    have hup : unpack c.val = List.foldl adlerStep (check.val % 65536, check.val / 65536)
        (nats (bytes.val.take n.val)) := by
      rw [hc, unpack_pack _ (by omega)]
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (portable_spec c (bytes.drop n)
      (by have := congrArg Prod.fst hup; simp only [unpack] at this; omega)
      (by have := congrArg Prod.snd hup; simp only [unpack] at this; omega))
    obtain ⟨y, hy, hyv⟩ := ok_of_spec (portable_any check bytes hne)
    rw [hx, hy]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [hxv, hyv]
    have hu : (c.val % 65536, c.val / 65536) = unpack c.val := rfl
    rw [hu, hup, ← fold_append, ← nats_append]
    congr 3
    simp [Slice.drop, Slice.from_val]

end inflate_decoder
