/-
The first checks of `Huffman::of` (src/lib.rs) on the Huffman weights, proved on the extracted code:
`too_long` finds a weight above 11, and the sum loop adds up each weight's share of the table,
2^(weight - 1), or nothing for a weight of 0.
-/
module
public import ZstdDecoder.Proofs.Basic
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow

namespace zstd_decoder

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The values of the first `n` weights. -/
def firstWeights (weights : Std.Array Std.U8 256#usize) (n : Nat) : List Nat :=
  (weights.val.take n).map (·.val)

/-- A weight's share of the table: 2^(w - 1), and nothing for 0. -/
def share (w : Nat) : Nat := if w = 0 then 0 else 2 ^ (w - 1)

theorem firstWeights_succ (weights : Std.Array Std.U8 256#usize) (n : Nat) (h : n < 256) :
    firstWeights weights (n + 1) = firstWeights weights n ++ [(weights.val[n]'(by simp; omega)).val]
    := by
  unfold firstWeights
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]

/-- Widening a byte keeps its value. -/
@[simp] theorem fromU32U8_val (x : Std.U8) : (core.convert.num.FromU32U8.from x).val = x.val := by
  simp only [core.convert.num.FromU32U8.from, UScalar.val, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le x.bv.isLt (by decide))

@[simp] theorem fromUsizeU8_val (x : Std.U8) : (core.convert.num.FromUsizeU8.from x).val = x.val
    := by
  simp only [core.convert.num.FromUsizeU8.from, UScalar.val, BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  have := x.bv.isLt
  have : (2 : Nat) ^ 8 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) (by
    simp only [UScalarTy.Usize_numBits_eq]; rcases System.Platform.numBits_eq with h | h <;> omega)
  omega

@[simp] theorem fromU16U8_val (x : Std.U8) : (core.convert.num.FromU16U8.from x).val = x.val := by
  simp only [core.convert.num.FromU16U8.from, UScalar.val, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le x.bv.isLt (by decide))

@[simp] theorem fromUsizeU16_val (x : Std.U16) :
    (core.convert.num.FromUsizeU16.from x).val = x.val := by
  simp only [core.convert.num.FromUsizeU16.from, UScalar.val, BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  have := x.bv.isLt
  have : (2 : Nat) ^ 16 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) (by
    simp only [UScalarTy.Usize_numBits_eq]; rcases System.Platform.numBits_eq with h | h <;> omega)
  omega

/-- A machine word holds at least 32 bits. -/
theorem usize_ge32 : (2 : Nat) ^ 32 ≤ Usize.size := by
  simp only [Usize.size, Usize.numBits, UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem usize_bits_ge32 : (2 : Nat) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
  Nat.pow_le_pow_right (by norm_num) (by
    simp only [UScalarTy.Usize_numBits_eq]; rcases System.Platform.numBits_eq with h | h <;> omega)

theorem u8_max_val : UScalar.max .U8 = 255 := by simp [UScalar.max, U8.max, U8.numBits]

/-- `u8::try_from(usize)` as a value. -/
theorem u8_try_from_usize (x : Std.Usize) :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x =
      ok (if x.val ≤ 255 then .Ok (UScalar.cast .U8 x) else .Err ()) := by
  simp only [U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar,
    u8_max_val]
  by_cases h : x.val ≤ 255 <;> simp [h]

theorem u16_max_val : UScalar.max .U16 = 65535 := by simp [UScalar.max, U16.max, U16.numBits]

/-- `u16::try_from(u32)` as a value. -/
theorem u16_try_from_u32 (x : Std.U32) :
    U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from x =
      ok (if x.val ≤ 65535 then .Ok (UScalar.cast .U16 x) else .Err ()) := by
  simp only [U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from, core.num.tryFromUScalar,
    u16_max_val]
  by_cases h : x.val ≤ 65535 <;> simp [h]

/-- `u16::try_from(usize)` as a value. -/
theorem u16_try_from_usize (x : Std.Usize) :
    U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x =
      ok (if x.val ≤ 65535 then .Ok (UScalar.cast .U16 x) else .Err ()) := by
  simp only [U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar,
    u16_max_val]
  by_cases h : x.val ≤ 65535 <;> simp [h]

/-- `u8::try_from(x).unwrap_or(u8::MAX)` is `x` capped at 255. -/
theorem u8_saturate (x : Std.Usize) :
    (core.result.Result.unwrap_or (if x.val ≤ 255 then .Ok (UScalar.cast .U8 x) else .Err ())
      core.num.U8.MAX).val = min x.val 255 := by
  by_cases h : x.val ≤ 255
  · simp only [h, ite_true, core.result.Result.unwrap_or, UScalar.cast_val_eq, UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [h, ite_false, core.result.Result.unwrap_or]
    have : core.num.U8.MAX.val = 255 := rfl
    rw [this]; omega

/-- The first `n` weights are among the first `m`, for `n ≤ m`. -/
theorem firstWeights_mono (weights : Std.Array Std.U8 256#usize) {n m : Nat} (h : n ≤ m) :
    ∀ w ∈ firstWeights weights n, w ∈ firstWeights weights m := by
  intro w hw
  simp only [firstWeights, List.mem_map] at hw ⊢
  obtain ⟨a, ha, rfl⟩ := hw
  refine ⟨a, ?_, rfl⟩
  have : weights.val.take n = (weights.val.take m).take n := by rw [List.take_take, Nat.min_eq_left h]
  rw [this] at ha
  exact List.mem_of_mem_take ha

/-- The weight at `i < n` is among the first `n`. -/
theorem mem_firstWeights (weights : Std.Array Std.U8 256#usize) {i n : Nat} (h : i < n)
    (h256 : i < 256) : (weights.val[i]'(by simp; omega)).val ∈ firstWeights weights n := by
  simp only [firstWeights, List.mem_map]
  exact ⟨_, List.mem_take_iff_getElem.mpr ⟨i, by simp; omega, rfl⟩, rfl⟩

theorem firstWeights_length (weights : Std.Array Std.U8 256#usize) (n : Nat) (h : n ≤ 256) :
    (firstWeights weights n).length = n := by
  simp [firstWeights]; omega

/-- `too_long` is whether a weight of the first `count` is above 11. -/
theorem too_long_spec (weights : Std.Array Std.U8 256#usize) (count : Std.Usize)
    (hc : count.val ≤ 256) :
    too_long weights count ⦃ b => b = decide (∃ w ∈ firstWeights weights count.val, 11 < w) ⦄ := by
  unfold too_long too_long_loop
  refine loop_run _ (fun i : Std.Usize => count.val - i.val)
    (fun i : Std.Usize => i.val ≤ count.val ∧ ∀ w ∈ firstWeights weights i.val, w ≤ 11)
    (fun _ b => b = decide (∃ w ∈ firstWeights weights count.val, 11 < w)) ?_ _
    ⟨by simp, by simp [firstWeights]⟩
  rintro i ⟨hi, hall⟩
  unfold too_long_loop.body
  have hb : HUFFMAN_BITS.val = 11 := by unfold HUFFMAN_BITS; rfl
  split
  · rename_i hlt
    have hi256 : i.val < 256 := by scalar_tac
    step*
    simp only [lift, bind_ok]
    have hv : (core.convert.num.FromU32U8.from i1).val = (weights.val[i.val]'(by simp; omega)).val
        := by rw [fromU32U8_val, i1_post]
    split
    · rename_i hgt
      simp only [Steps, WP.spec_ok]
      symm
      rw [decide_eq_true_eq]
      refine ⟨_, mem_firstWeights weights (by scalar_tac) hi256, ?_⟩
      have : (core.convert.num.FromU32U8.from i1).val > HUFFMAN_BITS.val := hgt
      omega
    · rename_i hle
      step*
      simp only [Steps]
      refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac, fun _ h => h⟩
      rw [i3_post, firstWeights_succ weights i.val hi256]
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact hall w hw
      · simp only [List.mem_singleton] at hw
        have : ¬ (core.convert.num.FromU32U8.from i1).val > HUFFMAN_BITS.val := hle
        omega
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    have : i.val = count.val := by scalar_tac
    rw [this] at hall
    symm
    simp only [decide_eq_false_iff_not, not_exists, not_and, not_lt]
    exact hall

/-- The sum loop of `Huffman::of`, for weights of at most 11, adds up their shares. -/
theorem sum_spec (weights : Std.Array Std.U8 256#usize) (count : Std.Usize)
    (hc : count.val ≤ 256) (hw : ∀ w ∈ firstWeights weights count.val, w ≤ 11) :
    Huffman.of_loop weights count 0#u32 0#usize ⦃ (sum : Std.U32) =>
      sum.val = ((firstWeights weights count.val).map share).sum ⦄ := by
  unfold Huffman.of_loop
  refine loop_run _ (fun x : Std.U32 × Std.Usize => count.val - x.2.val)
    (fun x : Std.U32 × Std.Usize => x.2.val ≤ count.val ∧
      x.1.val = ((firstWeights weights x.2.val).map share).sum)
    (fun _ (sum : Std.U32) => sum.val = ((firstWeights weights count.val).map share).sum) ?_ _
    ⟨by simp, by simp [firstWeights]⟩
  rintro ⟨sum, i⟩ ⟨hi, hs⟩
  dsimp only at hi hs ⊢
  unfold Huffman.of_loop.body
  split
  · rename_i hlt
    have hi256 : i.val < 256 := by scalar_tac
    have hwi : (weights.val[i.val]'(by simp; omega)).val ≤ 11 :=
      hw _ (mem_firstWeights weights (by scalar_tac) hi256)
    have hshare : ∀ w, w ≤ 11 → share w ≤ 1024 := by
      intro w hw'
      simp only [share]
      split
      · omega
      · exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : w - 1 ≤ 10)) (by norm_num)
    have hsl : ((firstWeights weights i.val).map share).sum ≤ i.val * 1024 := by
      have : ∀ x ∈ (firstWeights weights i.val).map share, x ≤ 1024 := by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨w, hw', rfl⟩ := hx
        exact hshare w (hw w (firstWeights_mono weights (by scalar_tac) w hw'))
      have := List.sum_le_length_nsmul _ 1024 this
      simp only [List.length_map, firstWeights_length weights i.val (by omega),
        smul_eq_mul] at this
      omega
    have hi1 : ∀ i1 : Std.U8, i1 = weights.val[i.val]'(by simp; omega) → i1.val ≤ 11 := by
      rintro _ rfl; exact hwi
    step*
    simp only [Steps]
    have h11 := hi1 i1 (by rw [i1_post])
    have hsh : i3.val = share i1.val := by
      rw [i3_post, i2_post, U32.size]
      generalize i1.val = w at h11 ⊢
      have : U32.numBits = 32 := by simp [U32.numBits]
      rw [this]
      revert w
      decide
    refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac, fun _ h => h⟩
    rw [sum1_post, hs, hsh, i4_post, firstWeights_succ weights i.val hi256, List.map_append,
      List.sum_append, i1_post]
    simp
  · rename_i hge
    simp only [Steps, WP.spec_ok]
    have : i.val = count.val := by scalar_tac
    rw [hs, this]

end zstd_decoder
