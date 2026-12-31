import AnonRpcNox.Proofs.Sphinx
open Aeneas Aeneas.Std Result ControlFlow

/-!
The Solidity ABI words the registry returns. A word is 32 octets; an integer word holds the
value big-endian in its last eight octets with zeros before them; a string head holds the offset
of its tail, which is a length word, the octets, then zeros up to a whole word.
-/

namespace AnonRpcNox.Abi
open anon_rpc_nox Claim

/-- The 24 leading zero octets of a word that holds a `u64`. -/
def zeros : List Std.U8 := List.replicate 24 0#u8

/-- The ABI word that holds `v`. -/
def u64Word (v : Std.U64) : List Std.U8 := zeros ++ be v

theorem word_val : abi.WORD = 32#usize := by unfold abi.WORD; rfl
theorem string_max_val : abi.STRING_MAX = 1024#usize := by unfold abi.STRING_MAX; rfl

theorem isize_room : Std.Isize.max + 4096 ≤ Std.Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp_all [Std.Isize.max, Std.Usize.max, Isize.numBits, Usize.numBits]

theorem from_be_u64 (a : Std.Array Std.U8 8#usize) (v : Std.U64) (h : a.val = be v) :
    core.num.U64.from_be_bytes a = v := by
  rw [UScalar.eq_equiv_bv_eq]
  simp only [core.num.U64.from_be_bytes, BitVec.fromBEBytes]
  rw [BitVec.cast_cast]
  exact Bincode.cast_from_le (by simp) _ _ (by
    rw [h]; simp [be, BitVec.toBEBytes, List.map_reverse, Function.comp_def, U8.bv]) (by simp)

theorem be_len_u64 (x : Std.U64) : (be x).length = 8 := by simp [be]

/-- Reading a word at `at` gives the 32 octets there, and refuses a word that runs past the
data. -/
theorem word_spec (data : Slice Std.U8) («at» : Std.Usize) :
    abi.word data «at» ⦃ r =>
      (∀ w, r = .Ok w → «at».val + 32 ≤ data.length ∧ w.val = data.val.slice «at».val («at».val + 32)) ∧
      (data.length < «at».val + 32 → r = .Err .Short) ⦄ := by
  unfold abi.word
  rw [word_val]
  simp only [lift, bind_ok]
  have hdl : data.length ≤ Std.Usize.max := by scalar_tac
  have hc := Usize.checked_add_bv_spec «at» 32#usize
  rcases hs : Usize.checked_add «at» 32#usize with _ | e <;> rw [hs] at hc
  · simp only [core.option.Option.ok_or, bind_ok, Basic.branch_err,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, WP.spec_ok]
    simp
  · obtain ⟨-, he, -⟩ := hc
    have he' : e.val = «at».val + 32 := by simpa using he
    simp only [core.option.Option.ok_or, bind_ok, Basic.branch_ok, Basic.get_range]
    by_cases hl : «at».val + 32 ≤ data.length
    · have hcond : «at».val ≤ e.val ∧ e.val ≤ data.length := by omega
      simp only [hcond, and_self, _root_.dite_true, bind_ok, Basic.branch_ok,
        core.array.TryFromSharedArraySlice.try_from]
      have hlen : (Slice.from (data.val.slice «at».val e.val) (by scalar_tac)).len = 32#usize := by
        apply UScalar.eq_of_val_eq
        simp only [Slice.len_val]
        have hl' := hl
        simp only [Slice.length] at hl'
        simp [Slice.length, List.slice, he']; omega
      simp only [hlen, _root_.dite_true, core.result.Result.map_err, bind_ok, WP.spec_ok]
      refine ⟨?_, fun h => absurd h (by omega)⟩
      intro w hw
      simp only [core.result.Result.Ok.injEq] at hw
      subst hw
      exact ⟨hl, by simp [he']⟩
    · have hcond : ¬(«at».val ≤ e.val ∧ e.val ≤ data.length) := by omega
      simp only [hcond, _root_.dite_false, core.option.Option.ok_or, bind_ok, Basic.branch_err,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, WP.spec_ok]
      simp

theorem array_index_to {N : Std.Usize} (a : Std.Array Std.U8 N) (k : Std.Usize) (h : k.val ≤ N.val) :
    core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
      { «end» := k } ⦃ s => s.val = a.val.take k.val ⦄ := by
  unfold core.array.Array.index
  simp only [core.ops.index.IndexSlice, Slice.index_SliceIndexRangeToUsizeSliceInst]
  have hl : k.val ≤ a.to_slice.length := by simp [Std.Array.to_slice, Slice.length, a.property, h]
  apply WP.spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _ hl)
  rintro s ⟨h1, -⟩
  rw [h1]; simp [Std.Array.to_slice, List.slice]

theorem array_index_from {N : Std.Usize} (a : Std.Array Std.U8 N) (k : Std.Usize) (h : k.val ≤ N.val) :
    core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a
      { start := k } ⦃ s => s.val = a.val.drop k.val ⦄ := by
  unfold core.array.Array.index
  simp only [core.ops.index.IndexSlice, Slice.index_SliceIndexRangeFromUsizeSliceInst]
  have hl : k.val ≤ a.to_slice.length := by simp [Std.Array.to_slice, Slice.length, a.property, h]
  apply WP.spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ _ hl)
  rintro s ⟨h1, -⟩
  rw [h1]; simp [Std.Array.to_slice]

/-- A `u64` word: the value is the big-endian last eight octets, and a word with a nonzero
octet before them is refused. -/
theorem word_u64_spec (w : Std.Array Std.U8 32#usize) :
    abi.word_u64 w ⦃ r =>
      (∀ v, r = .Ok v → (∀ x ∈ w.val.take 24, x = 0#u8) ∧ ∀ u, w.val.drop 24 = be u → v = u) ∧
      ((∀ x ∈ w.val.take 24, x = 0#u8) → ∃ v, r = .Ok v) ⦄ := by
  unfold abi.word_u64
  rw [word_val]
  step
  step
  apply WP.spec_bind (Bincode.all_zero_spec s)
  intro b hb
  have hi : i.val = 24 := by scalar_tac
  have hs : s.val = w.val.take 24 := by rw [s_post, hi]; simp [Std.Array.to_slice, List.slice]
  rw [hs] at hb
  split
  · rename_i hbt
    step*
    have hi1 : i1 = core.num.U64.from_be_bytes (to_slice_mut_back s3) := by
      rw [UScalar.eq_equiv_bv_eq]; exact i1_post
    refine ⟨?_, fun _ => ⟨_, rfl⟩⟩
    intro v hv
    simp only [core.result.Result.Ok.injEq] at hv
    refine ⟨hb.mp hbt, fun u hu => ?_⟩
    rw [← hv, hi1]
    apply from_be_u64
    simp [to_slice_mut_back_post, Std.Array.from_slice, s3_post, s2_post, hi, hu,
      Std.Array.to_slice, be_len_u64]
  · simp only [WP.spec_ok]
    refine ⟨by simp, fun h => ?_⟩
    exact absurd (hb.mpr h) (by simpa using ‹¬b = true›)

theorem map_err_ok {T E F O : Type} (fn : core.ops.function.FnOnce O E F)
    (x : core.result.Result T E) (o : O) (h : ∀ e, ∃ v, fn.call_once o e = ok v) :
    core.result.Result.map_err fn x o ⦃ r => ∀ v, r = .Ok v → x = .Ok v ⦄ := by
  cases x with
  | Ok v => simp [core.result.Result.map_err]
  | Err e =>
    obtain ⟨v, hv⟩ := h e
    simp [core.result.Result.map_err, hv]

theorem try_from_u64_val (x : Std.U64) :
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x ⦃ r =>
      ∀ k, r = .Ok k → k.val = x.val ⦄ := by
  simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar]
  split
  · simp only [WP.spec_ok, core.result.Result.Ok.injEq]
    rintro k rfl
    simp only [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    rename_i h
    have := Basic.usize_max_le
    simp [UScalar.max] at h
    rcases System.Platform.numBits_eq with hb | hb <;> simp_all [UScalarTy.numBits] <;> omega
  · simp

theorem from_utf8_spec (s : Slice Std.U8) :
    core.str.converts.from_utf8 s ⦃ r => ∀ t, r = .Ok t → t = s ∧ (octets s).IsValidUTF8 ⦄ := by
  unfold core.str.converts.from_utf8
  split
  · simp only [WP.spec_ok]
    intro t ht
    injection ht with ht
    exact ⟨ht.symm, ‹_›⟩
  · simp

theorem string_from_total (s : Slice Std.U8) (h : (octets s).IsValidUTF8) :
    alloc.string.String.Insts.CoreConvertFromShared0Str.from s ⦃ _ => True ⦄ := by
  simp [alloc.string.String.Insts.CoreConvertFromShared0Str.from, h]

theorem u64Word_take (o : Std.U64) : ∀ x ∈ (u64Word o).take 24, x = 0#u8 := by
  simp [u64Word, zeros]

theorem u64Word_drop (o : Std.U64) : (u64Word o).drop 24 = be o := by
  simp [u64Word, zeros]

theorem get_range_val (s : Slice Std.U8) (a b : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
      { start := a, «end» := b } ⦃ o => ∀ x, o = some x →
        a.val ≤ b.val ∧ b.val ≤ s.length ∧ x.val = s.val.slice a.val b.val ⦄ := by
  rw [Basic.get_range]
  split
  · simp only [WP.spec_ok, Option.some.injEq]
    rintro x rfl
    rename_i h
    exact ⟨h.1, h.2, by simp⟩
  · simp

theorem ok_or_some {T E : Type} (x : Option T) (e : E) :
    core.option.Option.ok_or x e ⦃ r => ∀ v, r = .Ok v → x = some v ⦄ := by
  cases x <;> simp [core.option.Option.ok_or]

theorem branch_val {T E : Type} (r : core.result.Result T E) :
    core.result.Result.Insts.CoreOpsTry.branch r ⦃ cf => ∀ v, cf = .Continue v → r = .Ok v ⦄ := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch]

attribute [local step] word_spec word_u64_spec get_range_val ok_or_some branch_val
  string_from_total map_err_ok try_from_u64_val from_utf8_spec
  Payload.all_zero_total

set_option maxHeartbeats 1000000 in
/-- A string tail is read only from inside the data: when decoding succeeds, the offset in
the head is word-aligned and its length word lies in the data, and the length is at most
`STRING_MAX` with its padded octets inside the data too. Any other offset or length is
refused. Rust slices hold at most `isize::MAX` octets. -/
theorem dynamic_string_spec (data : Slice Std.U8) (head : Std.Array Std.U8 32#usize)
    (hd : data.length ≤ Std.Isize.max) :
    abi.dynamic_string data head ⦃ r => ∀ s, r = .Ok s → ∀ o, head.val = u64Word o →
      o.val % 32 = 0 ∧ o.val + 32 ≤ data.length ∧
      ∀ l, data.val.slice o.val (o.val + 32) = u64Word l →
        l.val ≤ 1024 ∧ o.val + 32 + (l.val + 31) / 32 * 32 ≤ data.length ⦄ := by
  have hroom := isize_room
  unfold abi.dynamic_string
  rw [word_val, string_max_val]
  step*
  all_goals (simp_all [Nat.ceilDiv_eq_add_pred_div] <;> try scalar_tac)
  all_goals (
    apply WP.spec_bind (string_from_total _ (by simp_all))
    intro _ _
    simp only [WP.spec_ok]
    intro _ _ o ho
    have hd24 : head.val.drop 24 = be o := by rw [ho, u64Word_drop]
    obtain ⟨-, hvo⟩ := ‹(∀ x ∈ List.take 24 head.val, x = 0#u8) ∧ _›
    have hvo' := hvo o hd24
    subst hvo'
    refine ⟨by assumption, by simp_all, fun l hl => ?_⟩
    obtain ⟨-, hvl⟩ := ‹(∀ x ∈ List.take 24 (List.slice _ _ data.val), x = 0#u8) ∧ _›
    have hvl' := hvl l (by rw [hl, u64Word_drop])
    subst hvl'
    simp_all)

theorem word_small_total (w : Std.Array Std.U8 32#usize) (m : Std.U64) :
    abi.word_small w m ⦃ _ => True ⦄ := by
  unfold abi.word_small
  step*
  all_goals simp_all

theorem try_u8_total (x : Std.U64) :
    U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from x ⦃ _ => True ⦄ := by
  simp only [U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar]
  split <;> simp

attribute [local step] word_small_total try_u8_total dynamic_string_spec

/-- Decoding a profile never panics, and a profile too short for its nine head words is
refused. -/
theorem decode_profile_spec (data : Slice Std.U8) (hd : data.length ≤ Std.Isize.max) :
    abi.decode_profile data ⦃ r => data.length < 288 → ∃ e, r = .Err e ⦄ := by
  unfold abi.decode_profile
  rw [word_val]
  step*
  all_goals (simp_all <;> try scalar_tac)
  all_goals done

/-- A `u64` return value is exactly one word: any other length is refused, and the value read
is the one the word holds. -/
theorem decode_u64_spec (data : Slice Std.U8) :
    abi.decode_u64 data ⦃ r => (data.length ≠ 32 → r = .Err .Length) ∧
      ∀ v, r = .Ok v → ∀ u, data.val = u64Word u → v = u ⦄ := by
  unfold abi.decode_u64
  rw [word_val]
  step*
  all_goals (simp_all <;> try scalar_tac)
  intro v hv u hu
  have ht : (u64Word u).take 32 = u64Word u :=
    List.take_of_length_le (by simp [u64Word, zeros, be_len_u64])
  simp_all [u64Word_drop]
  exact r_post.2 u rfl

/-- A `bytes32` return value is exactly one word, read back as it is. -/
theorem decode_bytes32_spec (data : Slice Std.U8) :
    abi.decode_bytes32 data ⦃ r => (data.length ≠ 32 → r = .Err .Length) ∧
      ∀ v, r = .Ok v → v.val = data.val ⦄ := by
  unfold abi.decode_bytes32
  rw [word_val]
  step*
  all_goals simp_all

/-- A `u8` return value is exactly one word; any other length is refused. -/
theorem decode_u8_spec (data : Slice Std.U8) :
    abi.decode_u8 data ⦃ r => data.length ≠ 32 → r = .Err .Length ⦄ := by
  unfold abi.decode_u8
  rw [word_val]
  step*

end AnonRpcNox.Abi