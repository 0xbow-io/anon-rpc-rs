/-
SP 800-185 on the extracted code (`src/sp800_185.rs`) against `Keccak.Sp800185Bytes`: the
encodings `left_encode` and `right_encode` of a `u128`, `encode_string` and `bytepad` as the sponge
absorbs them, and cSHAKE, KMAC and KMACXOF as the byte-level SP 800-185 functions.
-/
import KeccakKmac.Proofs.Sponge
import Keccak.Sp800185Bytes

open Aeneas Aeneas.Std Result
open Keccak.Lanes Keccak.SpongeBytes Keccak.Sp800185Bytes

namespace keccak_kmac.Sp800185

open Sponge keccak_kmac.Spec

/-! ## Scalars -/

theorem v16 : (16#usize : Usize).val = 16 := rfl

theorem u128_lt (x : U128) : x.val < 2 ^ 128 := x.bv.isLt

theorem shr_ok (x : U128) (s : Usize) (h : s.val < 128) :
    x >>> s = ok (⟨x.bv >>> s.val⟩ : U128) := by
  show UScalar.shiftRight_UScalar x s = _
  simp only [UScalar.shiftRight_UScalar, UScalar.shiftRight]
  rw [if_pos (by simpa using h)]
  rfl

theorem shr_val (x : U128) (s : Nat) : (⟨x.bv >>> s⟩ : U128).val = x.val >>> s :=
  BitVec.toNat_ushiftRight _ _

theorem bne128 (y : U128) : (y != 0#u128) = decide (y.val ≠ 0) := by
  by_cases h : y.val = 0
  · have : y = 0#u128 := UScalar.val_eq_imp _ _ (by rw [h]; rfl)
    subst this; rfl
  · have : y ≠ 0#u128 := fun e => h (by rw [e]; rfl)
    simp [this, h]

theorem shr_ne_zero (x s : Nat) : x >>> s ≠ 0 ↔ 2 ^ s ≤ x := by
  rw [Nat.shiftRight_eq_div_pow]
  constructor
  · intro h
    by_contra h'
    exact h (Nat.div_eq_of_lt (by omega))
  · intro h
    have := Nat.div_pos h (Nat.two_pow_pos s)
    omega

theorem b8_cast (n : Usize) : b8 (UScalar.cast .U8 n) = UInt8.ofNat n.val := by
  show UInt8.ofBitVec (n.bv.zeroExtend 8) = UInt8.ofBitVec (BitVec.ofNat 8 n.val)
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rfl

theorem get_set17 (a : Array U8 17#usize) (i : Usize) (x : U8) (j : Nat) (hj : j < 17) :
    (a.set i x).val[j]! = if i.val = j then x else a.val[j]! := by
  have hl : a.val.length = 17 := a.property
  rw [Array.set_val_eq, getElem!_pos _ j (by simp [hl]; omega)]
  by_cases e : i.val = j
  · subst e
    rw [List.getElem_set_self, if_pos rfl]
  · rw [List.getElem_set_ne e, if_neg e, ← getElem!_pos a.val j (by omega)]

theorem uadd_ex (x y : Usize) (h : x.val + y.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val :=
  ⟨_, uadd x y h, core_val _ h⟩

theorem umul_ex (x y : Usize) (h : x.val * y.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ z : Usize, x * y = ok z ∧ z.val = x.val * y.val :=
  ⟨_, umul x y h, core_val _ h⟩

theorem usub_ex (x y : Usize) (h : y.val ≤ x.val) :
    ∃ z : Usize, x - y = ok z ∧ z.val = x.val - y.val :=
  ⟨_, usub x y h, core_val _ _⟩

/-! ## The byte count -/

theorem byteLen_le_of_lt (x n : Nat) (h1 : 1 ≤ n) (h : x < 2 ^ (8 * n)) : byteLen x ≤ n := by
  rcases Nat.lt_or_ge n (byteLen x) with h2 | h2
  · have := pow_le_of_lt_byteLen x n h1 h2
    omega
  · exact h2

theorem lt_byteLen_of_le (x n : Nat) (h : 2 ^ (8 * n) ≤ x) : n < byteLen x := by
  have := lt_pow_byteLen x
  by_contra h'
  have : 2 ^ (8 * byteLen x) ≤ 2 ^ (8 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem bl_step (x : U128) (n : Usize) :
    sp800_185.byte_len_loop x n = (sp800_185.byte_len_loop.body x n >>= fun r =>
      match r with
      | ControlFlow.cont n' => sp800_185.byte_len_loop x n'
      | ControlFlow.done m => ok m) := by
  unfold sp800_185.byte_len_loop
  rw [loop]
  congr 1
  funext r
  rcases r with n' | m <;> rfl

theorem bl_spec (x : U128) : ∀ (k : Nat) (n : Usize), 16 - n.val = k → 1 ≤ n.val →
    n.val ≤ byteLen x.val →
    ∃ m, sp800_185.byte_len_loop x n = ok m ∧ m.val = byteLen x.val := by
  have hx := u128_lt x
  have h16 := byteLen_le_sixteen x.val hx
  intro k
  induction k with
  | zero =>
    intro n hk h1 h2
    rw [bl_step]
    simp only [sp800_185.byte_len_loop.body, sp800_185.VALUE_BYTES, ult, v16,
      show ¬ n.val < 16 by omega, ite_false, bind_tc_ok, bind_ok]
    exact ⟨n, rfl, by omega⟩
  | succ k ih =>
    intro n hk h1 h2
    have hn : n.val < 16 := by omega
    obtain ⟨s8, e8, v8'⟩ := umul_ex 8#usize n (by have := w_big; rw [v8]; omega)
    rw [v8] at v8'
    have hsh := shr_ok x s8 (by rw [v8']; omega)
    by_cases hp : 2 ^ (8 * n.val) ≤ x.val
    · have hne : x.val >>> (8 * n.val) ≠ 0 := (shr_ne_zero _ _).mpr hp
      obtain ⟨n1, e1, v1'⟩ := uadd_ex n 1#usize (by have := w_big; rw [v1]; omega)
      rw [v1] at v1'
      obtain ⟨m, hm, hmv⟩ := ih n1 (by omega) (by omega)
        (by have := lt_byteLen_of_le _ _ hp; omega)
      refine ⟨m, ?_, hmv⟩
      rw [bl_step]
      simp only [sp800_185.byte_len_loop.body, sp800_185.VALUE_BYTES, ult, v16, hn, ite_true,
        e8, bind_tc_ok, bind_ok, hsh, bne128, shr_val, v8', ne_eq, hne, not_false_eq_true,
        decide_true, e1, hm]
    · have hz : x.val >>> (8 * n.val) = 0 := by
        by_contra h; exact hp ((shr_ne_zero _ _).mp h)
      refine ⟨n, ?_, ?_⟩
      · rw [bl_step]
        simp only [sp800_185.byte_len_loop.body, sp800_185.VALUE_BYTES, ult, v16, hn, ite_true,
          e8, bind_tc_ok, bind_ok, hsh, bne128, shr_val, v8', hz, ne_eq, not_true_eq_false,
          decide_false, Bool.false_eq_true, ite_false]
      · have := byteLen_le_of_lt x.val n.val h1 (by omega)
        omega

theorem byte_len_spec (x : U128) :
    ∃ m, sp800_185.byte_len x = ok m ∧ m.val = byteLen x.val :=
  bl_spec x 15 1#usize rfl (by rw [v1]) (by rw [v1]; exact byteLen_pos _)

/-! ## The big-endian bytes -/

theorem be_byte (x : U128) (k : Nat) (hk : k < 16) :
    b8 (core.num.U128.to_be_bytes x).val[k]! = UInt8.ofNat (x.val >>> (8 * (15 - k))) := by
  have hv : (core.num.U128.to_be_bytes x).val =
      x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) := by
    unfold core.num.U128.to_be_bytes
    simp only [Array.from_val]
  have hlen : x.bv.toLEBytes.length = 16 := by simp
  have hbl : x.bv.toBEBytes.length = 16 := by simp [BitVec.toBEBytes]
  have hb : x.bv.toBEBytes[k]! = x.bv.toLEBytes[15 - k]! := by
    unfold BitVec.toBEBytes
    rw [getElem!_pos _ k (by simp; omega), List.getElem_reverse,
      getElem!_pos _ (15 - k) (by omega)]
    simp only [hlen]
  rw [hv, getElem!_pos _ k (by simp [hbl]; omega), List.getElem_map,
    ← getElem!_pos x.bv.toBEBytes k (by omega), hb]
  show UInt8.ofBitVec _ = UInt8.ofBitVec _
  congr 1
  rw [BitVec.eq_iff]
  intro i hi
  rw [BitVec.getElem!_toLEBytes _ _ _ hi, BitVec.getElem!_eq_testBit_toNat,
    BitVec.getElem!_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  simp only [hi, decide_true, Bool.true_and]
  rfl

/-! ## left_encode and right_encode -/

/-- An encoding holds the bytes `L` in its first `len` bytes. -/
def EncHas (e : sp800_185.Encoded) (L : List UInt8) : Prop :=
  e.len.val = L.length ∧ e.len.val ≤ 17 ∧ ∀ j, j < L.length → b8 e.bytes.val[j]! = L[j]!

theorem as_slice_spec (e : sp800_185.Encoded) (L : List UInt8) (h : EncHas e L) :
    ∃ s, sp800_185.Encoded.as_slice e = ok s ∧ s.val.map b8 = L := by
  obtain ⟨h1, h2, h3⟩ := h
  have hl : e.bytes.val.length = 17 := e.bytes.property
  unfold sp800_185.Encoded.as_slice core.array.Array.index
  simp only [core.ops.index.IndexSlice, Slice.index_SliceIndexRangeToUsizeSliceInst,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [if_pos (by simp only [Slice.length, Array.to_slice, Slice.from_val]; omega)]
  refine ⟨_, rfl, ?_⟩
  apply List.ext_getElem
  · simp only [List.length_map, Slice.from_val, Array.to_slice, List.slice, List.length_take,
      List.length_drop]
    omega
  · intro j hj1 hj2
    simp only [List.length_map, Slice.from_val, Array.to_slice, List.slice, List.length_take,
      List.length_drop] at hj1
    simp only [List.getElem_map, Slice.from_val, Array.to_slice, List.slice, List.getElem_take,
      List.getElem_drop, Nat.zero_add]
    rw [← getElem!_pos e.bytes.val j (by omega), h3 j hj2, getElem!_pos L j hj2]

theorem as_slice_take (e : sp800_185.Encoded) (s : Slice U8) (hl : e.len.val ≤ 17)
    (h : sp800_185.Encoded.as_slice e = ok s) : s.val = e.bytes.val.take s.val.length := by
  unfold sp800_185.Encoded.as_slice core.array.Array.index at h
  simp only [core.ops.index.IndexSlice, Slice.index_SliceIndexRangeToUsizeSliceInst,
    core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  have h17 : e.bytes.val.length = 17 := e.bytes.property
  rw [if_pos (by simp only [Slice.length, Array.to_slice, Slice.from_val]; omega), ok.injEq] at h
  subst h
  simp only [Slice.from_val, Array.to_slice, List.slice, List.drop_zero, Nat.sub_zero,
    List.length_take]
  exact List.take_eq_take_min

theorem shl_ok (x : U128) (s : Usize) (h : s.val < 128) :
    x <<< s = ok (⟨x.bv <<< s.val⟩ : U128) := by
  show UScalar.shiftLeft_UScalar x s = _
  simp only [UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
  rw [if_pos (by simpa using h)]
  rfl

/-- Byte `i` of `x` shifted to the top of its 16 bytes is byte `i` of `x` in `n` bytes. -/
theorem shl_byte (x : U128) (n i : Nat) (hn : n ≤ 16) (hi : i < n) :
    b8 (core.num.U128.to_be_bytes (⟨x.bv <<< (8 * (16 - n))⟩ : U128)).val[i]! =
      UInt8.ofNat (x.val >>> (8 * (n - 1 - i))) := by
  rw [be_byte _ _ (by omega)]
  show UInt8.ofBitVec (BitVec.ofNat 8 _) = UInt8.ofBitVec (BitVec.ofNat 8 _)
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hb : b < 8
  · simp only [hb, decide_true, Bool.true_and, Nat.testBit_shiftRight]
    show (x.bv <<< (8 * (16 - n))).toNat.testBit _ = x.bv.toNat.testBit _
    rw [BitVec.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    have h1 : 8 * (15 - i) + b < 128 := by omega
    have h2 : 8 * (15 - i) + b ≥ 8 * (16 - n) := by omega
    have h3 : 8 * (15 - i) + b - 8 * (16 - n) = 8 * (n - 1 - i) + b := by omega
    rw [h3]
    simp only [show UScalarTy.U128.numBits = 128 from rfl, h1, h2, decide_true, Bool.true_and]
  · simp only [hb, decide_false, Bool.false_and]

/-- The shift that brings the `n` bytes of `x` to the top. -/
theorem shift_ex (x : U128) (n : Usize) (h1 : 1 ≤ n.val) (h16 : n.val ≤ 16) :
    ∃ i i1 : Usize, sp800_185.VALUE_BYTES - n = ok i ∧ 8#usize * i = ok i1 ∧
      x <<< i1 = ok (⟨x.bv <<< (8 * (16 - n.val))⟩ : U128) := by
  have hVB : sp800_185.VALUE_BYTES.val = 16 := by simp only [sp800_185.VALUE_BYTES, v16]
  obtain ⟨i, e, v⟩ := usub_ex sp800_185.VALUE_BYTES n (by rw [hVB]; omega)
  rw [hVB] at v
  obtain ⟨i1, e1, v1'⟩ := umul_ex 8#usize i (by have := w_big; rw [v8]; omega)
  rw [v8, v] at v1'
  refine ⟨i, i1, e, e1, ?_⟩
  rw [shl_ok x i1 (by rw [v1']; omega), v1']

/-- `bytes[1..].copy_from_slice(&value)`. -/
theorem copy_from_one {β : Type} (a : Array U8 17#usize) (v : Array U8 16#usize)
    (K : Array U8 17#usize → Result β) (r : Result β)
    (hK : ∀ c : Array U8 17#usize, c.val = a.val.setSlice! 1 v.val → K c = r) :
    (do
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) a { start := 1#usize }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice v)
      K (index_mut_back s2)) = r := by
  have ha : a.val.length = 17 := a.property
  have hv : v.val.length = 16 := v.property
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    Slice.index_mut_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut]
  rw [if_pos (by simp only [Slice.length, Array.to_slice, Slice.from_val, v1, ha]; decide)]
  simp only [bind_tc_ok, bind_ok, core.slice.Slice.copy_from_slice, Std.uncurry_apply_pair]
  rw [if_pos (UScalar.val_eq_imp _ _ (by
    simp only [Slice.len_val, Slice.length, Slice.drop, Array.to_slice, Slice.from_val, v1,
      List.length_drop, ha, hv]))]
  simp only [bind_tc_ok, bind_ok]
  apply hK
  rw [Array.from_slice_val _ _ (by
    simp only [Slice.from_val, List.length_setSlice!, Array.to_slice, ha]; rfl)]
  simp only [Slice.from_val, Array.to_slice, v1]

/-- `bytes[..VALUE_BYTES].copy_from_slice(&value)`. -/
theorem copy_to_sixteen {β : Type} (a : Array U8 17#usize) (v : Array U8 16#usize)
    (K : Array U8 17#usize → Result β) (r : Result β)
    (hK : ∀ c : Array U8 17#usize, c.val = a.val.setSlice! 0 v.val → K c = r) :
    (do
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a
          { «end» := sp800_185.VALUE_BYTES }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s (Array.to_slice v)
      K (index_mut_back s2)) = r := by
  have ha : a.val.length = 17 := a.property
  have hv : v.val.length = 16 := v.property
  have hVB : sp800_185.VALUE_BYTES.val = 16 := by simp only [sp800_185.VALUE_BYTES, v16]
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
  rw [if_pos (by simp only [Slice.length, Array.to_slice, Slice.from_val, hVB, ha]; decide)]
  simp only [bind_tc_ok, bind_ok, core.slice.Slice.copy_from_slice, Std.uncurry_apply_pair]
  rw [if_pos (UScalar.val_eq_imp _ _ (by
    simp only [Slice.len_val, Slice.length, Array.to_slice, Slice.from_val, hVB, List.slice,
      List.length_take, List.length_drop, ha, hv]
    decide))]
  simp only [bind_tc_ok, bind_ok]
  apply hK
  rw [Array.from_slice_val _ _ (by
    simp only [Slice.from_val, List.length_setSlice!, Array.to_slice, ha]; rfl)]
  simp only [Slice.from_val, Array.to_slice]

theorem count_byte_ok (n : Usize) (h : n.val ≤ 16) :
    sp800_185.count_byte n = ok (UScalar.cast .U8 n) := by
  unfold sp800_185.count_byte
  rw [massert_ok _ (by rw [ule]; simp only [sp800_185.VALUE_BYTES, v16]; exact h), bind_ok]

theorem left_encode_spec (x : U128) :
    ∃ e, sp800_185.left_encode x = ok e ∧ EncHas e (leftEncodeBytes x.val) := by
  obtain ⟨n, hn, hnv⟩ := byte_len_spec x
  have h16 := byteLen_le_sixteen x.val (u128_lt x)
  have h1 := byteLen_pos x.val
  have hlen : (leftEncodeBytes x.val).length = n.val + 1 := by
    simp only [leftEncodeBytes, List.length_cons, length_beBytes, hnv]
  obtain ⟨i, i1, e1, e2, e3⟩ := shift_ex x n (by omega) (by omega)
  obtain ⟨n1, e4, v1'⟩ := uadd_ex n 1#usize (by have := w_big; rw [v1]; omega)
  rw [v1] at v1'
  let a : Array U8 17#usize := (Array.repeat 17#usize 0#u8).set 0#usize (UScalar.cast .U8 n)
  let v := core.num.U128.to_be_bytes (⟨x.bv <<< (8 * (16 - n.val))⟩ : U128)
  have hv : v.val.length = 16 := v.property
  have ha : a.val.length = 17 := a.property
  have hl : (a.val.setSlice! 1 v.val).length = (17#usize : Usize).val := by
    rw [List.length_setSlice!, ha]; rfl
  obtain ⟨c, hcv⟩ : ∃ c : Array U8 17#usize, c.val = a.val.setSlice! 1 v.val :=
    ⟨Array.from _ hl, Array.from_val _ hl⟩
  refine ⟨⟨c, n1⟩, ?_, ?_, ?_, ?_⟩
  · unfold sp800_185.left_encode
    simp only [hn, bind_ok, lift_eq, e1, e2, e3, count_byte_ok n (by omega),
      update_ok _ 0#usize _ (show (0#usize : Usize).val < (17#usize : Usize).val by
        rw [v0]; decide), e4]
    refine copy_from_one a v (fun c' => ok (⟨c', n1⟩ : sp800_185.Encoded)) _ ?_
    intro c' hc'
    obtain rfl : c = c' := Aeneas.Std.Array.ext _ _ (hcv.trans hc'.symm)
    rfl
  · show n1.val = _
    rw [v1', hlen]
  · show n1.val ≤ 17
    omega
  · intro j hj
    rw [hlen] at hj
    show b8 c.val[j]! = _
    rw [hcv, getElem!_pos _ j (by rw [List.length_setSlice!, ha]; omega)]
    cases j with
    | zero =>
      rw [List.getElem_setSlice!_prefix _ _ _ _ ⟨by omega, by omega⟩,
        ← getElem!_pos a.val 0 (by omega), get_set17 _ _ _ _ (by omega), v0, if_pos rfl, b8_cast]
      simp only [leftEncodeBytes, List.getElem!_cons_zero, hnv]
    | succ k =>
      rw [List.getElem_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
        ← getElem!_pos v.val (k + 1 - 1) (by omega), Nat.add_sub_cancel,
        shl_byte x n.val k (by omega) (by omega)]
      simp only [leftEncodeBytes, List.getElem!_cons_succ]
      rw [getElem!_pos _ k (by rw [length_beBytes, ← hnv]; omega), getElem_beBytes, hnv]

theorem right_encode_spec (x : U128) :
    ∃ e, sp800_185.right_encode x = ok e ∧ EncHas e (rightEncodeBytes x.val) := by
  obtain ⟨n, hn, hnv⟩ := byte_len_spec x
  have h16 := byteLen_le_sixteen x.val (u128_lt x)
  have h1 := byteLen_pos x.val
  have hbl : (beBytes x.val (byteLen x.val)).length = n.val := by rw [length_beBytes, hnv]
  have hlen : (rightEncodeBytes x.val).length = n.val + 1 := by
    simp only [rightEncodeBytes, List.length_append, hbl, List.length_singleton]
  obtain ⟨i, i1, e1, e2, e3⟩ := shift_ex x n (by omega) (by omega)
  obtain ⟨n1, e4, v1'⟩ := uadd_ex n 1#usize (by have := w_big; rw [v1]; omega)
  rw [v1] at v1'
  have hup : n.val < (17#usize : Usize).val := by show n.val < 17; omega
  let a : Array U8 17#usize := Array.repeat 17#usize 0#u8
  let v := core.num.U128.to_be_bytes (⟨x.bv <<< (8 * (16 - n.val))⟩ : U128)
  have hv : v.val.length = 16 := v.property
  have ha : a.val.length = 17 := a.property
  have hl : (a.val.setSlice! 0 v.val).length = (17#usize : Usize).val := by
    rw [List.length_setSlice!, ha]; rfl
  obtain ⟨c, hcv⟩ : ∃ c : Array U8 17#usize, c.val = a.val.setSlice! 0 v.val :=
    ⟨Array.from _ hl, Array.from_val _ hl⟩
  refine ⟨⟨c.set n (UScalar.cast .U8 n), n1⟩, ?_, ?_, ?_, ?_⟩
  · unfold sp800_185.right_encode
    simp only [hn, bind_ok, lift_eq, e1, e2, e3, count_byte_ok n (by omega), e4]
    refine copy_to_sixteen a v (fun c' => do
      let bytes2 ← Array.update c' n (UScalar.cast .U8 n)
      ok (⟨bytes2, n1⟩ : sp800_185.Encoded)) _ ?_
    intro c' hc'
    obtain rfl : c = c' := Aeneas.Std.Array.ext _ _ (hcv.trans hc'.symm)
    simp only [update_ok c n _ hup, bind_ok]
  · show n1.val = _
    rw [v1', hlen]
  · show n1.val ≤ 17
    omega
  · intro j hj
    show b8 (c.set n (UScalar.cast .U8 n)).val[j]! = _
    rw [hlen] at hj
    rw [get_set17 _ _ _ _ (by omega)]
    by_cases e : n.val = j
    · subst e
      rw [if_pos rfl, b8_cast, getElem!_pos _ _ (by rw [hlen]; omega)]
      simp only [rightEncodeBytes]
      rw [List.getElem_append_right (by omega)]
      simp only [hbl, Nat.sub_self, List.getElem_singleton, hnv]
    · rw [if_neg e]
      rw [hcv, getElem!_pos _ j (by rw [List.length_setSlice!, ha]; omega),
        List.getElem_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
        ← getElem!_pos v.val (j - 0) (by omega), Nat.sub_zero,
        shl_byte x n.val j (by omega) (by omega)]
      simp only [rightEncodeBytes]
      rw [getElem!_pos _ j (by rw [List.length_append, hbl]; simp; omega),
        List.getElem_append_left (by rw [hbl]; omega), getElem_beBytes, hnv]

theorem usize_lt64 (b : Usize) : b.val < 2 ^ 64 := by
  have h : b.bv.toNat < 2 ^ UScalarTy.Usize.numBits := b.bv.isLt
  have hle : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
    apply Nat.pow_le_pow_right (by decide)
    rcases System.Platform.numBits_eq with h' | h' <;>
      simp only [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl, h'] <;> decide
  show b.bv.toNat < 2 ^ 64
  omega

theorem tryMk_ok (ty : UScalarTy) (n : Nat) (h : n < 2 ^ ty.numBits) :
    UScalar.tryMk ty n = ok (UScalar.ofNatCore n h) := by
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dite_eq_left_of_eq_true
    (by simpa [UScalar.check_bounds_eq_inBounds, UScalar.inBounds] using h)]
  rfl

theorem bit_len_spec (b : Usize) :
    ∃ y : U128, sp800_185.bit_len b = ok y ∧ y.val = 8 * b.val := by
  have hb := usize_lt64 b
  have h128 : UScalarTy.U128.numBits = 128 := rfl
  have hc : (UScalar.cast .U128 b).val = b.val := by
    rw [UScalar.cast_val_eq, h128]
    exact Nat.mod_eq_of_lt (by omega)
  have h8 : (8#u128 : U128).val = 8 := rfl
  have hm : (UScalar.cast .U128 b).val * (8#u128 : U128).val < 2 ^ UScalarTy.U128.numBits := by
    rw [hc, h8, h128]; omega
  refine ⟨UScalar.ofNatCore _ hm, ?_, ?_⟩
  · unfold sp800_185.bit_len
    simp only [lift_eq, bind_ok]
    exact tryMk_ok _ _ hm
  · show (UScalar.cast .U128 b).val * (8#u128 : U128).val = _
    rw [hc, h8, Nat.mul_comm]

/-! ## Absorbing the encodings -/

theorem enc_bytes (x : U128) (L : List UInt8) (enc : U128 → Result sp800_185.Encoded)
    (h : ∃ e, enc x = ok e ∧ EncHas e L) :
    ∃ s, (do let e ← enc x; sp800_185.Encoded.as_slice e) = ok s ∧ s.val.map b8 = L := by
  obtain ⟨e, he, hE⟩ := h
  obtain ⟨s, hs, hsv⟩ := as_slice_spec e L hE
  exact ⟨s, by rw [he, bind_ok, hs], hsv⟩

theorem pos_absorb (R : Nat) : ∀ (M : List UInt8) (A : Lanes) (p : Nat), p < R →
    (absorb R (A, p) M).2 = (p + M.length) % R
  | [], A, p, h => by simp [absorb, Nat.mod_eq_of_lt h]
  | a :: M, A, p, h => by
    have e : absorb R (A, p) (a :: M) = absorb R (absorbByte R (A, p) a) M := rfl
    rw [e]
    unfold absorbByte
    by_cases hp : p + 1 = R
    · rw [if_pos hp, pos_absorb R M _ 0 (by omega), List.length_cons]
      rw [show p + (M.length + 1) = M.length + R by omega, Nat.add_mod_right, Nat.zero_add]
    · rw [if_neg hp, pos_absorb R M _ (p + 1) (by omega), List.length_cons]
      congr 1
      omega

theorem xorG_zero_bytes (A : Lanes) (off n : Nat) : xorG A off n (fun _ => 0) = A := by
  unfold xorG
  rw [xorBits_congr _ (g := fun _ => false) (fun t _ => by simp), xorBits_false]

theorem lg_replicate (k j : Nat) : lg (List.replicate k 0) j = 0 := by
  simp only [lg, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- `zero_pad_block` absorbs zero bytes to the end of the block, as `bytepad` pads. -/
theorem zero_pad_spec {R : Usize} (s : sponge.Absorbing R) (M : List UInt8) (hR : 0 < R.val)
    (h : Absorbed s M) :
    ∃ sc, sponge.SpongeCore.zero_pad_block s.core = ok sc ∧
      Absorbed ({ core := sc } : sponge.Absorbing R)
        (M ++ List.replicate ((R.val - M.length % R.val) % R.val) 0) := by
  obtain ⟨h1, h2⟩ := h
  have hp : s.core.pos.val = M.length % R.val := by
    have := congrArg Prod.snd h2
    simp only at this
    rw [this, pos_absorb R.val M zeroL 0 hR, Nat.zero_add]
  have e : absorb R.val (zeroL, 0) (M ++ List.replicate ((R.val - M.length % R.val) % R.val) 0) =
      absorb R.val (toL s.core.lanes, s.core.pos.val)
        (List.replicate ((R.val - M.length % R.val) % R.val) 0) := by
    rw [h2]
    simp only [absorb, List.foldl_append]
  unfold sponge.SpongeCore.zero_pad_block
  by_cases hz : s.core.pos.val = 0
  · rw [bne_zero, decide_eq_false (by omega)]
    refine ⟨s.core, rfl, by show s.core.pos.val < R.val; omega, ?_⟩
    have e0 : (R.val - M.length % R.val) % R.val = 0 := by
      rw [← hp, hz, Nat.sub_zero, Nat.mod_self]
    rw [e0, List.replicate_zero, List.append_nil]
    exact h2
  · rw [bne_zero, decide_eq_true hz]
    simp only [ite_true, keccak_kmac.Spec.permute_spec, bind_ok]
    refine ⟨_, rfl, by show (0#usize : Usize).val < R.val; rw [v0]; omega, ?_⟩
    show (toL (ofL _), (0#usize : Usize).val) = _
    rw [e, ← hp, Nat.mod_eq_of_lt (by omega : R.val - s.core.pos.val < R.val),
      absorb_full R.val _ _ _ (by simp; omega) (by simp; omega), toL_ofL, v0,
      xorG_congr _ _ _ (h := fun _ => 0) (fun k _ => lg_replicate _ k), xorG_zero_bytes]

/-- `encode_string` into the sponge. -/
theorem absorb_es_spec {R : Usize} (s : sponge.Absorbing R) (M : List UInt8) (str : Slice U8)
    (hR2 : R.val ≤ 200) (h : Absorbed s M) :
    ∃ s', sp800_185.absorb_encoded_string s str = ok s' ∧
      Absorbed s' (M ++ encodeStringBytes (str.val.map b8)) := by
  obtain ⟨y, hy, hyv⟩ := bit_len_spec (Slice.len str)
  obtain ⟨e, he, hE⟩ := left_encode_spec y
  obtain ⟨sl, hsl, hslv⟩ := as_slice_spec e _ hE
  obtain ⟨s1, hs1, ha1⟩ := absorb_api s M sl hR2 h
  obtain ⟨s2, hs2, ha2⟩ := absorb_api s1 _ str hR2 ha1
  refine ⟨s2, ?_, ?_⟩
  · unfold sp800_185.absorb_encoded_string
    simp only [hy, bind_ok, he, hsl, hs1, hs2]
  · have hl : y.val = 8 * (str.val.map b8).length := by
      rw [hyv, List.length_map, Slice.len_val]
    rw [hslv, hl, List.append_assoc] at ha2
    exact ha2

theorem byteLen_small (x : Nat) (h : x < 256) : byteLen x = 1 := by
  unfold byteLen; rw [if_pos h]

theorem header_list (s s1 : List U8) (n : Nat) (h2 : s.length = 2) (h1 : s1.length = 17)
    (hn : n ≤ 17) :
    ((((List.replicate 19 0#u8).setSlice! 0 s).setSlice! 2 s1).slice 0 (2 + n)) =
      s ++ s1.take n := by
  apply List.ext_getElem
  · simp only [List.slice, List.drop_zero, Nat.sub_zero, List.length_take,
      List.length_setSlice!, List.length_replicate, List.length_append, h2, h1]
    omega
  · intro j hj1 hj2
    have hj : j < 2 + n := by
      simp only [List.length_append, List.length_take, h2, h1] at hj2; omega
    simp only [List.slice, List.drop_zero, Nat.sub_zero, List.getElem_take]
    rw [List.getElem_append]
    split
    · rw [List.getElem_setSlice!_prefix _ _ _ _ ⟨by omega, by simp; omega⟩,
        List.getElem_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩]
      simp only [Nat.sub_zero]
    · rw [List.getElem_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩]
      simp only [h2, List.getElem_take]

theorem v19 : (19#usize : Usize).val = 19 := rfl

theorem v2 : (2#usize : Usize).val = 2 := rfl

theorem header_then {β : Type} (sr sa sb : Slice U8) (h2 : sr.val.length = 2)
    (h17 : sb.val.length = 17) (hp : sa.val = sb.val.take sa.val.length) (K : Slice U8 → Result β) (r : Result β)
    (hK : ∀ s6 : Slice U8, s6.val = sr.val ++ sa.val → K s6 = r) :
    (do
      let (s2, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (Array.repeat 19#usize 0#u8)
          { «end» := 2#usize }
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 sr
      let (s4, index_mut_back1) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) (index_mut_back s3)
          { start := 2#usize }
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 sb
      let i3 ← 2#usize + Slice.len sa
      let s6 ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (index_mut_back1 s5)
          { «end» := i3 }
      K s6) = r := by
  have hsa : sa.val.length ≤ 17 := by
    have := congrArg List.length hp
    rw [List.length_take, h17] at this
    omega
  have hl19 : (Array.repeat 19#usize 0#u8).to_slice.val = List.replicate 19 0#u8 := by
    simp [Array.to_slice, Array.repeat_val]
  have hr19 : (Array.repeat 19#usize 0#u8).val.length = 19 := by
    simp [Array.repeat_val]
  obtain ⟨i3, e3, v3⟩ := uadd_ex 2#usize (Slice.len sa) (by
    have := w_big; simp only [Slice.len_val, Slice.length, v2]; omega)
  simp only [Slice.len_val, Slice.length, v2] at v3
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
  rw [if_pos]
  swap
  · simp only [Slice.length, hl19, List.length_replicate, v2]; decide
  simp only [bind_tc_ok, bind_ok, core.slice.Slice.copy_from_slice]
  simp only [Std.uncurry_apply_pair]
  rw [if_pos]
  swap
  · apply UScalar.val_eq_imp
    simp only [Slice.len_val, Slice.from_val, Slice.length, hl19, List.slice, List.length_take,
      List.length_drop, List.length_replicate, h2, v2]
    decide
  simp only [bind_tc_ok, bind_ok, Slice.index_mut_SliceIndexRangeFromUsizeSliceInst,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut]
  rw [if_pos]
  swap
  · simp only [v2, Slice.length, Array.to_slice, Slice.from_val]
    rw [Array.from_slice_val _ _ (by simp [hl19])]
    simp only [Slice.from_val, List.length_setSlice!, hl19, hr19, List.length_replicate]
    omega
  simp only [bind_tc_ok, bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [if_pos]
  swap
  · apply UScalar.val_eq_imp
    simp only [Slice.len_val, Slice.from_val, Slice.length, Slice.drop, List.length_drop,
      Array.to_slice, v2, h17]
    rw [Array.from_slice_val _ _ (by simp [hl19])]
    simp only [Slice.from_val, List.length_setSlice!, hl19, hr19, List.length_replicate]
  simp only [bind_tc_ok, bind_ok, e3, core.array.Array.index, core.ops.index.IndexSlice,
    Slice.index_SliceIndexRangeToUsizeSliceInst,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [if_pos]
  swap
  · simp only [Slice.length, Array.to_slice, Slice.from_val, v3]
    rw [Array.from_slice_val _ _ (by simp [hl19])]
    simp only [Slice.from_val, List.length_setSlice!, Array.to_slice]
    rw [Array.from_slice_val _ _ (by simp [hl19])]
    simp only [Slice.from_val, List.length_setSlice!, hl19, hr19, List.length_replicate]
    omega
  simp only [bind_ok]
  apply hK
  simp only [Slice.from_val, Array.to_slice, v3, v2]
  rw [Array.from_slice_val _ _ (by simp [hl19])]
  simp only [Slice.from_val, Array.to_slice]
  rw [Array.from_slice_val _ _ (by simp [hl19])]
  simp only [Slice.from_val, hl19]
  rw [Array.repeat_val, show (19#usize : Usize).val = 19 from rfl, header_list _ _ _ h2 h17 hsa, ← hp]

/-- What `absorb_bytepad` encodes after its first string: `encode_string(b)` when there is one. -/
def optEnc : Option (Slice U8) → List UInt8
  | none => []
  | some b1 => encodeStringBytes (b1.val.map b8)

theorem cast128 (R : Usize) : (UScalar.cast .U128 R).val = R.val := by
  have := usize_lt64 R
  rw [UScalar.cast_val_eq, show UScalarTy.U128.numBits = 128 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

theorem leftEncode_small (x : Nat) (h : x < 256) : leftEncodeBytes x = [1, UInt8.ofNat x] := by
  simp only [leftEncodeBytes, byteLen_small x h, beBytes]
  rfl

/-- `bytepad(encode_string(a) || encode_string(b), rate)` into a sponge at a block boundary. -/
theorem absorb_bytepad_spec {R : Usize} (s : sponge.Absorbing R) (M : List UInt8) (a : Slice U8)
    (b : Option (Slice U8)) (hR : 0 < R.val) (hR2 : R.val < 200) (hM : M.length % R.val = 0)
    (h : Absorbed s M) :
    ∃ s', sp800_185.absorb_bytepad s a b = ok s' ∧
      Absorbed s' (M ++ bytepadBytes (encodeStringBytes (a.val.map b8) ++ optEnc b) R.val) := by
  obtain ⟨er, her, hEr⟩ := left_encode_spec (UScalar.cast .U128 R)
  obtain ⟨y, hy, hyv⟩ := bit_len_spec (Slice.len a)
  obtain ⟨ea, hea, hEa⟩ := left_encode_spec y
  obtain ⟨sr, hsr, hsrv⟩ := as_slice_spec er _ hEr
  obtain ⟨sa, hsa, hsav⟩ := as_slice_spec ea _ hEa
  rw [cast128, leftEncode_small _ (by omega)] at hsrv
  have hsr2 : sr.val.length = 2 := by
    have := congrArg List.length hsrv
    rw [List.length_map] at this
    rw [this]; rfl
  have hsa17 : sa.val.length ≤ 17 := by
    have := congrArg List.length hsav
    rw [List.length_map] at this
    rw [this]
    simp only [leftEncodeBytes, List.length_cons, length_beBytes]
    have := byteLen_le_sixteen y.val (u128_lt y)
    omega
  have hyl : y.val = 8 * (a.val.map b8).length := by
    rw [hyv, List.length_map, Slice.len_val]
  have hsat := as_slice_take ea sa hEa.2.1 hsa
  have h19 := (Array.repeat 19#usize 0#u8).to_slice.property
  simp only [Array.to_slice, Slice.from_val, Array.repeat_val, List.length_replicate, v19] at h19
  let S6 : Slice U8 := Slice.from (sr.val ++ sa.val) (by rw [List.length_append, hsr2]; omega)
  have hS6 : S6.val.map b8 = leftEncodeBytes R.val ++ leftEncodeBytes (8 * (a.val.map b8).length) := by
    simp only [S6, Slice.from_val, List.map_append, hsrv, hsav, hyl, leftEncode_small _ (show R.val < 256 by omega)]
  obtain ⟨s1, hs1, ha1⟩ := absorb_api s M S6 (by omega) h
  obtain ⟨s2, hs2, ha2⟩ := absorb_api s1 _ a (by omega) ha1
  obtain ⟨s3, hs3, ha3⟩ : ∃ s3, (match b with
      | none => ok s2
      | some b1 => sp800_185.absorb_encoded_string s2 b1) = ok s3 ∧
      Absorbed s3 (M ++ S6.val.map b8 ++ a.val.map b8 ++ optEnc b) := by
    cases b with
    | none => exact ⟨s2, rfl, by simpa only [optEnc, List.append_nil] using ha2⟩
    | some b1 => exact absorb_es_spec s2 _ b1 (by omega) ha2
  obtain ⟨sc, hsc, ha4⟩ := zero_pad_spec s3 _ hR ha3
  refine ⟨{ core := sc }, ?_, ?_⟩
  · unfold sp800_185.absorb_bytepad
    simp only [lift_eq, bind_ok, her, hy, hea, hsr, hsa]
    rw [massert_ok _ (UScalar.val_eq_imp _ _ (by rw [Slice.len_val]; exact hsr2)), bind_ok]
    refine header_then sr sa ea.bytes.to_slice hsr2
      (by simp only [Array.to_slice, Slice.from_val]; exact ea.bytes.property)
      (by simpa only [Array.to_slice, Slice.from_val] using hsat) _ _ ?_
    intro s6 hs6
    obtain rfl : s6 = S6 := Slice.ext s6 S6 (by rw [hs6]; simp only [S6, Slice.from_val])
    cases b with
    | none =>
      dsimp only at hs3
      simp only [ok.injEq] at hs3
      subst hs3
      simp only [hs1, bind_ok, hs2, sponge.Absorbing.core_mut, Std.uncurry_apply_pair, hsc]
    | some b1 =>
      dsimp only at hs3
      simp only [hs1, bind_ok, hs2, hs3, sponge.Absorbing.core_mut, Std.uncurry_apply_pair, hsc]
  · have hX : M ++ S6.val.map b8 ++ a.val.map b8 ++ optEnc b =
        M ++ (leftEncodeBytes R.val ++ (encodeStringBytes (a.val.map b8) ++ optEnc b)) := by
      rw [hS6]
      simp only [encodeStringBytes, List.append_assoc]
    rw [hX] at ha4
    have hz : (M ++ (leftEncodeBytes R.val ++ (encodeStringBytes (a.val.map b8) ++ optEnc b))).length
        % R.val = (leftEncodeBytes R.val ++ (encodeStringBytes (a.val.map b8) ++ optEnc b)).length
        % R.val := by
      rw [List.length_append, Nat.add_mod, hM, Nat.zero_add, Nat.mod_mod]
    rw [hz] at ha4
    simpa only [bytepadBytes, List.append_assoc] using ha4

/-! ## cSHAKE -/

theorem v168 : (168#usize : Usize).val = 168 := rfl

theorem v136 : (136#usize : Usize).val = 136 := rfl

theorem b8_cshake : b8 sponge.Domain.CSHAKE = 0x04 := by
  unfold sponge.Domain.CSHAKE
  rfl

theorem bytesOf_size (d : Slice U8) : (bytesOf d).size = d.val.length := by
  simp [bytesOf, ByteArray.size]

/-- cSHAKE's sponge: SHAKE's when the name and customization are both empty, otherwise the
sponge that has absorbed `bytepad(encode_string(N) || encode_string(S), rate)`. -/
theorem cshake_sponge_spec (R : Usize) (hR : 0 < R.val) (hR2 : R.val < 200) (h8 : R.val % 8 = 0)
    (N S : Slice U8) :
    ∃ s d, sp800_185.cshake_sponge R N S = ok (s, d) ∧
      (N.val.length = 0 ∧ S.val.length = 0 → d = sponge.Domain.SHAKE ∧ Absorbed s []) ∧
      (¬ (N.val.length = 0 ∧ S.val.length = 0) → d = sponge.Domain.CSHAKE ∧
        Absorbed s (bytepadBytes (encodeStringBytes (N.val.map b8) ++
          encodeStringBytes (S.val.map b8)) R.val)) := by
  obtain ⟨s0, hs0, ha0⟩ := new_spec R hR (rate_valid R hR hR2 h8)
  obtain ⟨s1, hs1, ha1⟩ := absorb_bytepad_spec s0 [] N (some S) hR hR2 rfl ha0
  simp only [List.nil_append, optEnc] at ha1
  unfold sp800_185.cshake_sponge
  simp only [hs0, bind_ok, core.slice.Slice.is_empty, Slice.length]
  by_cases hN : N.val.length = 0
  · by_cases hS : S.val.length = 0
    · refine ⟨s0, sponge.Domain.SHAKE, ?_, fun _ => ⟨rfl, ha0⟩, fun h => absurd ⟨hN, hS⟩ h⟩
      simp only [hN, hS, decide_true, ite_true]
    · refine ⟨s1, sponge.Domain.CSHAKE, ?_, fun h => absurd h.2 hS, fun _ => ⟨rfl, ha1⟩⟩
      simp only [hN, hS, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        bind_ok, hs1]
  · refine ⟨s1, sponge.Domain.CSHAKE, ?_, fun h => absurd h.1 hN, fun _ => ⟨rfl, ha1⟩⟩
    simp only [hN, decide_false, Bool.false_eq_true, ite_false, bind_ok, hs1]

/-- Squeezing a padded sponge into `out` writes the model hash of what it absorbed. -/
theorem squeeze_out {R : Usize} (q : sponge.Squeezing R) (dom : UInt8) (M : List UInt8)
    (out : Slice U8) (hR : 0 < R.val) (hR2 : R.val ≤ 200)
    (h : Squeezed q (Keccak.SpongeBytes.pad R.val dom (absorb R.val (zeroL, 0) M)) 0) :
    ∃ out', (do let (_, out1) ← sponge.Squeezing.squeeze q out; ok out1) = ok out' ∧
      out'.val.map b8 = Keccak.SpongeBytes.hash R.val dom M out.val.length := by
  have hl := hash_len R.val hR dom M out.val.length
  refine ⟨outOf _ out hl, ?_, outOf_bytes _ _ _⟩
  refine squeeze_then q _ 0 out _ _ hR hR2 h ?_
  intro q' out' hl' _ hb
  simp only [Std.uncurry_apply_pair]
  apply congrArg ok
  apply Slice.ext
  rw [← map_ofb8_b8 out'.val, squeezed_bytes R.val hR _ _ _ out' hl' hb]
  simp only [outOf, Slice.from_val]

/-- The cSHAKE of `data` from its sponge, as the model hash. -/
theorem cshake_out (R : Usize) (hR : 0 < R.val) (hR2 : R.val < 200) (h8 : R.val % 8 = 0)
    (data N S out : Slice U8) (s : sponge.Absorbing R) (d : sponge.Domain)
    (hE : N.val.length = 0 ∧ S.val.length = 0 → d = sponge.Domain.SHAKE ∧ Absorbed s [])
    (hC : ¬ (N.val.length = 0 ∧ S.val.length = 0) → d = sponge.Domain.CSHAKE ∧
        Absorbed s (bytepadBytes (encodeStringBytes (N.val.map b8) ++
          encodeStringBytes (S.val.map b8)) R.val)) :
    ∃ out', (do
      let a ← sponge.Absorbing.absorb s data
      let q ← sponge.Absorbing.finalize a d
      let (_, out1) ← sponge.Squeezing.squeeze q out
      ok out1) = ok out' ∧
      out'.val.map b8 = if N.val.length = 0 ∧ S.val.length = 0 then
        Keccak.SpongeBytes.hash R.val 0x1f (data.val.map b8) out.val.length
      else Keccak.SpongeBytes.hash R.val 0x04 (bytepadBytes (encodeStringBytes (N.val.map b8) ++
          encodeStringBytes (S.val.map b8)) R.val ++ data.val.map b8) out.val.length := by
  by_cases e : N.val.length = 0 ∧ S.val.length = 0
  · obtain ⟨rfl, ha⟩ := hE e
    obtain ⟨s1, hs1, ha1⟩ := absorb_api s [] data (by omega) ha
    obtain ⟨q, hq, hsq⟩ := finalize_api s1 _ sponge.Domain.SHAKE (by omega) ha1
    rw [List.nil_append, b8_shake] at hsq
    obtain ⟨o, ho, hov⟩ := squeeze_out q _ _ out hR (by omega) hsq
    refine ⟨o, ?_, by rw [hov, if_pos e]⟩
    simp only [hs1, bind_ok, hq, ho]
  · obtain ⟨rfl, ha⟩ := hC e
    obtain ⟨s1, hs1, ha1⟩ := absorb_api s _ data (by omega) ha
    obtain ⟨q, hq, hsq⟩ := finalize_api s1 _ sponge.Domain.CSHAKE (by omega) ha1
    rw [b8_cshake] at hsq
    obtain ⟨o, ho, hov⟩ := squeeze_out q _ _ out hR (by omega) hsq
    refine ⟨o, ?_, by rw [hov, if_neg e]⟩
    simp only [hs1, bind_ok, hq, ho]

/-- cSHAKE128 is SP 800-185's cSHAKE128 on bytes. -/
theorem cshake128_spec (data N S out : Slice U8) :
    ∃ out', sp800_185.cshake128 data N S out = ok out' ∧
      out'.val.map b8 = (Keccak.Spec.Bytes.cshake128 (bytesOf data) out.val.length (bytesOf N)
        (bytesOf S)).data.toList := by
  obtain ⟨s, d, hs, hE, hC⟩ := cshake_sponge_spec 168#usize (by rw [v168]; omega)
    (by rw [v168]; omega) (by rw [v168]) N S
  obtain ⟨o, ho, hov⟩ := cshake_out 168#usize (by rw [v168]; omega) (by rw [v168]; omega)
    (by rw [v168]) data N S out s d hE hC
  refine ⟨o, ?_, ?_⟩
  · unfold sp800_185.cshake128
    simp only [keccak_kmac.wipe.wipe_frames, bind_ok, ← absorb_eq_unwiped]
    simp only [hs, bind_ok, Std.uncurry_apply_pair, fips202.SHAKE128_RATE, pad_squeeze_in_place]
    exact ho
  · rw [hov, v168]
    by_cases e : N.val.length = 0 ∧ S.val.length = 0
    · rw [if_pos e, Keccak.Sp800185Bytes.cshake128_bytes_empty _ _ _ _
        (by rw [bytesOf_size]; exact e.1) (by rw [bytesOf_size]; exact e.2), shake128_hash,
        bytesOf_list]
    · rw [if_neg e, cshake128_hash _ _ _ _ (by
        rw [bytesOf_size, bytesOf_size]; omega), bytesOf_list, bytesOf_list, bytesOf_list]

/-- cSHAKE256 is SP 800-185's cSHAKE256 on bytes. -/
theorem cshake256_spec (data N S out : Slice U8) :
    ∃ out', sp800_185.cshake256 data N S out = ok out' ∧
      out'.val.map b8 = (Keccak.Spec.Bytes.cshake256 (bytesOf data) out.val.length (bytesOf N)
        (bytesOf S)).data.toList := by
  obtain ⟨s, d, hs, hE, hC⟩ := cshake_sponge_spec 136#usize (by rw [v136]; omega)
    (by rw [v136]; omega) (by rw [v136]) N S
  obtain ⟨o, ho, hov⟩ := cshake_out 136#usize (by rw [v136]; omega) (by rw [v136]; omega)
    (by rw [v136]) data N S out s d hE hC
  refine ⟨o, ?_, ?_⟩
  · unfold sp800_185.cshake256
    simp only [keccak_kmac.wipe.wipe_frames, bind_ok, ← absorb_eq_unwiped]
    simp only [hs, bind_ok, Std.uncurry_apply_pair, fips202.SHAKE256_RATE, pad_squeeze_in_place]
    exact ho
  · rw [hov, v136]
    by_cases e : N.val.length = 0 ∧ S.val.length = 0
    · rw [if_pos e, Keccak.Sp800185Bytes.cshake256_bytes_empty _ _ _ _
        (by rw [bytesOf_size]; exact e.1) (by rw [bytesOf_size]; exact e.2), shake256_hash,
        bytesOf_list]
    · rw [if_neg e, cshake256_hash _ _ _ _ (by
        rw [bytesOf_size, bytesOf_size]; omega), bytesOf_list, bytesOf_list, bytesOf_list]

/-! ## KMAC -/

/-- KMAC's first eight bytes, `left_encode(rate) || encode_string("KMAC")`, which keccak-kmac
writes as one lane. -/
def kmacPrefix (R : Nat) : List UInt8 := [1, UInt8.ofNat R, 1, 32, 0x4b, 0x4d, 0x41, 0x43]

theorem kmacPrefix_eq (R : Nat) (h : R < 256) :
    kmacPrefix R = leftEncodeBytes R ++ encodeStringBytes kmacName := by
  rw [encodeStringBytes, leftEncode_small R h, show kmacName.length = 4 from rfl,
    leftEncode_small 32 (by decide)]
  rfl

theorem prefix_lane_spec (R : Usize) (h : R.val < 256) :
    ∃ w : U64, sp800_185.kmac_prefix_lane R = ok w ∧
      ∀ z, z < 64 → w.bv.getLsbD z = (lg (kmacPrefix R.val) (z / 8)).toNat.testBit (z % 8) := by
  refine ⟨core.num.U64.from_le_bytes (Array.make 8#usize
    [1#u8, UScalar.cast .U8 R, 1#u8, 32#u8, 75#u8, 77#u8, 65#u8, 67#u8]), ?_, ?_⟩
  · unfold sp800_185.kmac_prefix_lane
    simp only [sp800_185.KMAC_NAME]
    rw [massert_ok _ (by rw [ult]; exact h), bind_ok,
      massert_ok _ (UScalar.val_eq_imp _ _ (by simp [Slice.len_val, Array.to_slice])), bind_ok]
    simp [lift_eq, slice_index_ok, Array.to_slice, Slice.length]
  · intro z hz
    rw [from_le_bytes_bit _ z hz, ← testBit_b8]
    congr 2
    have hk : z / 8 < 8 := by omega
    generalize z / 8 = k at hk ⊢
    rw [Array.make_val]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first
      | omega
      | (simp only [lg, kmacPrefix, List.getElem!_cons_zero, List.getElem!_cons_succ,
          List.getD_cons_zero, List.getD_cons_succ, b8_cast] <;> rfl)

theorem zero_xor64 (w : U64) : (0#u64 : U64) ^^^ w = w := by
  rw [UScalar.eq_equiv_bv_eq, UScalar.bv_xor]
  show 0#64 ^^^ w.bv = w.bv
  exact BitVec.zero_xor

/-- The sponge KMAC starts from: the prefix lane in lane 0, at byte 8. -/
def pfx (R : Usize) (w : U64) : sponge.Absorbing R :=
  { core := { lanes := Aeneas.Std.Array.set (Array.repeat 25#usize 0#u64) 0#usize w,
               pos := 8#usize } }

/-- The sponge with KMAC's prefix lane has absorbed `left_encode(rate) || encode_string("KMAC")`. -/
theorem prefix_absorbed (R : Usize) (hR : 8 < R.val) (hR2 : R.val < 256) (w : U64)
    (hw : ∀ z, z < 64 → w.bv.getLsbD z = (lg (kmacPrefix R.val) (z / 8)).toNat.testBit (z % 8)) :
    Absorbed (pfx R w) (kmacPrefix R.val) := by
  unfold pfx
  refine ⟨by show 8 < R.val; exact hR, ?_⟩
  show (toL ((Array.repeat 25#usize 0#u64).set 0#usize w), (8#usize : Usize).val) = _
  have hz : (Array.repeat 25#usize 0#u64).set 0#usize w = (Array.repeat 25#usize 0#u64).set
      0#usize ((Array.repeat 25#usize 0#u64).val[0]! ^^^ w) := by
    have h0 : (Array.repeat 25#usize 0#u64).val[0]! = 0#u64 := by
      rw [Array.repeat_val, getElem!_pos _ 0 (by rw [List.length_replicate, v25]; decide),
        List.getElem_replicate]
    rw [h0, zero_xor64]
  have hlen : (kmacPrefix R.val).length = 8 := rfl
  rw [hz, lane_xorG _ 0#usize (by rw [v0]; decide) 0 v0 0 8 (by omega) (lg (kmacPrefix R.val)) w
    (fun z hz => by rw [hw z hz]; simp [hz]), toL_zero,
    absorb_lt R.val (kmacPrefix R.val) zeroL 0 (by omega), hlen, v8]

/-- KMAC's sponge has absorbed `bytepad(encode_string("KMAC") || encode_string(S), rate)` and
`bytepad(encode_string(K), rate)`. -/
theorem kmac_start_spec (R : Usize) (hR : 8 < R.val) (hR2 : R.val < 200) (h8 : R.val % 8 = 0)
    (key cust : Slice U8) :
    ∃ a s, sponge.Absorbing.new R = ok a ∧ sp800_185.kmac_start a key cust = ok s ∧
      Absorbed s (bytepadBytes (encodeStringBytes kmacName ++ encodeStringBytes (cust.val.map b8))
        R.val ++ bytepadBytes (encodeStringBytes (key.val.map b8)) R.val) := by
  obtain ⟨w, hw, hwb⟩ := prefix_lane_spec R (by omega)
  have ha1 := prefix_absorbed R hR (by omega) w hwb
  obtain ⟨s2, hs2, ha2⟩ := absorb_es_spec _ _ cust (by omega) ha1
  simp only [pfx] at hs2
  obtain ⟨sc, hsc, ha3⟩ := zero_pad_spec s2 _ (by omega) ha2
  have hB : kmacPrefix R.val ++ encodeStringBytes (cust.val.map b8) ++
      List.replicate ((R.val - (kmacPrefix R.val ++ encodeStringBytes (cust.val.map b8)).length %
        R.val) % R.val) 0 =
      bytepadBytes (encodeStringBytes kmacName ++ encodeStringBytes (cust.val.map b8)) R.val := by
    simp only [bytepadBytes, kmacPrefix_eq R.val (by omega), List.append_assoc]
  rw [hB] at ha3
  obtain ⟨s4, hs4, ha4⟩ := absorb_bytepad_spec { core := sc } _ key none (by omega) hR2
    (bytepadBytes_length_mod _ _ (by omega)) ha3
  refine ⟨_, s4, by
    simp only [sponge.Absorbing.new, rate_valid R (by omega) hR2 h8, bind_ok,
      sponge.SpongeCore.new]
    rfl, ?_, by simpa only [optEnc, List.append_nil] using ha4⟩
  unfold sp800_185.kmac_start
  simp only [bind_ok, sponge.Absorbing.core_mut, Std.uncurry_apply_pair, hw,
    update_ok _ 0#usize _ (show (0#usize : Usize).val < (25#usize : Usize).val by
      rw [v0]; decide), hs2, hsc, hs4]

/-- Padding an absorbing sponge and squeezing it in place writes the model hash. -/
theorem pad_squeeze {R : Usize} (s : sponge.Absorbing R) (M : List UInt8) (out : Slice U8)
    (hR : 0 < R.val) (hR2 : R.val ≤ 200) (h : Absorbed s M) :
    ∃ c out', sponge.SpongeCore.pad s.core R sponge.Domain.CSHAKE = ok c ∧
      (do let (_, out1) ← sponge.SpongeCore.squeeze c R out; ok out1) = ok out' ∧
      out'.val.map b8 = Keccak.SpongeBytes.hash R.val 0x04 M out.val.length := by
  obtain ⟨q, hq, hsq⟩ := finalize_api s M sponge.Domain.CSHAKE hR2 h
  rw [b8_cshake] at hsq
  obtain ⟨o, ho, hov⟩ := squeeze_out q _ _ out hR hR2 hsq
  rw [finalize_eq_unwiped] at hq
  unfold sponge.Absorbing.finalize_unwiped at hq
  simp only [bind_ok, pad_spec _ _ _ h.1 hR2, ok.injEq] at hq
  subst hq
  refine ⟨_, o, pad_spec _ _ _ h.1 hR2, ?_, hov⟩
  rw [← ho, squeeze_eq_unwiped]
  simp only [sponge.Squeezing.squeeze_unwiped, Std.bind_assoc]
  congr 1
  funext ⟨c1, o1⟩
  simp only [Std.uncurry_apply_pair, bind_ok]

theorem v0_128 : (0#u128 : U128).val = 0 := rfl

/-- KMAC128 is SP 800-185's KMAC128 on bytes, with `L = 8 * out.len()`. -/
theorem kmac128_spec (key data cust out : Slice U8) :
    ∃ out', sp800_185.kmac128 key data cust out = ok out' ∧
      out'.val.map b8 = (Keccak.Spec.Bytes.kmac128 (bytesOf key) (bytesOf data) out.val.length
        (bytesOf cust)).data.toList := by
  obtain ⟨s0, s, hs0, hs, ha⟩ := kmac_start_spec 168#usize (by rw [v168]; omega) (by rw [v168]; omega)
    (by rw [v168]) key cust
  obtain ⟨s1, hs1, ha1⟩ := absorb_api s _ data (by rw [v168]; omega) ha
  obtain ⟨y, hy, hyv⟩ := bit_len_spec (Slice.len out)
  obtain ⟨e, he, hE⟩ := right_encode_spec y
  obtain ⟨sl, hsl, hslv⟩ := as_slice_spec e _ hE
  obtain ⟨s2, hs2, ha2⟩ := absorb_api s1 _ sl (by rw [v168]; omega) ha1
  obtain ⟨c, o, hc, ho, hov⟩ := pad_squeeze s2 _ out (by rw [v168]; omega)
    (by rw [v168]; omega) ha2
  refine ⟨o, ?_, ?_⟩
  · unfold sp800_185.kmac128 sp800_185.Kmac128.update sp800_185.Kmac128.squeeze_into
    simp only [keccak_kmac.wipe.wipe_frames, hs0, hs, bind_ok, hs1, hy, he, hsl, hs2, sponge.Absorbing.core_mut,
      Std.uncurry_apply_pair, Std.bind_assoc, fips202.SHAKE128_RATE, hc]
    rw [← ho]
    refine congrArg (Std.bind _) (funext fun p => ?_)
    cases p
    simp only [Std.uncurry_apply_pair, bind_ok]
  · rw [hov, kmac128_hash, bytesOf_list, bytesOf_list, bytesOf_list, hslv, hyv, Slice.len_val,
      v168]

/-- KMAC256 is SP 800-185's KMAC256 on bytes, with `L = 8 * out.len()`. -/
theorem kmac256_spec (key data cust out : Slice U8) :
    ∃ out', sp800_185.kmac256 key data cust out = ok out' ∧
      out'.val.map b8 = (Keccak.Spec.Bytes.kmac256 (bytesOf key) (bytesOf data) out.val.length
        (bytesOf cust)).data.toList := by
  obtain ⟨s0, s, hs0, hs, ha⟩ := kmac_start_spec 136#usize (by rw [v136]; omega) (by rw [v136]; omega)
    (by rw [v136]) key cust
  obtain ⟨s1, hs1, ha1⟩ := absorb_api s _ data (by rw [v136]; omega) ha
  obtain ⟨y, hy, hyv⟩ := bit_len_spec (Slice.len out)
  obtain ⟨e, he, hE⟩ := right_encode_spec y
  obtain ⟨sl, hsl, hslv⟩ := as_slice_spec e _ hE
  obtain ⟨s2, hs2, ha2⟩ := absorb_api s1 _ sl (by rw [v136]; omega) ha1
  obtain ⟨c, o, hc, ho, hov⟩ := pad_squeeze s2 _ out (by rw [v136]; omega)
    (by rw [v136]; omega) ha2
  refine ⟨o, ?_, ?_⟩
  · unfold sp800_185.kmac256 sp800_185.Kmac256.update sp800_185.Kmac256.squeeze_into
    simp only [keccak_kmac.wipe.wipe_frames, hs0, hs, bind_ok, hs1, hy, he, hsl, hs2, sponge.Absorbing.core_mut,
      Std.uncurry_apply_pair, Std.bind_assoc, fips202.SHAKE256_RATE, hc]
    rw [← ho]
    refine congrArg (Std.bind _) (funext fun p => ?_)
    cases p
    simp only [Std.uncurry_apply_pair, bind_ok]
  · rw [hov, kmac256_hash, bytesOf_list, bytesOf_list, bytesOf_list, hslv, hyv, Slice.len_val,
      v136]

/-- KMACXOF128 is SP 800-185's KMACXOF128 on bytes. -/
theorem kmacxof128_spec (key data cust out : Slice U8) :
    ∃ out', sp800_185.kmacxof128 key data cust out = ok out' ∧
      out'.val.map b8 = (Keccak.Spec.Bytes.kmacxof128 (bytesOf key) (bytesOf data)
        out.val.length (bytesOf cust)).data.toList := by
  obtain ⟨s0, s, hs0, hs, ha⟩ := kmac_start_spec 168#usize (by rw [v168]; omega) (by rw [v168]; omega)
    (by rw [v168]) key cust
  obtain ⟨s1, hs1, ha1⟩ := absorb_api s _ data (by rw [v168]; omega) ha
  obtain ⟨e, he, hE⟩ := right_encode_spec 0#u128
  obtain ⟨sl, hsl, hslv⟩ := as_slice_spec e _ hE
  obtain ⟨s2, hs2, ha2⟩ := absorb_api s1 _ sl (by rw [v168]; omega) ha1
  obtain ⟨c, o, hc, ho, hov⟩ := pad_squeeze s2 _ out (by rw [v168]; omega)
    (by rw [v168]; omega) ha2
  refine ⟨o, ?_, ?_⟩
  · unfold sp800_185.kmacxof128 sp800_185.Kmac128.update sp800_185.Kmac128.squeeze_xof_into
    simp only [keccak_kmac.wipe.wipe_frames, hs0, hs, bind_ok, hs1, he, hsl, hs2, sponge.Absorbing.core_mut,
      Std.uncurry_apply_pair, Std.bind_assoc, fips202.SHAKE128_RATE, hc]
    rw [← ho]
    refine congrArg (Std.bind _) (funext fun p => ?_)
    cases p
    simp only [Std.uncurry_apply_pair, bind_ok]
  · rw [hov, kmacxof128_hash, bytesOf_list, bytesOf_list, bytesOf_list, hslv, v0_128, v168]

/-- KMACXOF256 is SP 800-185's KMACXOF256 on bytes. -/
theorem kmacxof256_spec (key data cust out : Slice U8) :
    ∃ out', sp800_185.kmacxof256 key data cust out = ok out' ∧
      out'.val.map b8 = (Keccak.Spec.Bytes.kmacxof256 (bytesOf key) (bytesOf data)
        out.val.length (bytesOf cust)).data.toList := by
  obtain ⟨s0, s, hs0, hs, ha⟩ := kmac_start_spec 136#usize (by rw [v136]; omega) (by rw [v136]; omega)
    (by rw [v136]) key cust
  obtain ⟨s1, hs1, ha1⟩ := absorb_api s _ data (by rw [v136]; omega) ha
  obtain ⟨e, he, hE⟩ := right_encode_spec 0#u128
  obtain ⟨sl, hsl, hslv⟩ := as_slice_spec e _ hE
  obtain ⟨s2, hs2, ha2⟩ := absorb_api s1 _ sl (by rw [v136]; omega) ha1
  obtain ⟨c, o, hc, ho, hov⟩ := pad_squeeze s2 _ out (by rw [v136]; omega)
    (by rw [v136]; omega) ha2
  refine ⟨o, ?_, ?_⟩
  · unfold sp800_185.kmacxof256 sp800_185.Kmac256.update sp800_185.Kmac256.squeeze_xof_into
    simp only [keccak_kmac.wipe.wipe_frames, hs0, hs, bind_ok, hs1, he, hsl, hs2, sponge.Absorbing.core_mut,
      Std.uncurry_apply_pair, Std.bind_assoc, fips202.SHAKE256_RATE, hc]
    rw [← ho]
    refine congrArg (Std.bind _) (funext fun p => ?_)
    cases p
    simp only [Std.uncurry_apply_pair, bind_ok]
  · rw [hov, kmacxof256_hash, bytesOf_list, bytesOf_list, bytesOf_list, hslv, v0_128, v136]

/-! ## The streaming types

`CShake128`, `CShake256`, `Kmac128` and `Kmac256` take the message in any number of `update`
calls. `new` leaves a state that has absorbed the function's prefix, each `update` appends its
bytes, and `finalize`, `finalize_into` and `finalize_xof` end the message as the one-call
functions do. Each reader squeeze writes the next bytes of the function's output stream. -/

/-- One squeeze from a reader `k` bytes into the stream of `M`'s hash writes bytes `k` onward, and
leaves the reader `k + out.len()` bytes in, in the continuation form of `squeeze_then`. -/
theorem squeeze_stream {β : Type} {R : Usize} (q : sponge.Squeezing R) (dom : UInt8)
    (M : List UInt8) (k : Nat) (out : Slice U8) (K : sponge.Squeezing R × Slice U8 → Result β)
    (r : Result β) (hR : 0 < R.val) (hR2 : R.val ≤ 200)
    (h : Squeezed q (Keccak.SpongeBytes.pad R.val dom (absorb R.val (zeroL, 0) M)) k)
    (hK : ∀ q' out', Squeezed q' (Keccak.SpongeBytes.pad R.val dom (absorb R.val (zeroL, 0) M))
        (k + out.val.length) →
      out'.val.map b8 = (Keccak.SpongeBytes.hash R.val dom M (k + out.val.length)).drop k →
      K (q', out') = r) :
    Aeneas.Std.bind (sponge.Squeezing.squeeze q out) K = r := by
  refine squeeze_then q _ k out K r hR hR2 h ?_
  intro q' out' hl hq hj
  refine hK q' out' hq ?_
  have e1 : out'.val.map b8 = List.ofFn (fun j : Fin out.val.length =>
      sqByte R.val (Keccak.SpongeBytes.pad R.val dom (absorb R.val (zeroL, 0) M)) 0 (k + j)) := by
    apply List.ext_getElem (by rw [List.length_map, List.length_ofFn, hl])
    intro j h1 h2
    have e := hj j (by rw [List.length_ofFn] at h2; exact h2)
    rw [List.length_map] at h1
    rw [getElem!_pos out'.val j h1] at e
    simpa only [List.getElem_map, List.getElem_ofFn] using e
  rw [e1, stream_eq R.val hR]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_ofFn, List.getElem_drop]

/-! ### cSHAKE -/

/-- The bytes a cSHAKE sponge absorbs before the message: none when `N` and `S` are both empty,
where cSHAKE is SHAKE, and `bytepad(encode_string(N) || encode_string(S), rate)` otherwise. -/
def cshakePrefix (R : Nat) (N S : Slice U8) : List UInt8 :=
  if N.val.length = 0 ∧ S.val.length = 0 then []
  else bytepadBytes (encodeStringBytes (N.val.map b8) ++ encodeStringBytes (S.val.map b8)) R

/-- The padding byte cSHAKE uses: SHAKE's when `N` and `S` are both empty. -/
def cshakeDomain (N S : Slice U8) : sponge.Domain :=
  if N.val.length = 0 ∧ S.val.length = 0 then sponge.Domain.SHAKE else sponge.Domain.CSHAKE

/-- A cSHAKE sponge for `N` and `S` that has absorbed the message bytes `M`. -/
def CShakeHas {R : Usize} (s : sponge.Absorbing R) (d : sponge.Domain) (N S : Slice U8)
    (M : List UInt8) : Prop :=
  d = cshakeDomain N S ∧ Absorbed s (cshakePrefix R.val N S ++ M)

/-- A cSHAKE reader for `N` and `S` over the message `M` that has written `k` bytes. -/
def CShakeOut {R : Usize} (q : sponge.Squeezing R) (N S : Slice U8) (M : List UInt8) (k : Nat) :
    Prop :=
  Squeezed q (Keccak.SpongeBytes.pad R.val (b8 (cshakeDomain N S))
    (absorb R.val (zeroL, 0) (cshakePrefix R.val N S ++ M))) k

theorem cshake_new_has (R : Usize) (hR : 0 < R.val) (hR2 : R.val < 200) (h8 : R.val % 8 = 0)
    (N S : Slice U8) :
    ∃ s d, sp800_185.cshake_sponge R N S = ok (s, d) ∧ CShakeHas s d N S [] := by
  obtain ⟨s, d, hs, hE, hC⟩ := cshake_sponge_spec R hR hR2 h8 N S
  refine ⟨s, d, hs, ?_⟩
  by_cases e : N.val.length = 0 ∧ S.val.length = 0
  · obtain ⟨hd, ha⟩ := hE e
    refine ⟨by rw [hd, cshakeDomain, if_pos e], ?_⟩
    rw [cshakePrefix, if_pos e]
    exact ha
  · obtain ⟨hd, ha⟩ := hC e
    refine ⟨by rw [hd, cshakeDomain, if_neg e], ?_⟩
    rw [cshakePrefix, if_neg e, List.append_nil]
    exact ha

theorem cshake_update_has {R : Usize} (s : sponge.Absorbing R) (d : sponge.Domain) (N S : Slice U8)
    (M : List UInt8) (data : Slice U8) (hR2 : R.val ≤ 200) (h : CShakeHas s d N S M) :
    ∃ s', sponge.Absorbing.absorb s data = ok s' ∧ CShakeHas s' d N S (M ++ data.val.map b8) := by
  obtain ⟨hd, ha⟩ := h
  obtain ⟨s', hs', ha'⟩ := absorb_api s _ data hR2 ha
  exact ⟨s', hs', hd, by rw [← List.append_assoc]; exact ha'⟩

theorem cshake_finalize_out {R : Usize} (s : sponge.Absorbing R) (d : sponge.Domain)
    (N S : Slice U8) (M : List UInt8) (hR2 : R.val ≤ 200) (h : CShakeHas s d N S M) :
    ∃ q, sponge.Absorbing.finalize s d = ok q ∧ CShakeOut q N S M 0 := by
  obtain ⟨hd, ha⟩ := h
  obtain ⟨q, hq, hsq⟩ := finalize_api s _ d hR2 ha
  exact ⟨q, hq, by rw [CShakeOut, ← hd]; exact hsq⟩

/-- The cSHAKE stream's model hash is the byte-level cSHAKE128. -/
theorem cshake128_stream (N S : Slice U8) (X : ByteArray) (n : Nat) :
    Keccak.SpongeBytes.hash 168 (b8 (cshakeDomain N S)) (cshakePrefix 168 N S ++ X.data.toList) n =
      (Keccak.Spec.Bytes.cshake128 X n (bytesOf N) (bytesOf S)).data.toList := by
  by_cases e : N.val.length = 0 ∧ S.val.length = 0
  · rw [cshakeDomain, cshakePrefix, if_pos e, if_pos e, List.nil_append, b8_shake,
      Keccak.Sp800185Bytes.cshake128_bytes_empty _ _ _ _ (by rw [bytesOf_size]; exact e.1)
        (by rw [bytesOf_size]; exact e.2), shake128_hash]
  · rw [cshakeDomain, cshakePrefix, if_neg e, if_neg e, b8_cshake,
      cshake128_hash _ _ _ _ (by rw [bytesOf_size, bytesOf_size]; omega), bytesOf_list,
      bytesOf_list]

/-- The cSHAKE stream's model hash is the byte-level cSHAKE256. -/
theorem cshake256_stream (N S : Slice U8) (X : ByteArray) (n : Nat) :
    Keccak.SpongeBytes.hash 136 (b8 (cshakeDomain N S)) (cshakePrefix 136 N S ++ X.data.toList) n =
      (Keccak.Spec.Bytes.cshake256 X n (bytesOf N) (bytesOf S)).data.toList := by
  by_cases e : N.val.length = 0 ∧ S.val.length = 0
  · rw [cshakeDomain, cshakePrefix, if_pos e, if_pos e, List.nil_append, b8_shake,
      Keccak.Sp800185Bytes.cshake256_bytes_empty _ _ _ _ (by rw [bytesOf_size]; exact e.1)
        (by rw [bytesOf_size]; exact e.2), shake256_hash]
  · rw [cshakeDomain, cshakePrefix, if_neg e, if_neg e, b8_cshake,
      cshake256_hash _ _ _ _ (by rw [bytesOf_size, bytesOf_size]; omega), bytesOf_list,
      bytesOf_list]

/-- `CShake128::new` has absorbed cSHAKE128's prefix for `N` and `S`, and no message. -/
theorem cshake128_new_spec (N S : Slice U8) :
    ∃ c, sp800_185.CShake128.new N S = ok c ∧ CShakeHas c.absorbing c.domain N S [] := by
  obtain ⟨s, d, hs, h⟩ := cshake_new_has 168#usize (by rw [v168]; omega) (by rw [v168]; omega)
    (by rw [v168]) N S
  exact ⟨{ absorbing := s, domain := d }, by
    simp only [keccak_kmac.wipe.wipe_frames, sp800_185.CShake128.new, hs, bind_ok, Std.uncurry_apply_pair], h⟩

/-- `CShake128::update` appends `data` to the message. -/
theorem cshake128_update_spec (c : sp800_185.CShake128) (N S : Slice U8) (M : List UInt8)
    (data : Slice U8) (h : CShakeHas c.absorbing c.domain N S M) :
    ∃ c', sp800_185.CShake128.update c data = ok c' ∧
      CShakeHas c'.absorbing c'.domain N S (M ++ data.val.map b8) := by
  obtain ⟨s', hs', h'⟩ := cshake_update_has c.absorbing c.domain N S M data
    (by rw [v168]; omega) h
  exact ⟨{ c with absorbing := s' }, by simp only [sp800_185.CShake128.update, hs', bind_ok], h'⟩

/-- `CShake128::finalize` on the message `X` returns cSHAKE128's output stream, unread. -/
theorem cshake128_finalize_spec (c : sp800_185.CShake128) (N S : Slice U8) (X : ByteArray)
    (h : CShakeHas c.absorbing c.domain N S X.data.toList) :
    ∃ q, sp800_185.CShake128.finalize c = ok q ∧ CShakeOut q N S X.data.toList 0 :=
  cshake_finalize_out c.absorbing c.domain N S _ (by rw [v168]; omega) h

/-- A cSHAKE128 reader that has written `k` bytes writes bytes `k` to `k + out.len()` of
cSHAKE128(`X`, `N`, `S`) into `out`, and has then written `k + out.len()`. -/
theorem cshake128_squeeze_spec {β : Type} (q : sponge.Squeezing 168#usize) (N S : Slice U8)
    (X : ByteArray) (k : Nat) (out : Slice U8) (K : sponge.Squeezing 168#usize × Slice U8 → Result β)
    (r : Result β) (h : CShakeOut q N S X.data.toList k)
    (hK : ∀ q' out', CShakeOut q' N S X.data.toList (k + out.val.length) →
      out'.val.map b8 = (Keccak.Spec.Bytes.cshake128 X (k + out.val.length) (bytesOf N)
        (bytesOf S)).data.toList.drop k → K (q', out') = r) :
    Aeneas.Std.bind (sponge.Squeezing.squeeze q out) K = r := by
  refine squeeze_stream q _ _ k out K r (by rw [v168]; omega) (by rw [v168]; omega) h ?_
  intro q' out' hq ho
  refine hK q' out' hq ?_
  rw [ho, v168, cshake128_stream]

/-- `CShake256::new` has absorbed cSHAKE256's prefix for `N` and `S`, and no message. -/
theorem cshake256_new_spec (N S : Slice U8) :
    ∃ c, sp800_185.CShake256.new N S = ok c ∧ CShakeHas c.absorbing c.domain N S [] := by
  obtain ⟨s, d, hs, h⟩ := cshake_new_has 136#usize (by rw [v136]; omega) (by rw [v136]; omega)
    (by rw [v136]) N S
  exact ⟨{ absorbing := s, domain := d }, by
    simp only [keccak_kmac.wipe.wipe_frames, sp800_185.CShake256.new, hs, bind_ok, Std.uncurry_apply_pair], h⟩

/-- `CShake256::update` appends `data` to the message. -/
theorem cshake256_update_spec (c : sp800_185.CShake256) (N S : Slice U8) (M : List UInt8)
    (data : Slice U8) (h : CShakeHas c.absorbing c.domain N S M) :
    ∃ c', sp800_185.CShake256.update c data = ok c' ∧
      CShakeHas c'.absorbing c'.domain N S (M ++ data.val.map b8) := by
  obtain ⟨s', hs', h'⟩ := cshake_update_has c.absorbing c.domain N S M data
    (by rw [v136]; omega) h
  exact ⟨{ c with absorbing := s' }, by simp only [sp800_185.CShake256.update, hs', bind_ok], h'⟩

/-- `CShake256::finalize` on the message `X` returns cSHAKE256's output stream, unread. -/
theorem cshake256_finalize_spec (c : sp800_185.CShake256) (N S : Slice U8) (X : ByteArray)
    (h : CShakeHas c.absorbing c.domain N S X.data.toList) :
    ∃ q, sp800_185.CShake256.finalize c = ok q ∧ CShakeOut q N S X.data.toList 0 :=
  cshake_finalize_out c.absorbing c.domain N S _ (by rw [v136]; omega) h

/-- A cSHAKE256 reader that has written `k` bytes writes bytes `k` to `k + out.len()` of
cSHAKE256(`X`, `N`, `S`) into `out`, and has then written `k + out.len()`. -/
theorem cshake256_squeeze_spec {β : Type} (q : sponge.Squeezing 136#usize) (N S : Slice U8)
    (X : ByteArray) (k : Nat) (out : Slice U8) (K : sponge.Squeezing 136#usize × Slice U8 → Result β)
    (r : Result β) (h : CShakeOut q N S X.data.toList k)
    (hK : ∀ q' out', CShakeOut q' N S X.data.toList (k + out.val.length) →
      out'.val.map b8 = (Keccak.Spec.Bytes.cshake256 X (k + out.val.length) (bytesOf N)
        (bytesOf S)).data.toList.drop k → K (q', out') = r) :
    Aeneas.Std.bind (sponge.Squeezing.squeeze q out) K = r := by
  refine squeeze_stream q _ _ k out K r (by rw [v136]; omega) (by rw [v136]; omega) h ?_
  intro q' out' hq ho
  refine hK q' out' hq ?_
  rw [ho, v136, cshake256_stream]

/-! ### KMAC -/

/-- The bytes a KMAC sponge absorbs before the message:
`bytepad(encode_string("KMAC") || encode_string(S), rate) || bytepad(encode_string(K), rate)`. -/
def kmacStart (R : Nat) (key cust : Slice U8) : List UInt8 :=
  bytepadBytes (encodeStringBytes kmacName ++ encodeStringBytes (cust.val.map b8)) R ++
    bytepadBytes (encodeStringBytes (key.val.map b8)) R

/-- A KMACXOF reader for `key` and `cust` over the message `M` that has written `k` bytes. -/
def KmacXofOut {R : Usize} (q : sponge.Squeezing R) (key cust : Slice U8) (M : List UInt8)
    (k : Nat) : Prop :=
  Squeezed q (Keccak.SpongeBytes.pad R.val 0x04
    (absorb R.val (zeroL, 0) (kmacStart R.val key cust ++ M ++ rightEncodeBytes 0))) k

/-- `Kmac128::new` has absorbed KMAC128's prefix for `key` and `cust`, and no message. -/
theorem kmac128_new_spec (key cust : Slice U8) :
    ∃ m, sp800_185.Kmac128.new key cust = ok m ∧
      Absorbed (R := 168#usize) m (kmacStart 168 key cust) := by
  obtain ⟨s0, s, hs0, hs, ha⟩ := kmac_start_spec 168#usize (by rw [v168]; omega)
    (by rw [v168]; omega) (by rw [v168]) key cust
  exact ⟨s, by simp only [keccak_kmac.wipe.wipe_frames, sp800_185.Kmac128.new, hs0, hs, bind_ok], ha⟩

/-- `Kmac128::update` appends `data` to the message. -/
theorem kmac128_update_spec (m : sp800_185.Kmac128) (M : List UInt8) (data : Slice U8)
    (h : Absorbed (R := 168#usize) m M) :
    ∃ m', sp800_185.Kmac128.update m data = ok m' ∧
      Absorbed (R := 168#usize) m' (M ++ data.val.map b8) := by
  obtain ⟨s', hs', h'⟩ := absorb_api (R := 168#usize) m M data (by rw [v168]; omega) h
  exact ⟨s', by simp only [sp800_185.Kmac128.update, hs', bind_ok], h'⟩

/-- `Kmac128::finalize_into` on the message `X` writes KMAC128(`key`, `X`, `8 * out.len()`,
`cust`). -/
theorem kmac128_finalize_into_spec (m : sp800_185.Kmac128) (key cust : Slice U8) (X : ByteArray)
    (out : Slice U8) (h : Absorbed (R := 168#usize) m (kmacStart 168 key cust ++ X.data.toList)) :
    ∃ out', sp800_185.Kmac128.finalize_into m out = ok out' ∧
      out'.val.map b8 = (Keccak.Spec.Bytes.kmac128 (bytesOf key) X out.val.length
        (bytesOf cust)).data.toList := by
  obtain ⟨y, hy, hyv⟩ := bit_len_spec (Slice.len out)
  obtain ⟨e, he, hE⟩ := right_encode_spec y
  obtain ⟨sl, hsl, hslv⟩ := as_slice_spec e _ hE
  obtain ⟨s2, hs2, ha2⟩ := absorb_api (R := 168#usize) m _ sl (by rw [v168]; omega) h
  obtain ⟨c, o, hc, ho, hov⟩ := pad_squeeze s2 _ out (by rw [v168]; omega)
    (by rw [v168]; omega) ha2
  refine ⟨o, ?_, ?_⟩
  · unfold sp800_185.Kmac128.finalize_into sp800_185.Kmac128.squeeze_into
    simp only [keccak_kmac.wipe.wipe_frames, bind_ok, hy, he, hsl, hs2, sponge.Absorbing.core_mut, Std.uncurry_apply_pair,
      Std.bind_assoc, fips202.SHAKE128_RATE, hc]
    rw [← ho]
    refine congrArg (Std.bind _) (funext fun p => ?_)
    cases p
    simp only [Std.uncurry_apply_pair, bind_ok]
  · rw [hov, kmac128_hash, bytesOf_list, bytesOf_list, hslv, hyv, Slice.len_val, v168, kmacStart]

/-- `Kmac128::finalize_xof` on the message `X` returns KMACXOF128's output stream, unread. -/
theorem kmac128_finalize_xof_spec (m : sp800_185.Kmac128) (key cust : Slice U8) (X : ByteArray)
    (h : Absorbed (R := 168#usize) m (kmacStart 168 key cust ++ X.data.toList)) :
    ∃ q, sp800_185.Kmac128.finalize_xof m = ok q ∧ KmacXofOut q key cust X.data.toList 0 := by
  obtain ⟨e, he, hE⟩ := right_encode_spec 0#u128
  obtain ⟨sl, hsl, hslv⟩ := as_slice_spec e _ hE
  obtain ⟨s2, hs2, ha2⟩ := absorb_api (R := 168#usize) m _ sl (by rw [v168]; omega) h
  obtain ⟨q, hq, hsq⟩ := finalize_api s2 _ sponge.Domain.CSHAKE (by rw [v168]; omega) ha2
  refine ⟨q, by simp only [keccak_kmac.wipe.wipe_frames, sp800_185.Kmac128.finalize_xof, he, hsl, hs2, hq, bind_ok], ?_⟩
  rw [b8_cshake, hslv, v0_128] at hsq
  rw [KmacXofOut, v168]
  rw [v168] at hsq
  exact hsq

/-- A KMACXOF128 reader that has written `k` bytes writes bytes `k` to `k + out.len()` of
KMACXOF128(`key`, `X`, `cust`) into `out`, and has then written `k + out.len()`. -/
theorem kmac128_squeeze_spec {β : Type} (q : sponge.Squeezing 168#usize) (key cust : Slice U8)
    (X : ByteArray) (k : Nat) (out : Slice U8) (K : sponge.Squeezing 168#usize × Slice U8 → Result β)
    (r : Result β) (h : KmacXofOut q key cust X.data.toList k)
    (hK : ∀ q' out', KmacXofOut q' key cust X.data.toList (k + out.val.length) →
      out'.val.map b8 = (Keccak.Spec.Bytes.kmacxof128 (bytesOf key) X (k + out.val.length)
        (bytesOf cust)).data.toList.drop k → K (q', out') = r) :
    Aeneas.Std.bind (sponge.Squeezing.squeeze q out) K = r := by
  refine squeeze_stream q _ _ k out K r (by rw [v168]; omega) (by rw [v168]; omega) h ?_
  intro q' out' hq ho
  refine hK q' out' hq ?_
  rw [ho, kmacxof128_hash, bytesOf_list, bytesOf_list, v168, kmacStart]

/-- `Kmac256::new` has absorbed KMAC256's prefix for `key` and `cust`, and no message. -/
theorem kmac256_new_spec (key cust : Slice U8) :
    ∃ m, sp800_185.Kmac256.new key cust = ok m ∧
      Absorbed (R := 136#usize) m (kmacStart 136 key cust) := by
  obtain ⟨s0, s, hs0, hs, ha⟩ := kmac_start_spec 136#usize (by rw [v136]; omega)
    (by rw [v136]; omega) (by rw [v136]) key cust
  exact ⟨s, by simp only [keccak_kmac.wipe.wipe_frames, sp800_185.Kmac256.new, hs0, hs, bind_ok], ha⟩

/-- `Kmac256::update` appends `data` to the message. -/
theorem kmac256_update_spec (m : sp800_185.Kmac256) (M : List UInt8) (data : Slice U8)
    (h : Absorbed (R := 136#usize) m M) :
    ∃ m', sp800_185.Kmac256.update m data = ok m' ∧
      Absorbed (R := 136#usize) m' (M ++ data.val.map b8) := by
  obtain ⟨s', hs', h'⟩ := absorb_api (R := 136#usize) m M data (by rw [v136]; omega) h
  exact ⟨s', by simp only [sp800_185.Kmac256.update, hs', bind_ok], h'⟩

/-- `Kmac256::finalize_into` on the message `X` writes KMAC256(`key`, `X`, `8 * out.len()`,
`cust`). -/
theorem kmac256_finalize_into_spec (m : sp800_185.Kmac256) (key cust : Slice U8) (X : ByteArray)
    (out : Slice U8) (h : Absorbed (R := 136#usize) m (kmacStart 136 key cust ++ X.data.toList)) :
    ∃ out', sp800_185.Kmac256.finalize_into m out = ok out' ∧
      out'.val.map b8 = (Keccak.Spec.Bytes.kmac256 (bytesOf key) X out.val.length
        (bytesOf cust)).data.toList := by
  obtain ⟨y, hy, hyv⟩ := bit_len_spec (Slice.len out)
  obtain ⟨e, he, hE⟩ := right_encode_spec y
  obtain ⟨sl, hsl, hslv⟩ := as_slice_spec e _ hE
  obtain ⟨s2, hs2, ha2⟩ := absorb_api (R := 136#usize) m _ sl (by rw [v136]; omega) h
  obtain ⟨c, o, hc, ho, hov⟩ := pad_squeeze s2 _ out (by rw [v136]; omega)
    (by rw [v136]; omega) ha2
  refine ⟨o, ?_, ?_⟩
  · unfold sp800_185.Kmac256.finalize_into sp800_185.Kmac256.squeeze_into
    simp only [keccak_kmac.wipe.wipe_frames, bind_ok, hy, he, hsl, hs2, sponge.Absorbing.core_mut, Std.uncurry_apply_pair,
      Std.bind_assoc, fips202.SHAKE256_RATE, hc]
    rw [← ho]
    refine congrArg (Std.bind _) (funext fun p => ?_)
    cases p
    simp only [Std.uncurry_apply_pair, bind_ok]
  · rw [hov, kmac256_hash, bytesOf_list, bytesOf_list, hslv, hyv, Slice.len_val, v136, kmacStart]

/-- `Kmac256::finalize_xof` on the message `X` returns KMACXOF256's output stream, unread. -/
theorem kmac256_finalize_xof_spec (m : sp800_185.Kmac256) (key cust : Slice U8) (X : ByteArray)
    (h : Absorbed (R := 136#usize) m (kmacStart 136 key cust ++ X.data.toList)) :
    ∃ q, sp800_185.Kmac256.finalize_xof m = ok q ∧ KmacXofOut q key cust X.data.toList 0 := by
  obtain ⟨e, he, hE⟩ := right_encode_spec 0#u128
  obtain ⟨sl, hsl, hslv⟩ := as_slice_spec e _ hE
  obtain ⟨s2, hs2, ha2⟩ := absorb_api (R := 136#usize) m _ sl (by rw [v136]; omega) h
  obtain ⟨q, hq, hsq⟩ := finalize_api s2 _ sponge.Domain.CSHAKE (by rw [v136]; omega) ha2
  refine ⟨q, by simp only [keccak_kmac.wipe.wipe_frames, sp800_185.Kmac256.finalize_xof, he, hsl, hs2, hq, bind_ok], ?_⟩
  rw [b8_cshake, hslv, v0_128] at hsq
  rw [KmacXofOut, v136]
  rw [v136] at hsq
  exact hsq

/-- A KMACXOF256 reader that has written `k` bytes writes bytes `k` to `k + out.len()` of
KMACXOF256(`key`, `X`, `cust`) into `out`, and has then written `k + out.len()`. -/
theorem kmac256_squeeze_spec {β : Type} (q : sponge.Squeezing 136#usize) (key cust : Slice U8)
    (X : ByteArray) (k : Nat) (out : Slice U8) (K : sponge.Squeezing 136#usize × Slice U8 → Result β)
    (r : Result β) (h : KmacXofOut q key cust X.data.toList k)
    (hK : ∀ q' out', KmacXofOut q' key cust X.data.toList (k + out.val.length) →
      out'.val.map b8 = (Keccak.Spec.Bytes.kmacxof256 (bytesOf key) X (k + out.val.length)
        (bytesOf cust)).data.toList.drop k → K (q', out') = r) :
    Aeneas.Std.bind (sponge.Squeezing.squeeze q out) K = r := by
  refine squeeze_stream q _ _ k out K r (by rw [v136]; omega) (by rw [v136]; omega) h ?_
  intro q' out' hq ho
  refine hK q' out' hq ?_
  rw [ho, kmacxof256_hash, bytesOf_list, bytesOf_list, v136, kmacStart]

end keccak_kmac.Sp800185
