import AnonRpcNox.Proofs.Basic
open Aeneas Aeneas.Std Result ControlFlow

/-!
The bincode layer. The format is upstream Nox's payload codec, bincode with fixed-width integers:
an integer is its little-endian octets at its full width, a length is a `u64`, a `bool` is one
octet 0 or 1, an `Option` is a tag octet 0 or 1 then the value, an enum variant is a `u32` index,
and octets or a string are a length then the octets. `le` is the little-endian octets of a scalar,
from the bit-vector library, not from this crate.
-/

namespace AnonRpcNox.Bincode
open anon_rpc_nox

/-- The little-endian octets of `x` at its full width. -/
def le {ty : UScalarTy} (x : UScalar ty) : List Std.U8 := x.bv.toLEBytes.map UScalar.mk

/-- The encoding of a length. -/
def encLen (n : Nat) : List Std.U8 := le (⟨BitVec.ofNat _ n⟩ : Std.U64)

/-- The encoding of octets: their length, then the octets. -/
def encBytes (b : List Std.U8) : List Std.U8 := encLen b.length ++ b

/-- The encoding of a `bool`. -/
def encBool (b : Bool) : List Std.U8 := [if b then 1#u8 else 0#u8]

theorem le_length {ty : UScalarTy} (x : UScalar ty) : (le x).length = ty.numBits / 8 := by
  simp only [le, List.length_map, BitVec.toLEBytes_length]
  cases ty <;> simp [UScalarTy.numBits] <;>
    rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem encLen_length (n : Nat) : (encLen n).length = 8 := by
  simp [encLen, le_length]

theorem clone_u8 : ∀ x ∈ (l : List Std.U8), core.clone.CloneU8.clone x = ok x := by
  intro x _; rfl

theorem extend_spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.val.length + s.val.length ≤ Std.Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ v' => v'.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [alloc.vec.Vec.length, Slice.length, h, _root_.dite_true]
  step with List.clone_spec
  simp_all

theorem put_u8_spec (out : alloc.vec.Vec Std.U8) (v : Std.U8)
    (h : out.val.length + 1 ≤ Std.Usize.max) :
    bincode.put_u8 out v ⦃ o => o.val = out.val ++ [v] ⦄ := by
  unfold bincode.put_u8
  step
  simp_all

theorem put_bool_spec (out : alloc.vec.Vec Std.U8) (v : Bool)
    (h : out.val.length + 1 ≤ Std.Usize.max) :
    bincode.put_bool out v ⦃ o => o.val = out.val ++ encBool v ⦄ := by
  unfold bincode.put_bool
  simp only [lift, bind_ok]
  step
  simp_all [encBool, core.convert.num.FromU8Bool.from]

theorem put_u16_spec (out : alloc.vec.Vec Std.U8) (v : Std.U16)
    (h : out.val.length + 2 ≤ Std.Usize.max) :
    bincode.put_u16 out v ⦃ o => o.val = out.val ++ le v ⦄ := by
  unfold bincode.put_u16
  step
  simp only [lift, bind_ok]
  step with extend_spec
  simp_all [Array.to_slice]
  rfl

theorem put_u32_spec (out : alloc.vec.Vec Std.U8) (v : Std.U32)
    (h : out.val.length + 4 ≤ Std.Usize.max) :
    bincode.put_u32 out v ⦃ o => o.val = out.val ++ le v ⦄ := by
  unfold bincode.put_u32
  step
  simp only [lift, bind_ok]
  step with extend_spec
  simp_all [Array.to_slice]
  rfl

theorem put_u64_spec (out : alloc.vec.Vec Std.U8) (v : Std.U64)
    (h : out.val.length + 8 ≤ Std.Usize.max) :
    bincode.put_u64 out v ⦃ o => o.val = out.val ++ le v ⦄ := by
  unfold bincode.put_u64
  step
  simp only [lift, bind_ok]
  step with extend_spec
  simp_all [Array.to_slice]
  rfl

theorem cast_u64 (n : Std.Usize) : UScalar.cast .U64 n = (⟨BitVec.ofNat _ n.val⟩ : Std.U64) := by
  rw [UScalar.eq_equiv]
  rw [Basic.u64_of_usize_val]
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have := n.hBounds
  rcases System.Platform.numBits_eq with h | h <;>
    simp [Std.Usize.max, Usize.numBits, h] at * <;> omega

theorem put_len_spec (out : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (h : out.val.length + 8 ≤ Std.Usize.max) :
    bincode.put_len out n ⦃ o => o.val = out.val ++ encLen n.val ⦄ := by
  unfold bincode.put_len
  simp only [lift, bind_ok, cast_u64]
  exact put_u64_spec out _ h

theorem put_bytes_spec (out : alloc.vec.Vec Std.U8) (b : Slice Std.U8)
    (h : out.val.length + 8 + b.val.length ≤ Std.Usize.max) :
    bincode.put_bytes out b ⦃ o => o.val = out.val ++ encBytes b.val ⦄ := by
  unfold bincode.put_bytes
  step with put_len_spec
  step with extend_spec
  · simp only [o_post, List.length_append, encLen_length]; omega
  simp_all [encBytes, Slice.len_val]

/-- `r'` is `r` with some octets read off the front: a reader never reads past its input. -/
def Adv (r r' : bincode.Reader) : Prop := ∃ k, r'.rest.val = r.rest.val.drop k

theorem adv_refl (r : bincode.Reader) : Adv r r := ⟨0, by simp⟩

theorem adv_trans {a b c : bincode.Reader} (h1 : Adv a b) (h2 : Adv b c) : Adv a c := by
  obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2
  exact ⟨i + j, by rw [hj, hi, List.drop_drop, Nat.add_comm]⟩

theorem take_spec (r : bincode.Reader) (n : Std.Usize) :
    bincode.Reader.take r n ⦃ p =>
      Adv r p.2 ∧
      (n.val ≤ r.rest.val.length → ∃ h : Slice Std.U8, p.1 = .Ok h ∧
        h.val = r.rest.val.take n.val ∧ p.2.rest.val = r.rest.val.drop n.val) ∧
      (r.rest.val.length < n.val → p.1 = .Err .Short) ⦄ := by
  unfold bincode.Reader.take
  dsimp only
  split
  · rename_i hgt
    have : r.rest.val.length < n.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨adv_refl r, fun h => by omega, fun _ => trivial⟩
  · rename_i hle
    have hle' : n.val ≤ r.rest.length := by scalar_tac
    step
    refine ⟨⟨n.val, head_post3⟩, fun _ => ⟨_, rfl, head_post2, head_post3⟩, fun h => by
      simp only [Slice.length] at hle'; omega⟩

theorem array_spec (N : Std.Usize) (r : bincode.Reader) :
    bincode.Reader.array N r ⦃ p =>
      Adv r p.2 ∧
      (N.val ≤ r.rest.val.length → ∃ a : Std.Array Std.U8 N, p.1 = .Ok a ∧
        a.val = r.rest.val.take N.val ∧ p.2.rest.val = r.rest.val.drop N.val) ∧
      (r.rest.val.length < N.val → p.1 = .Err .Short) ⦄ := by
  unfold bincode.Reader.array
  step
  apply WP.spec_bind (take_spec r N)
  rintro ⟨res, r1⟩ ⟨hadv, hok, hshort⟩
  simp only at hadv hok hshort
  by_cases hN : N.val ≤ r.rest.val.length
  · obtain ⟨h, rfl, hv, hr⟩ := hok hN
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step
    refine ⟨hadv, fun _ => ⟨_, rfl, ?_, hr⟩, fun h => by omega⟩
    simp_all
  · obtain rfl := hshort (by omega)
    simp [hadv]
    omega

theorem u8_spec (r : bincode.Reader) :
    bincode.Reader.u8 r ⦃ p =>
      Adv r p.2 ∧
      (∀ b t, r.rest.val = b :: t → p.1 = .Ok b ∧ p.2.rest.val = t) ∧
      (r.rest.val = [] → p.1 = .Err .Short) ⦄ := by
  unfold bincode.Reader.u8
  apply WP.spec_bind (array_spec 1#usize r)
  rintro ⟨res, r1⟩ ⟨hadv, hok, hshort⟩
  simp only at hadv hok hshort
  cases hrest : r.rest.val with
  | nil =>
    obtain rfl := hshort (by simp [hrest])
    simp [hadv]
  | cons b t =>
    obtain ⟨a, rfl, hv, hr⟩ := hok (by simp [hrest])
    simp
    rw [hrest] at hv hr
    have h1 : (1#usize : Std.Usize).val = 1 := by simp
    rw [h1] at hv hr
    step
    refine ⟨hadv, ?_, by simpa using hr⟩
    simp [i_post, hv]

theorem cast_from_le {w : Nat} (hw : w % 8 = 0) (x : BitVec w) (l : List Byte)
    (hl : l = x.toLEBytes) (hc : 8 * l.length = w) : BitVec.cast hc (BitVec.fromLEBytes l) = x := by
  subst hl
  rw [BitVec.fromLEBytes_toLEBytes hw]
  simp

theorem map_bv_le {ty : UScalarTy} (x : UScalar ty) : (le x).map U8.bv = x.bv.toLEBytes := by
  simp [le, Function.comp_def, U8.bv]

theorem from_le_u16 (a : Std.Array Std.U8 2#usize) (v : Std.U16) (h : a.val = le v) :
    core.num.U16.from_le_bytes a = v := by
  rw [UScalar.eq_equiv_bv_eq]
  exact cast_from_le (by simp) _ _ (by rw [h, map_bv_le]) (by simp)

theorem from_le_u32 (a : Std.Array Std.U8 4#usize) (v : Std.U32) (h : a.val = le v) :
    core.num.U32.from_le_bytes a = v := by
  rw [UScalar.eq_equiv_bv_eq]
  exact cast_from_le (by simp) _ _ (by rw [h, map_bv_le]) (by simp)

theorem from_le_u64 (a : Std.Array Std.U8 8#usize) (v : Std.U64) (h : a.val = le v) :
    core.num.U64.from_le_bytes a = v := by
  rw [UScalar.eq_equiv_bv_eq]
  exact cast_from_le (by simp) _ _ (by rw [h, map_bv_le]) (by simp)

theorem u16_spec (r : bincode.Reader) :
    bincode.Reader.u16 r ⦃ p =>
      Adv r p.2 ∧
      (∀ (v : Std.U16) t, r.rest.val = le v ++ t → p.1 = .Ok v ∧ p.2.rest.val = t) ∧
      (2 ≤ r.rest.val.length → ∃ v : Std.U16, p.1 = .Ok v ∧ p.2.rest.val = r.rest.val.drop 2) ∧
      (r.rest.val.length < 2 → p.1 = .Err .Short) ⦄ := by
  unfold bincode.Reader.u16
  apply WP.spec_bind (array_spec 2#usize r)
  rintro ⟨res, r1⟩ ⟨hadv, hok, hshort⟩
  simp only at hadv hok hshort
  have h2 : (2#usize : Std.Usize).val = 2 := by simp
  rw [h2] at hok hshort
  by_cases hN : 2 ≤ r.rest.val.length
  · obtain ⟨a, rfl, hv, hr⟩ := hok hN
    simp only [lift]
    simp
    refine ⟨hadv, fun v t h => ⟨?_, ?_⟩, fun _ => hr, by omega⟩
    · apply from_le_u16
      rw [hv, h, List.take_left' (by rw [le_length]; rfl)]
    · rw [hr, h, List.drop_left' (by rw [le_length]; rfl)]
  · obtain rfl := hshort (by omega)
    simp [hadv]
    refine ⟨fun v t h => ?_, by omega⟩
    have := congrArg List.length h
    simp only [List.length_append, le_length] at this
    simp at this
    omega

theorem u32_spec (r : bincode.Reader) :
    bincode.Reader.u32 r ⦃ p =>
      Adv r p.2 ∧
      (∀ (v : Std.U32) t, r.rest.val = le v ++ t → p.1 = .Ok v ∧ p.2.rest.val = t) ∧
      (4 ≤ r.rest.val.length → ∃ v : Std.U32, p.1 = .Ok v ∧ p.2.rest.val = r.rest.val.drop 4) ∧
      (r.rest.val.length < 4 → p.1 = .Err .Short) ⦄ := by
  unfold bincode.Reader.u32
  apply WP.spec_bind (array_spec 4#usize r)
  rintro ⟨res, r1⟩ ⟨hadv, hok, hshort⟩
  simp only at hadv hok hshort
  have h4 : (4#usize : Std.Usize).val = 4 := by simp
  rw [h4] at hok hshort
  by_cases hN : 4 ≤ r.rest.val.length
  · obtain ⟨a, rfl, hv, hr⟩ := hok hN
    simp only [lift]
    simp
    refine ⟨hadv, fun v t h => ⟨?_, ?_⟩, fun _ => hr, by omega⟩
    · apply from_le_u32
      rw [hv, h, List.take_left' (by rw [le_length]; rfl)]
    · rw [hr, h, List.drop_left' (by rw [le_length]; rfl)]
  · obtain rfl := hshort (by omega)
    simp [hadv]
    refine ⟨fun v t h => ?_, by omega⟩
    have := congrArg List.length h
    simp only [List.length_append, le_length] at this
    simp at this
    omega

theorem u64_spec (r : bincode.Reader) :
    bincode.Reader.u64 r ⦃ p =>
      Adv r p.2 ∧
      (∀ (v : Std.U64) t, r.rest.val = le v ++ t → p.1 = .Ok v ∧ p.2.rest.val = t) ∧
      (8 ≤ r.rest.val.length → ∃ v : Std.U64, p.1 = .Ok v ∧ p.2.rest.val = r.rest.val.drop 8) ∧
      (r.rest.val.length < 8 → p.1 = .Err .Short) ⦄ := by
  unfold bincode.Reader.u64
  apply WP.spec_bind (array_spec 8#usize r)
  rintro ⟨res, r1⟩ ⟨hadv, hok, hshort⟩
  simp only at hadv hok hshort
  have h8 : (8#usize : Std.Usize).val = 8 := by simp
  rw [h8] at hok hshort
  by_cases hN : 8 ≤ r.rest.val.length
  · obtain ⟨a, rfl, hv, hr⟩ := hok hN
    simp only [lift]
    simp
    refine ⟨hadv, fun v t h => ⟨?_, ?_⟩, fun _ => hr, by omega⟩
    · apply from_le_u64
      rw [hv, h, List.take_left' (by rw [le_length]; rfl)]
    · rw [hr, h, List.drop_left' (by rw [le_length]; rfl)]
  · obtain rfl := hshort (by omega)
    simp [hadv]
    refine ⟨fun v t h => ?_, by omega⟩
    have := congrArg List.length h
    simp only [List.length_append, le_length] at this
    simp at this
    omega

theorem bool_spec (r : bincode.Reader) :
    bincode.Reader.bool r ⦃ p =>
      Adv r p.2 ∧
      (∀ b t, r.rest.val = encBool b ++ t → p.1 = .Ok b ∧ p.2.rest.val = t) ∧
      (r.rest.val = [] → p.1 = .Err .Short) ⦄ := by
  unfold bincode.Reader.bool
  apply WP.spec_bind (u8_spec r)
  rintro ⟨res, r1⟩ ⟨hadv, hok, hshort⟩
  simp only at hadv hok hshort
  cases hrest : r.rest.val with
  | nil =>
    obtain rfl := hshort hrest
    simp [hadv, encBool]
  | cons x t =>
    obtain ⟨rfl, hr⟩ := hok x t hrest
    simp [hadv, hr, encBool]
    split
    · simp only [WP.spec_ok]
      exact ⟨hadv, fun _ => ⟨trivial, hr⟩, by simp [UScalar.val]⟩
    · simp only [WP.spec_ok]
      exact ⟨hadv, by simp [UScalar.val], fun _ => ⟨trivial, hr⟩⟩
    · rename_i hne0 hne1
      simp only [WP.spec_ok]
      refine ⟨hadv, fun h => (hne0 ?_).elim, fun h => (hne1 ?_).elim⟩ <;>
        rw [UScalar.eq_equiv] <;> simp [h, UScalar.val]

theorem option_spec (r : bincode.Reader) :
    bincode.Reader.option r ⦃ p =>
      Adv r p.2 ∧
      (∀ b t, r.rest.val = encBool b ++ t → p.1 = .Ok b ∧ p.2.rest.val = t) ∧
      (r.rest.val = [] → p.1 = .Err .Short) ⦄ := by
  unfold bincode.Reader.option
  apply WP.spec_bind (u8_spec r)
  rintro ⟨res, r1⟩ ⟨hadv, hok, hshort⟩
  simp only at hadv hok hshort
  cases hrest : r.rest.val with
  | nil =>
    obtain rfl := hshort hrest
    simp [hadv, encBool]
  | cons x t =>
    obtain ⟨rfl, hr⟩ := hok x t hrest
    simp [hadv, hr, encBool]
    split
    · simp only [WP.spec_ok]
      exact ⟨hadv, fun _ => ⟨trivial, hr⟩, by simp [UScalar.val]⟩
    · simp only [WP.spec_ok]
      exact ⟨hadv, by simp [UScalar.val], fun _ => ⟨trivial, hr⟩⟩
    · rename_i hne0 hne1
      simp only [WP.spec_ok]
      refine ⟨hadv, fun h => (hne0 ?_).elim, fun h => (hne1 ?_).elim⟩ <;>
        rw [UScalar.eq_equiv] <;> simp [h, UScalar.val]

theorem variant_spec (r : bincode.Reader) (count : Std.U32) :
    bincode.Reader.variant r count ⦃ p =>
      Adv r p.2 ∧
      (∀ (v : Std.U32) t, r.rest.val = le v ++ t →
        (v.val < count.val → p.1 = .Ok v ∧ p.2.rest.val = t) ∧
        (count.val ≤ v.val → p.1 = .Err .Tag)) ∧
      (r.rest.val.length < 4 → p.1 = .Err .Short) ⦄ := by
  unfold bincode.Reader.variant
  apply WP.spec_bind (u32_spec r)
  rintro ⟨res, r1⟩ ⟨hadv, hok, hex, hshort⟩
  simp only at hadv hok hex hshort
  by_cases hN : 4 ≤ r.rest.val.length
  · obtain ⟨v, rfl, hr⟩ := hex hN
    simp
    split
    · rename_i hge
      simp only [WP.spec_ok]
      refine ⟨hadv, fun v' t h => ?_, fun h => by omega⟩
      obtain ⟨hv, _⟩ := hok v' t h
      simp only [core.result.Result.Ok.injEq] at hv; subst hv
      exact ⟨fun hlt => by omega, fun _ => by simp⟩
    · rename_i hlt
      simp only [WP.spec_ok]
      refine ⟨hadv, fun v' t h => ?_, fun h => by omega⟩
      obtain ⟨hv, ht⟩ := hok v' t h
      simp only [core.result.Result.Ok.injEq] at hv; subst hv
      exact ⟨fun _ => ⟨rfl, ht⟩, fun hge => by omega⟩
  · obtain rfl := hshort (by omega)
    simp [hadv]
    intro v t h
    exfalso
    have := congrArg List.length h
    simp only [List.length_append, le_length] at this
    simp at this
    omega

theorem length_spec (r : bincode.Reader) :
    bincode.Reader.length r ⦃ p =>
      Adv r p.2 ∧
      (∀ (v : Std.U64) t, r.rest.val = le v ++ t →
        (v.val ≤ t.length → ∃ n : Std.Usize, p.1 = .Ok n ∧ n.val = v.val ∧ p.2.rest.val = t) ∧
        (t.length < v.val → ∃ e, p.1 = .Err e)) ∧
      (∀ n : Std.Usize, p.1 = .Ok n → n.val ≤ p.2.rest.val.length) ⦄ := by
  unfold bincode.Reader.length
  apply WP.spec_bind (u64_spec r)
  rintro ⟨res, r1⟩ ⟨hadv, hok, hex, hshort⟩
  simp only at hadv hok hex hshort
  by_cases hN : 8 ≤ r.rest.val.length
  · obtain ⟨v, rfl, hr⟩ := hex hN
    by_cases hv : v.val ≤ Std.Usize.max
    · simp [Basic.usize_of_u64 v hv, core.result.Result.map_err]
      split
      · rename_i hgt
        simp only [WP.spec_ok]
        refine ⟨hadv, fun v' t h => ?_, by simp⟩
        obtain ⟨hv', ht⟩ := hok v' t h
        simp only [core.result.Result.Ok.injEq] at hv'; subst hv'
        exact ⟨fun hle => by subst ht; omega, fun _ => ⟨_, rfl⟩⟩
      · rename_i hle
        simp only [WP.spec_ok]
        refine ⟨hadv, fun v' t h => ?_, fun n hn => ?_⟩
        · obtain ⟨hv', ht⟩ := hok v' t h
          simp only [core.result.Result.Ok.injEq] at hv'; subst hv'
          exact ⟨fun _ => ⟨_, rfl, by simp [Std.Usize.ofNatCore, UScalar.ofNatCore_val_eq], ht⟩,
            fun hlt => by subst ht; omega⟩
        · simp only [core.result.Result.Ok.injEq] at hn; subst hn
          simp only [Std.Usize.ofNatCore, UScalar.ofNatCore_val_eq]; omega
    · obtain ⟨e, he⟩ := Basic.usize_of_u64_big v (by omega)
      simp [he, core.result.Result.map_err,
        bincode.Reader.length.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorDecodeError.call_once]
      refine ⟨hadv, fun v' t h => ?_⟩
      obtain ⟨hv', ht⟩ := hok v' t h
      simp only [core.result.Result.Ok.injEq] at hv'; subst hv'
      have : t.length ≤ Std.Usize.max := by
        have := r.rest.property; rw [h] at this; simp [encBytes] at this; omega
      omega
  · obtain rfl := hshort (by omega)
    simp [hadv]
    intro v t h
    exfalso
    have := congrArg List.length h
    simp only [List.length_append, le_length] at this
    simp at this
    omega

theorem encLen_val (n : Nat) (h : n < 2 ^ 64) :
    ((⟨BitVec.ofNat _ n⟩ : Std.U64) : Std.U64).val = n := by
  simp only [UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simpa using h)

theorem len_lt_u64 (l : List Std.U8) (h : l.length ≤ Std.Usize.max) : l.length < 2 ^ 64 := by
  have : Std.Usize.max < 2 ^ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Std.Usize.max, Usize.numBits, h]
  omega

theorem bytes_spec (r : bincode.Reader) :
    bincode.Reader.bytes r ⦃ p =>
      Adv r p.2 ∧
      (∀ b t, r.rest.val = encBytes b ++ t →
        ∃ s : Slice Std.U8, p.1 = .Ok s ∧ s.val = b ∧ p.2.rest.val = t) ∧
      (∀ (v : Std.U64) t, r.rest.val = le v ++ t → t.length < v.val → ∃ e, p.1 = .Err e) ⦄ := by
  unfold bincode.Reader.bytes
  apply WP.spec_bind (length_spec r)
  rintro ⟨res, r1⟩ ⟨hadv, hex, hn⟩
  simp only at hadv hex hn
  cases res with
  | Ok n =>
    simp
    apply WP.spec_mono (take_spec r1 n)
    rintro ⟨res2, r2⟩ ⟨hadv2, hok2, _⟩
    simp only at hadv2 hok2
    obtain ⟨s, rfl, hs, hr⟩ := hok2 (hn n rfl)
    refine ⟨adv_trans hadv hadv2, fun b t h => ?_, fun v t h hlt => ?_⟩
    · have hb : b.length ≤ Std.Usize.max := by
        have := r.rest.property; rw [h] at this; simp [encBytes] at this; omega
      have hv := encLen_val b.length (len_lt_u64 b hb)
      obtain ⟨hle, _⟩ := hex (⟨BitVec.ofNat _ b.length⟩ : Std.U64) (b ++ t)
        (by rw [h, encBytes, encLen, List.append_assoc])
      obtain ⟨n', hn', hnv, hrt⟩ := hle (by rw [hv]; simp)
      simp only [core.result.Result.Ok.injEq] at hn'; subst hn'
      rw [hv] at hnv
      refine ⟨s, rfl, ?_, ?_⟩
      · rw [hs, hrt, hnv, List.take_left' rfl]
      · rw [hr, hrt, hnv, List.drop_left' rfl]
    · obtain ⟨_, hgt⟩ := hex v t h
      obtain ⟨e, he⟩ := hgt hlt
      cases he
  | Err e =>
    simp [hadv]
    intro b t h
    have hb : b.length ≤ Std.Usize.max := by
      have := r.rest.property; rw [h] at this; simp [encBytes] at this; omega
    have hv := encLen_val b.length (len_lt_u64 b hb)
    obtain ⟨hle, _⟩ := hex (⟨BitVec.ofNat _ b.length⟩ : Std.U64) (b ++ t)
        (by rw [h, encBytes, encLen, List.append_assoc])
    obtain ⟨n', hn', _⟩ := hle (by rw [hv]; simp)
    cases hn'

/-- A string's encoding: the length of its UTF-8 octets, then the octets. -/
def encString (str : String) : List Std.U8 := encBytes (anon_rpc_nox.stringOctets str)

theorem octets_of_string (sl : Slice Std.U8) (str : String)
    (h : sl.val = anon_rpc_nox.stringOctets str) : anon_rpc_nox.octets sl = str.toByteArray := by
  unfold anon_rpc_nox.octets
  rw [h]
  unfold anon_rpc_nox.stringOctets
  rw [List.map_map]
  have : ((fun b : Std.U8 => UInt8.ofBitVec b.bv) ∘ fun b : UInt8 => (⟨b.toBitVec⟩ : Std.U8)) = id := by
    funext b; rfl
  rw [this, List.map_id]

theorem string_spec (r : bincode.Reader) :
    bincode.Reader.string r ⦃ p =>
      Adv r p.2 ∧
      (∀ str t, r.rest.val = encString str ++ t → p.1 = .Ok str ∧ p.2.rest.val = t) ∧
      (∀ (v : Std.U64) t, r.rest.val = le v ++ t → t.length < v.val → ∃ e, p.1 = .Err e) ⦄ := by
  unfold bincode.Reader.string
  apply WP.spec_bind (bytes_spec r)
  rintro ⟨res, r1⟩ ⟨hadv, hok, href⟩
  simp only at hadv hok href
  cases res with
  | Ok sl =>
    by_cases hu : (anon_rpc_nox.octets sl).IsValidUTF8
    · simp [core.str.converts.from_utf8, hu, core.result.Result.map_err,
        alloc.string.String.Insts.CoreConvertFromShared0Str.from]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hu, _root_.dite_true,
        WP.spec_ok]
      refine ⟨hadv, fun str t h => ?_, fun v t h hlt => ?_⟩
      · obtain ⟨s', hs', hv, ht⟩ := hok _ t h
        simp only [core.result.Result.Ok.injEq] at hs'; subst hs'
        refine ⟨?_, ht⟩
        have ho := octets_of_string _ str hv
        cases str
        simp only [ho]
      · obtain ⟨e, he⟩ := href v t h hlt
        cases he
    · simp [core.str.converts.from_utf8, hu, core.result.Result.map_err,
        bincode.Reader.string.closure.Insts.CoreOpsFunctionFnOnceTupleUtf8ErrorDecodeError.call_once]
      refine ⟨hadv, fun str t h => ?_⟩
      obtain ⟨s', hs', hv, ht⟩ := hok _ t h
      simp only [core.result.Result.Ok.injEq] at hs'; subst hs'
      exact hu (by rw [octets_of_string _ str hv]; exact str.isValidUTF8)
  | Err e =>
    simp [hadv]
    intro str t h
    obtain ⟨s', hs', _⟩ := hok _ t h
    cases hs'

theorem or_zero (a b : Std.U8) : (a ||| b) = 0#u8 ↔ a = 0#u8 ∧ b = 0#u8 := by
  simp only [UScalar.eq_equiv_bv_eq]
  exact BitVec.or_eq_zero_iff

theorem all_zero_spec (b : Slice Std.U8) :
    bincode.all_zero b ⦃ r => (r = true ↔ ∀ x ∈ b.val, x = 0#u8) ⦄ := by
  unfold bincode.all_zero bincode.all_zero_loop
  apply WP.spec_bind (Pₘ := fun seen => (seen = 0#u8 ↔ ∀ x ∈ b.val, x = 0#u8))
  · apply loop.spec_decr_nat (fun p : Std.U8 × Std.Usize => b.length - p.2.val)
      (fun p => p.2.val ≤ b.length ∧ (p.1 = 0#u8 ↔ ∀ x ∈ b.val.take p.2.val, x = 0#u8))
    · rintro ⟨seen, i⟩ ⟨hi, hs⟩
      simp only at hi hs
      unfold bincode.all_zero_loop.body
      simp only
      split
      · rename_i hlt
        have hlt' : i.val < b.length := by scalar_tac
        simp [Basic.get_usize, hlt']
        step
        have e : b.length = b.val.length := rfl
        refine ⟨by omega, ?_, by omega⟩
        rw [or_zero, hs, at1_post, List.take_succ_eq_append_getElem (by simpa using hlt')]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩ x (hx | rfl)
          · exact h1 x hx
          · exact h2
        · intro h
          exact ⟨fun x hx => h x (Or.inl hx), h _ (Or.inr rfl)⟩
      · rename_i hge
        simp only [WP.spec_ok]
        have : i.val = b.length := by scalar_tac
        rw [this, List.take_of_length_le (by simp [Slice.length])] at hs
        exact hs
    · simp
  · intro seen hs
    simp only [WP.spec_ok, decide_eq_true_eq]
    exact hs

theorem finish_spec (r : bincode.Reader) :
    bincode.Reader.finish r ⦃ res => (res = .Ok () ↔ r.rest.val = []) ⦄ := by
  unfold bincode.Reader.finish
  step
  split <;> simp_all [Slice.length]

theorem finish_zero_padded_spec (r : bincode.Reader) :
    bincode.Reader.finish_zero_padded r ⦃ res =>
      (res = .Ok () ↔ ∀ x ∈ r.rest.val, x = 0#u8) ⦄ := by
  unfold bincode.Reader.finish_zero_padded
  step with all_zero_spec
  split
  · rename_i hb; simp only [WP.spec_ok, true_iff]; exact b_post.mp hb
  · rename_i hb
    simp only [WP.spec_ok]
    constructor
    · intro h; cases h
    · intro h; exact absurd (b_post.mpr h) hb

theorem versioned_spec (b : Slice Std.U8) :
    bincode.Reader.versioned b ⦃ res =>
      (∀ rd : bincode.Reader, res = .Ok rd → ∃ k, rd.rest.val = b.val.drop k) ∧
      (∀ t, b.val = 1#u8 :: t → ∃ rd : bincode.Reader, res = .Ok rd ∧ rd.rest.val = t) ⦄ := by
  unfold bincode.Reader.versioned core.slice.Slice.split_first
  split
  · simp_all
  · rename_i x t' h
    simp
    split
    · rename_i hx
      simp only [WP.spec_ok]
      refine ⟨fun rd hrd => ⟨1, ?_⟩, fun t ht => ⟨_, rfl, ?_⟩⟩
      · simp only [core.result.Result.Ok.injEq] at hrd; subst hrd; simp [h]
      · rw [h] at ht; simp only [List.cons.injEq] at ht; simp [ht.2]
    · rename_i hne
      simp only [WP.spec_ok]
      refine ⟨fun rd hrd => (by cases hrd), fun t ht => ?_⟩
      rw [h] at ht; simp only [List.cons.injEq] at ht
      exact (hne ht.1).elim

theorem exists_of_spec {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) :
    ∃ y, x = ok y ∧ P y := by
  cases x <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

/-! Reading what the writer wrote: each reader returns the value and leaves the rest. -/

theorem read_u8 (r : bincode.Reader) (v : Std.U8) (t : List Std.U8) (h : r.rest.val = v :: t) :
    ∃ r', r'.rest.val = t ∧ bincode.Reader.u8 r = ok (.Ok v, r') := by
  obtain ⟨⟨res, r'⟩, he, _, hok, _⟩ := exists_of_spec (u8_spec r)
  obtain ⟨h1, h2⟩ := hok v t h
  exact ⟨r', h2, by rw [he]; simp only at h1; rw [h1]⟩

theorem read_bool (r : bincode.Reader) (v : Bool) (t : List Std.U8)
    (h : r.rest.val = encBool v ++ t) :
    ∃ r', r'.rest.val = t ∧ bincode.Reader.bool r = ok (.Ok v, r') := by
  obtain ⟨⟨res, r'⟩, he, _, hok, _⟩ := exists_of_spec (bool_spec r)
  obtain ⟨h1, h2⟩ := hok v t h
  exact ⟨r', h2, by rw [he]; simp only at h1; rw [h1]⟩

theorem read_option (r : bincode.Reader) (v : Bool) (t : List Std.U8)
    (h : r.rest.val = encBool v ++ t) :
    ∃ r', r'.rest.val = t ∧ bincode.Reader.option r = ok (.Ok v, r') := by
  obtain ⟨⟨res, r'⟩, he, _, hok, _⟩ := exists_of_spec (option_spec r)
  obtain ⟨h1, h2⟩ := hok v t h
  exact ⟨r', h2, by rw [he]; simp only at h1; rw [h1]⟩

theorem read_u16 (r : bincode.Reader) (v : Std.U16) (t : List Std.U8)
    (h : r.rest.val = le v ++ t) :
    ∃ r', r'.rest.val = t ∧ bincode.Reader.u16 r = ok (.Ok v, r') := by
  obtain ⟨⟨res, r'⟩, he, _, hok, _⟩ := exists_of_spec (u16_spec r)
  obtain ⟨h1, h2⟩ := hok v t h
  exact ⟨r', h2, by rw [he]; simp only at h1; rw [h1]⟩

theorem read_u32 (r : bincode.Reader) (v : Std.U32) (t : List Std.U8)
    (h : r.rest.val = le v ++ t) :
    ∃ r', r'.rest.val = t ∧ bincode.Reader.u32 r = ok (.Ok v, r') := by
  obtain ⟨⟨res, r'⟩, he, _, hok, _⟩ := exists_of_spec (u32_spec r)
  obtain ⟨h1, h2⟩ := hok v t h
  exact ⟨r', h2, by rw [he]; simp only at h1; rw [h1]⟩

theorem read_u64 (r : bincode.Reader) (v : Std.U64) (t : List Std.U8)
    (h : r.rest.val = le v ++ t) :
    ∃ r', r'.rest.val = t ∧ bincode.Reader.u64 r = ok (.Ok v, r') := by
  obtain ⟨⟨res, r'⟩, he, _, hok, _⟩ := exists_of_spec (u64_spec r)
  obtain ⟨h1, h2⟩ := hok v t h
  exact ⟨r', h2, by rw [he]; simp only at h1; rw [h1]⟩

theorem read_variant (r : bincode.Reader) (count v : Std.U32) (t : List Std.U8)
    (h : r.rest.val = le v ++ t) (hv : v.val < count.val) :
    ∃ r', r'.rest.val = t ∧ bincode.Reader.variant r count = ok (.Ok v, r') := by
  obtain ⟨⟨res, r'⟩, he, _, hok, _⟩ := exists_of_spec (variant_spec r count)
  obtain ⟨h1, h2⟩ := (hok v t h).1 hv
  exact ⟨r', h2, by rw [he]; simp only at h1; rw [h1]⟩

theorem read_bytes (r : bincode.Reader) (b t : List Std.U8) (h : r.rest.val = encBytes b ++ t) :
    ∃ s : Slice Std.U8, ∃ r', s.val = b ∧ r'.rest.val = t ∧
      bincode.Reader.bytes r = ok (.Ok s, r') := by
  obtain ⟨⟨res, r'⟩, he, _, hok, _⟩ := exists_of_spec (bytes_spec r)
  obtain ⟨s, h1, hs, h2⟩ := hok b t h
  exact ⟨s, r', hs, h2, by rw [he]; simp only at h1; rw [h1]⟩

theorem read_string (r : bincode.Reader) (str : String) (t : List Std.U8)
    (h : r.rest.val = encString str ++ t) :
    ∃ r', r'.rest.val = t ∧ bincode.Reader.string r = ok (.Ok str, r') := by
  obtain ⟨⟨res, r'⟩, he, _, hok, _⟩ := exists_of_spec (string_spec r)
  obtain ⟨h1, h2⟩ := hok str t h
  exact ⟨r', h2, by rw [he]; simp only at h1; rw [h1]⟩

theorem read_array (N : Std.Usize) (r : bincode.Reader) (a : Std.Array Std.U8 N) (t : List Std.U8)
    (h : r.rest.val = a.val ++ t) :
    ∃ r', r'.rest.val = t ∧ bincode.Reader.array N r = ok (.Ok a, r') := by
  obtain ⟨⟨res, r'⟩, he, _, hok, _⟩ := exists_of_spec (array_spec N r)
  have hl : a.val.length = N.val := a.property
  obtain ⟨a', h1, hv, h2⟩ := hok (by rw [h]; simp)
  have : a' = a := by
    apply Std.Array.ext
    rw [hv, h, List.take_left' hl]
  subst this
  exact ⟨r', by rw [h2, h, List.drop_left' hl], by rw [he]; simp only at h1; rw [h1]⟩

theorem read_finish (r : bincode.Reader) (h : r.rest.val = []) :
    bincode.Reader.finish r = ok (.Ok ()) := by
  obtain ⟨res, he, hres⟩ := exists_of_spec (finish_spec r)
  rw [he, hres.mpr h]

theorem read_versioned (b : Slice Std.U8) (t : List Std.U8) (h : b.val = 1#u8 :: t) :
    ∃ rd : bincode.Reader, rd.rest.val = t ∧ bincode.Reader.versioned b = ok (.Ok rd) := by
  obtain ⟨res, he, _, hok⟩ := exists_of_spec (versioned_spec b)
  obtain ⟨rd, h1, h2⟩ := hok t h
  exact ⟨rd, h2, by rw [he, h1]⟩

theorem to_vec_eq (s : Slice Std.U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok ⟨s⟩ := by
  obtain ⟨v, he, hv⟩ := exists_of_spec (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s
    (fun _ _ => rfl))
  rw [he, hv]

end AnonRpcNox.Bincode
