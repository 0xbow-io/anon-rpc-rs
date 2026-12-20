/-
What the header proofs and the FSE proofs share: a terminating computation's value, the
little-endian value of bytes, and the byte reader `Bytes` (`take`, `integer`, `byte`).
-/
module
public import Aeneas
public import ZstdDecoder.Funs
public import ZstdDecoder.Spec.Frame
@[expose] public section
open Aeneas Aeneas.Std Result

namespace zstd_decoder

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The byte values of a list of `u8`s. -/
abbrev nats (l : List Std.U8) : List Nat := l.map (·.val)

/-- The value of little-endian bit-vector bytes. -/
def leBits : List (BitVec 8) → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leBits l

/-- `leBits` of `n` bytes is below 2^(8n). -/
theorem leBits_lt (l : List (BitVec 8)) : leBits l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [leBits]
  | cons b l ih =>
    have hb := b.isLt
    simp only [leBits, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have : (2 : Nat) ^ 8 = 256 := rfl
    rw [this]
    have : leBits l + 1 ≤ 2 ^ (8 * l.length) := ih
    have : 256 * (leBits l + 1) ≤ 2 ^ (8 * l.length) * 256 := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right 256 this
    omega

/-- Lean's `BitVec.fromLEBytes` reads bytes little-endian. -/
theorem fromLEBytes_toNat (l : List (BitVec 8)) : (BitVec.fromLEBytes l).toNat = leBits l := by
  induction l with
  | nil => simp [BitVec.fromLEBytes, leBits]
  | cons b l ih =>
    have hb := b.isLt
    have hl := leBits_lt l
    have hp : 2 ^ (8 * l.length) * 256 = 2 ^ (8 * (b :: l).length) := by
      simp [Nat.mul_add, Nat.pow_add]
    rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, ih]
    have h1 : b.toNat % 2 ^ (8 * (b :: l).length) = b.toNat := by
      apply Nat.mod_eq_of_lt; rw [← hp]
      have : 1 ≤ 2 ^ (8 * l.length) := Nat.one_le_two_pow
      have : (2 : Nat) ^ 8 = 256 := rfl
      omega
    have h2 : leBits l % 2 ^ (8 * (b :: l).length) = leBits l := by
      apply Nat.mod_eq_of_lt; rw [← hp]; omega
    have h3 : (leBits l <<< 8) % 2 ^ (8 * (b :: l).length) = leBits l <<< 8 := by
      apply Nat.mod_eq_of_lt; rw [← hp, Nat.shiftLeft_eq]
      have : (2 : Nat) ^ 8 = 256 := rfl
      rw [this]; omega
    rw [h1, h2, h3, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hb),
      Nat.shiftLeft_eq, leBits]
    simp only [Nat.reducePow]
    rw [Nat.add_comm, Nat.mul_comm]

/-- `leBits` is the specification's `le` on the bytes' values. -/
theorem leBits_map (l : List Std.U8) : leBits (l.map U8.bv) = spec.le (nats l) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, leBits, spec.le, ih]; rfl

/-- The little-endian value of `n` bytes is below 2^(8n). -/
theorem le_lt (l : List Std.U8) : spec.le (nats l) < 2 ^ (8 * l.length) := by
  rw [← leBits_map]
  have := leBits_lt (l.map U8.bv)
  simpa using this

/-- Trailing zero bytes leave a little-endian value unchanged. -/
theorem le_zeros (l : List Nat) (k : Nat) : spec.le (l ++ List.replicate k 0) = spec.le l := by
  induction l with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, spec.le] at ih ⊢; exact ih
  | cons b l ih => simp [spec.le, ih]

/-- `u64::from_le_bytes` is the specification's `le`. -/
theorem from_le_bytes_val (a : Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = spec.le (nats a.val) := by
  rw [← leBits_map, ← fromLEBytes_toNat]
  simp only [core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast]

/-- A computation whose triple holds returns a value, which meets the postcondition. -/
theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => simp at h
  | div => simp at h

/-- `Bytes::take` splits off the first `n` bytes when there are that many, and is `CUT`
otherwise. -/
theorem take_eq (s : Bytes) (n : Std.Usize) : Bytes.take s n = ok (if h : n.val ≤ s.val.length then
      (.Ok (Slice.from (s.val.take n.val) (by scalar_tac)),
          Slice.from (s.val.drop n.val) (by scalar_tac)) else (.Err CUT, s)) := by
  unfold Bytes.take core.slice.Slice.split_at_checked core.slice.Slice.split_at
  by_cases h : n.val ≤ s.val.length <;> simp [h, Slice.length, core.option.Option.ok_or]

/-- Writing `out` back at `start`, when it fits, keeps what comes before and after it. -/
theorem setSlice_fits {α : Type _} (l out : List α) (start : Nat)
    (h : start + out.length ≤ l.length) :
    l.setSlice! start out = l.take start ++ out ++ l.drop (start + out.length) := by
  simp only [List.setSlice!]
  have : min out.length (l.length - start) = out.length := by omega
  rw [this, List.take_of_length_le (le_refl _)]

/-- `Bytes::take` as a triple, for `step`. -/
@[step] theorem take_spec (s : Bytes) (n : Std.Usize) : Bytes.take s n ⦃ r rest =>
    (n.val ≤ s.val.length → ∃ t : Slice Std.U8,
        r = .Ok t ∧ t.val = s.val.take n.val ∧ rest.val = s.val.drop n.val) ∧
    (s.val.length < n.val → r = .Err CUT ∧ rest = s) ⦄ := by
  rw [take_eq]
  by_cases h : n.val ≤ s.val.length
  · simp [h]
  · simp [h]

/-- The value `Bytes::integer` builds from `n` bytes copied into a zeroed 8-byte array. -/
theorem integer_val (n : Nat) (hn : n ≤ 8) (t : List Std.U8) (ht : t.length = n)
    (a : Array Std.U8 8#usize)
    (ha : a.val = (List.replicate 8 0#u8).setSlice! 0 t) :
    (core.num.U64.from_le_bytes a).val = spec.le (nats t) := by
  rw [from_le_bytes_val, ha, setSlice_fits _ _ _ (by simp; omega)]
  simp only [nats, List.take_zero, List.nil_append, List.map_append, ht]
  rw [List.drop_replicate]
  simp [le_zeros]

/-- `Bytes::integer` reads `n` bytes little-endian, or is `CUT` with the reader unchanged. -/
theorem integer_spec (b : Bytes) (n : Std.Usize) (hn : n.val ≤ 8) : Bytes.integer b n ⦃ r rest =>
    (n.val ≤ b.val.length → ∃ v : Std.U64, r = .Ok v ∧ v.val = spec.le (nats (b.val.take n.val)) ∧
      rest.val = b.val.drop n.val) ∧
    (b.val.length < n.val → r = .Err CUT ∧ rest = b) ⦄ := by
  unfold Bytes.integer
  simp only [take_eq]
  by_cases h : n.val ≤ b.val.length
  · simp only [h, _root_.dite_true]
    step*
    simp only [cf_post, core.ops.control_flow.ControlFlow.Continue.injEq] at *
    subst_vars
    refine ⟨⟨i, rfl, ?_, by simp⟩, fun h' => by omega⟩
    have : i.val = (core.num.U64.from_le_bytes (index_mut_back (Slice.from (List.take n.val b.val)
        (by scalar_tac)))).val := by
      simp only [UScalar.val, i_post, core.num.U64.from_le_bytes]
    rw [this,
        integer_val n.val hn (List.take n.val b.val) (by simp; omega) _ (by rw [s_post2]; simp)]
  · simp only [h, _root_.dite_false]
    step*

/-- `Bytes::integer` with enough bytes returns their little-endian value. -/
theorem integer_ok (b : Bytes) (n : Std.Usize) (hn : n.val ≤ 8) (hl : n.val ≤ b.val.length) :
    ∃ v rest, Bytes.integer b n = ok (.Ok v, rest) ∧ v.val = spec.le (nats (b.val.take n.val)) ∧
      rest.val = b.val.drop n.val := by
  obtain ⟨⟨r, rest⟩, he, h1, -⟩ := ok_of_spec (integer_spec b n hn)
  obtain ⟨v, rfl, hv, hr⟩ := h1 hl
  exact ⟨v, rest, he, hv, hr⟩

/-- `Bytes::integer` with too few bytes is `CUT`. -/
theorem integer_cut (b : Bytes) (n : Std.Usize) (hn : n.val ≤ 8) (hl : b.val.length < n.val) :
    Bytes.integer b n = ok (.Err CUT, b) := by
  obtain ⟨⟨r, rest⟩, he, -, h2⟩ := ok_of_spec (integer_spec b n hn)
  obtain ⟨rfl, rfl⟩ := h2 hl
  exact he

/-- What a fixed-size read of `n` bytes from `b` gives: `Ok` of a value `P` accepts, with the
reader after the bytes, or `CUT` with the reader as it was. -/
def Read {T : Type} (b : Bytes) (n : Nat) (P : T → Prop)
    (r : core.result.Result T zstd_decoder.Error)
    (rest : Bytes) : Prop :=
  (n ≤ b.val.length → ∃ v, r = .Ok v ∧ P v ∧ rest.val = b.val.drop n) ∧
  (b.val.length < n → r = .Err CUT ∧ rest = b)

/-- `Bytes::integer` as a `Read`. -/
theorem integer_read (b : Bytes) (n : Std.Usize) (hn : n.val ≤ 8) : Bytes.integer b n ⦃ r rest =>
    Read b n.val (fun v : Std.U64 => v.val = spec.le (nats (b.val.take n.val))) r rest ⦄ := by
  apply WP.spec_mono (integer_spec b n hn)
  rintro ⟨r, rest⟩ ⟨h1, h2⟩
  refine ⟨fun h => ?_, h2⟩
  obtain ⟨v, hv, hval, hrest⟩ := h1 h
  exact ⟨v, hv, hval, hrest⟩

/-- `Bytes::byte` on a nonempty reader takes its first byte. -/
theorem byte_cons (b : Bytes) (x : Std.U8) (l : List Std.U8) (h : b.val = x :: l) :
    Bytes.byte b = ok (.Ok x,
        Slice.from l (by have := b.property; rw [h] at this; simp at this; omega)) := by
  unfold Bytes.byte core.slice.Slice.split_first
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i x' l' h'
    rw [h] at h'
    cases h'
    simp [core.option.Option.ok_or]

/-- `Bytes::byte` on an empty reader is `CUT`. -/
theorem byte_nil (b : Bytes) (h : b.val = []) : Bytes.byte b = ok (.Err CUT, b) := by
  unfold Bytes.byte core.slice.Slice.split_first
  split
  · simp [core.option.Option.ok_or]
  · rename_i x' l' h'
    rw [h] at h'
    cases h'

/-- `Bytes::byte` on a nonempty slice gives its first byte and a reader over the rest. -/
theorem byte_ok (l0 : List Std.U8) (h0 : l0.length ≤ Usize.max) (x : Std.U8) (l : List Std.U8)
    (h : l0 = x :: l) : ∃ rest, Bytes.byte (Slice.from l0 h0) = ok (.Ok x, rest) ∧ rest.val = l :=
  ⟨_, byte_cons _ x l (by simpa using h), by simp⟩

/-- What one round of a loop body must establish: when the loop goes on, the invariant again with a
smaller measure, and any result the rest of the loop gives from there also satisfies `R` from
here; when the loop ends, `R` of the result. -/
def Steps {α β : Type _} (inv : α → Prop) (measure : α → Nat) (R : α → β → Prop) (x : α) :
    ControlFlow α β → Prop
  | ControlFlow.done y => R x y
  | ControlFlow.cont x' => inv x' ∧ measure x' < measure x ∧ ∀ y, R x' y → R x y

/-- A loop whose body keeps the invariant and lowers the measure each round terminates, and its
result satisfies `R` from the start. -/
theorem loop_run {α β : Type _} (body : α → Result (ControlFlow α β)) (measure : α → Nat)
    (inv : α → Prop) (R : α → β → Prop)
    (step : ∀ x, inv x → body x ⦃ c => Steps inv measure R x c ⦄)
    (x : α) (hx : inv x) : loop body x ⦃ y => R x y ⦄ := by
  apply loop.spec_decr_nat measure (fun x' => inv x' ∧ ∀ y, R x' y → R x y) (R x) body x
  · rintro x' ⟨hi, hr⟩
    apply WP.spec_mono (step x' hi)
    intro c hstep
    cases c with
    | done y => exact hr y hstep
    | cont x'' =>
      simp only [Steps] at hstep
      exact ⟨⟨hstep.1, fun y hy => hr y (hstep.2.2 y hy)⟩, hstep.2.1⟩
  · exact ⟨hx, fun _ h => h⟩

end zstd_decoder
