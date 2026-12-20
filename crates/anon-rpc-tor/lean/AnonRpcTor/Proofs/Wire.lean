/-
`wire::Reader` (`src/wire.rs`): each read takes octets from the front of the reader's rest and
leaves the reader after them, or fails with `Truncated` and leaves the reader as it was. `Rd n`
states it for a read of `n` octets whose value is `be` of them.
-/
import AnonRpcTor.Proofs.Octets

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs

open AnonRpcTor.Spec

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- A read of `n` octets from reader `r` that gave `v` and left `r'`. -/
def Rd (n : Nat) (r : wire.Reader) (v : Option Nat) (r' : wire.Reader) : Prop :=
  (n ≤ r.rest.length → v = some (be (nats (r.rest.val.take n))) ∧
    r'.rest.val = r.rest.val.drop n) ∧
  (r.rest.length < n → v = none ∧ r' = r)

/-- A read's value as a number, or `none` for `Truncated`. -/
def okNat {T : Type} (f : T → Nat) : core.result.Result T wire.Truncated → Option Nat
  | .Ok x => some (f x)
  | .Err _ => none

@[step] theorem take_spec (r : wire.Reader) (n : Std.Usize) :
    wire.Reader.take r n ⦃ res r' =>
      (n.val ≤ r.rest.length → ∃ s : Slice Std.U8, res = .Ok s ∧ s.val = r.rest.val.take n.val ∧
        r'.rest.val = r.rest.val.drop n.val) ∧
      (r.rest.length < n.val → res = .Err () ∧ r' = r) ⦄ := by
  unfold wire.Reader.take core.slice.Slice.split_at_checked
  by_cases h : n.val ≤ r.rest.length
  · simp only [h, ↓reduceIte]
    step*
    obtain ⟨a, b⟩ := x
    simp_all
  · simp [h]

@[step] theorem array_spec (N : Std.Usize) (r : wire.Reader) :
    wire.Reader.array N r ⦃ res r' =>
      (N.val ≤ r.rest.length → ∃ a : Array Std.U8 N, res = .Ok a ∧
        a.val = r.rest.val.take N.val ∧ r'.rest.val = r.rest.val.drop N.val) ∧
      (r.rest.length < N.val → res = .Err () ∧ r' = r) ⦄ := by
  unfold wire.Reader.array core.slice.Slice.split_first_chunk
  by_cases h : N.val ≤ r.rest.length
  · simp [h]
  · simp [h]

@[step] theorem u8_spec (r : wire.Reader) :
    wire.Reader.u8 r ⦃ res r' => Rd 1 r (okNat (·.val) res) r' ⦄ := by
  unfold wire.Reader.u8 wire.Reader.array core.slice.Slice.split_first_chunk
  by_cases h : 1 ≤ r.rest.val.length
  · obtain ⟨x, l, hl⟩ : ∃ x l, r.rest.val = x :: l := by
      cases hr : r.rest.val with
      | nil => simp [hr] at h
      | cons x l => exact ⟨x, l, rfl⟩
    simp [h, Rd, okNat, hl, Array.index_usize, be_single, Slice.length]
  · simp [h, Rd, okNat, Slice.length]

@[step] theorem u16_spec (r : wire.Reader) :
    wire.Reader.u16 r ⦃ res r' => Rd 2 r (okNat (·.val) res) r' ⦄ := by
  unfold wire.Reader.u16 wire.Reader.array core.slice.Slice.split_first_chunk
  by_cases h : 2 ≤ r.rest.val.length
  · simp [h, Rd, okNat, lift, u16_from_be, Slice.length, List.map_take]
    omega
  · simp [h, Rd, okNat, Slice.length]

@[step] theorem u32_spec (r : wire.Reader) :
    wire.Reader.u32 r ⦃ res r' => Rd 4 r (okNat (·.val) res) r' ⦄ := by
  unfold wire.Reader.u32 wire.Reader.array core.slice.Slice.split_first_chunk
  by_cases h : 4 ≤ r.rest.val.length
  · simp [h, Rd, okNat, lift, u32_from_be, Slice.length, List.map_take]
  · simp [h, Rd, okNat, Slice.length]

@[step] theorem u64_spec (r : wire.Reader) :
    wire.Reader.u64 r ⦃ res r' => Rd 8 r (okNat (·.val) res) r' ⦄ := by
  unfold wire.Reader.u64 wire.Reader.array core.slice.Slice.split_first_chunk
  by_cases h : 8 ≤ r.rest.val.length
  · simp [h, Rd, okNat, lift, u64_from_be, Slice.length, List.map_take]
  · simp [h, Rd, okNat, Slice.length]

@[step] theorem rest_spec (r : wire.Reader) :
    wire.Reader.impl.rest r ⦃ s r' => s = r.rest ∧ r'.rest.val = [] ⦄ := by
  unfold wire.Reader.impl.rest core.mem.take
  simp [Shared0Slice.Insts.CoreDefaultDefault.default]

@[step] theorem remaining_spec (r : wire.Reader) :
    wire.Reader.remaining r ⦃ n => n.val = r.rest.length ⦄ := by
  simp [wire.Reader.remaining]

@[step] theorem new_spec (s : Slice Std.U8) : wire.Reader.new s ⦃ r => r.rest = s ⦄ := by
  simp [wire.Reader.new]

end AnonRpcTor.Proofs

namespace AnonRpcTor.Proofs

/-! Each read as an equation, for proofs that follow a decoder's branches by case analysis. -/

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

theorem take_eq (r : wire.Reader) (n : Std.Usize) :
    wire.Reader.take r n = ok (if n.val ≤ r.rest.length then
      (.Ok (Slice.from (r.rest.val.take n.val) (by scalar_tac)),
        ⟨Slice.from (r.rest.val.drop n.val) (by scalar_tac)⟩) else (.Err (), r)) := by
  unfold wire.Reader.take core.slice.Slice.split_at_checked core.slice.Slice.split_at
  by_cases h : n.val ≤ r.rest.length <;> simp [h]

theorem u8_eq (r : wire.Reader) :
    wire.Reader.u8 r = ok (if h : 1 ≤ r.rest.val.length then
      (.Ok (r.rest.val[0]'h), ⟨Slice.from (r.rest.val.drop 1) (by scalar_tac)⟩)
      else (.Err (), r)) := by
  unfold wire.Reader.u8 wire.Reader.array core.slice.Slice.split_first_chunk
  by_cases h : 1 ≤ r.rest.val.length
  · obtain ⟨x, l, hl⟩ : ∃ x l, r.rest.val = x :: l := by
      cases hr : r.rest.val with
      | nil => simp [hr] at h
      | cons x l => exact ⟨x, l, rfl⟩
    simp [h, hl, Array.index_usize, Slice.length]
  · simp [h, Slice.length]

theorem u16_eq (r : wire.Reader) :
    wire.Reader.u16 r = ok (if h : 2 ≤ r.rest.val.length then
      (.Ok (core.num.U16.from_be_bytes (Array.make 2#usize (r.rest.val.take 2) (by simp; omega))),
        ⟨Slice.from (r.rest.val.drop 2) (by scalar_tac)⟩)
      else (.Err (), r)) := by
  unfold wire.Reader.u16 wire.Reader.array core.slice.Slice.split_first_chunk
  by_cases h : 2 ≤ r.rest.val.length <;> simp [h, lift, Slice.length]

theorem u32_eq (r : wire.Reader) :
    wire.Reader.u32 r = ok (if h : 4 ≤ r.rest.val.length then
      (.Ok (core.num.U32.from_be_bytes (Array.make 4#usize (r.rest.val.take 4) (by simp; omega))),
        ⟨Slice.from (r.rest.val.drop 4) (by scalar_tac)⟩)
      else (.Err (), r)) := by
  unfold wire.Reader.u32 wire.Reader.array core.slice.Slice.split_first_chunk
  by_cases h : 4 ≤ r.rest.val.length <;> simp [h, lift, Slice.length]

end AnonRpcTor.Proofs
