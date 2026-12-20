/-
The standard library's integer conversions on the extracted code against `Spec.be` and
`Spec.beBytes`: `from_be_bytes` reads an array as `be`, and `to_be_bytes` writes `beBytes`.
-/
import AnonRpcTor.Funs
import AnonRpcTor.Spec.Octets

open Aeneas Aeneas.Std Result

namespace AnonRpcTor.Proofs

open AnonRpcTor.Spec

/-- A computation whose every outcome is `v` returns `v`. -/
theorem eq_ok_of_spec {α : Type} {x : Result α} {v : α} (h : x ⦃ y => y = v ⦄) : x = ok v := by
  cases x <;> simp_all [WP.spec_ok, WP.spec_vis, WP.spec_div]

/-- The octets of an extracted list as numbers. -/
abbrev nats (l : List Std.U8) : List Nat := l.map (·.val)

theorem octets_nats (l : List Std.U8) : Octets (nats l) := by
  intro x hx
  simp only [nats, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.hBounds

theorem u8_lit (n : Nat) (h : n < 256) : (UScalar.mk (ty := .U8) (BitVec.ofNat 8 n)).val = n := by
  simp [UScalar.val]; omega

/-- The value of little-endian octets. -/
def leNat : List Byte → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leNat l

theorem leNat_lt (l : List Byte) : leNat l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [leNat]
  | cons b l ih =>
    have hb := b.isLt
    simp only [leNat, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have : (2 : Nat) ^ 8 = 256 := rfl
    rw [this]
    have : leNat l + 1 ≤ 2 ^ (8 * l.length) := ih
    have : 256 * (leNat l + 1) ≤ 2 ^ (8 * l.length) * 256 := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right 256 this
    omega

theorem fromLEBytes_toNat (l : List Byte) : (BitVec.fromLEBytes l).toNat = leNat l := by
  induction l with
  | nil => simp [BitVec.fromLEBytes, leNat]
  | cons b l ih =>
    have hb := b.isLt
    have hl := leNat_lt l
    have hp : 2 ^ (8 * l.length) * 256 = 2 ^ (8 * (b :: l).length) := by
      simp [Nat.mul_add, Nat.pow_add]
    rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, ih]
    have h1 : b.toNat % 2 ^ (8 * (b :: l).length) = b.toNat := by
      apply Nat.mod_eq_of_lt; rw [← hp]
      have : 1 ≤ 2 ^ (8 * l.length) := Nat.one_le_two_pow
      have : (2 : Nat) ^ 8 = 256 := rfl
      omega
    have h2 : leNat l % 2 ^ (8 * (b :: l).length) = leNat l := by
      apply Nat.mod_eq_of_lt; rw [← hp]; omega
    have h3 : (leNat l <<< 8) % 2 ^ (8 * (b :: l).length) = leNat l <<< 8 := by
      apply Nat.mod_eq_of_lt; rw [← hp, Nat.shiftLeft_eq]
      have : (2 : Nat) ^ 8 = 256 := rfl
      rw [this]; omega
    rw [h1, h2, h3, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hb),
      Nat.shiftLeft_eq, leNat]
    simp only [Nat.reducePow]
    rw [Nat.add_comm, Nat.mul_comm]

theorem be_eq_leNat (l : List Std.U8) : be (nats l) = leNat (l.reverse.map U8.bv) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    simp only [nats, List.map_append, List.map_cons, List.map_nil, be_append_one,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append] at ih ⊢
    rw [ih, leNat]
    simp
    omega

theorem fromLEBytes_toNat_congr {l1 l2 : List Byte} (h : l1 = l2) :
    (BitVec.fromLEBytes l1).toNat = (BitVec.fromLEBytes l2).toNat := by subst h; rfl

theorem u16_from_be (a : Array Std.U8 2#usize) :
    (core.num.U16.from_be_bytes a).val = be (nats a.val) := by
  rw [be_eq_leNat, ← fromLEBytes_toNat]
  simp only [core.num.U16.from_be_bytes, BitVec.fromBEBytes]
  simp only [UScalar.val, BitVec.toNat_cast]
  exact fromLEBytes_toNat_congr (List.map_reverse ..).symm

theorem u32_from_be (a : Array Std.U8 4#usize) :
    (core.num.U32.from_be_bytes a).val = be (nats a.val) := by
  rw [be_eq_leNat, ← fromLEBytes_toNat]
  simp only [core.num.U32.from_be_bytes, BitVec.fromBEBytes]
  simp only [UScalar.val, BitVec.toNat_cast]
  exact fromLEBytes_toNat_congr (List.map_reverse ..).symm

theorem u64_from_be (a : Array Std.U8 8#usize) :
    (core.num.U64.from_be_bytes a).val = be (nats a.val) := by
  rw [be_eq_leNat, ← fromLEBytes_toNat]
  simp only [core.num.U64.from_be_bytes, BitVec.fromBEBytes]
  simp only [UScalar.val, BitVec.toNat_cast]
  exact fromLEBytes_toNat_congr (List.map_reverse ..).symm

theorem be_toBEBytes {w : Nat} (h : w % 8 = 0) (b : BitVec w) :
    be (b.toBEBytes.map (fun x => (UScalar.mk (ty := .U8) x).val)) = b.toNat := by
  have := be_eq_leNat (b.toBEBytes.map (UScalar.mk (ty := .U8)))
  simp only [nats, List.map_map] at this
  rw [show (fun x => (UScalar.mk (ty := .U8) x).val) =
    ((·.val) ∘ UScalar.mk (ty := .U8)) from rfl, this]
  simp only [BitVec.toBEBytes, List.map_reverse, List.reverse_reverse, List.map_map]
  rw [show (U8.bv ∘ UScalar.mk (ty := .U8)) = id from rfl, List.map_id, ← fromLEBytes_toNat,
    BitVec.fromLEBytes_toLEBytes h]
  simp

theorem u32_to_be_val (x : Std.U32) : be (nats (core.num.U32.to_be_bytes x).val) = x.val := by
  simp only [nats, core.num.U32.to_be_bytes, Array.from_val]
  rw [List.map_map]
  exact be_toBEBytes (by decide) _

theorem u16_to_be_val (x : Std.U16) : be (nats (core.num.U16.to_be_bytes x).val) = x.val := by
  simp only [nats, core.num.U16.to_be_bytes, Array.from_val]
  rw [List.map_map]
  exact be_toBEBytes (by decide) _

theorem u32_to_be (x : Std.U32) : nats (core.num.U32.to_be_bytes x).val = beBytes 4 x.val := by
  have hl : (nats (core.num.U32.to_be_bytes x).val).length = 4 := by simp
  have := beBytes_be _ (octets_nats (core.num.U32.to_be_bytes x).val)
  rw [hl, u32_to_be_val] at this
  exact this.symm

theorem u16_to_be (x : Std.U16) : nats (core.num.U16.to_be_bytes x).val = beBytes 2 x.val := by
  have hl : (nats (core.num.U16.to_be_bytes x).val).length = 2 := by simp
  have := beBytes_be _ (octets_nats (core.num.U16.to_be_bytes x).val)
  rw [hl, u16_to_be_val] at this
  exact this.symm

end AnonRpcTor.Proofs
