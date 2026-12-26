/-
The octets of a 128-bit register, as `LD1 {Vt.16B}` and `ST1 {Vt.16B}` of sixteen octets load and
store them (`lean/arm-a64`). The aarch64 backends of aes-gcm and chacha20-poly1305 load and store
their registers through these. `Proofs/Lanes.lean` reads single octets back out of a load.
-/
module
public import Aeneas
public import ArmA64.Intrinsics
@[expose] public section
open Aeneas Aeneas.Std

namespace aead_ciphers

/-- `LD1 {Vt.16B}` of the 16 octets of `l` from `at`. -/
def ld1Octets (l : List Std.U8) (at_ : Nat) : BitVec 128 :=
  ArmA64.vld1q_u8 fun e => (l.getD (at_ + e) 0#u8).bv

/-- `ST1 {Vt.16B}`: the 16 octets of `v`, element 0 first. -/
def st1Octets (v : BitVec 128) : List Std.U8 :=
  (List.range 16).map fun e => ⟨ArmA64.elem v e 8⟩

theorem st1Octets_length (v : BitVec 128) : (st1Octets v).length = 16 := by
  simp [st1Octets]

/-- `l` with the 16 octets from `at` replaced by `ST1` of `v`. -/
def st1Into (l : List Std.U8) (at_ : Nat) (v : BitVec 128) : List Std.U8 :=
  l.take at_ ++ st1Octets v ++ l.drop (at_ + 16)

theorem st1Into_length (l : List Std.U8) (at_ : Nat) (v : BitVec 128) (h : at_ + 16 ≤ l.length) :
    (st1Into l at_ v).length = l.length := by
  simp only [st1Into, List.length_append, List.length_take, List.length_drop, st1Octets_length]
  omega

end aead_ciphers
