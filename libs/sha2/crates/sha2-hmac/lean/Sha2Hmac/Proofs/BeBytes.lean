import Sha2Hmac.Proofs.Word

/-!
# Big-endian stores

`to_be_bytes` in the extraction splits the bit vector with `BitVec.toBEBytes`; the specification
writes the bytes of `x mod 256^w` with `Model.beBytes`. The two agree byte for byte.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec

namespace Sha2Hmac

theorem toLEBytes_toNat (w : Nat) (b : BitVec w) :
    b.toLEBytes.map BitVec.toNat = (List.range ((w + 7) / 8)).map fun i => b.toNat / 256 ^ i % 256 := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    unfold BitVec.toLEBytes
    by_cases hw : w > 0
    · simp only [hw, ↓reduceIte, List.map_cons]
      have hlt : w - 8 < w := by omega
      rw [ih (w - 8) hlt]
      have hr : (w + 7) / 8 = (w - 8 + 7) / 8 + 1 := by omega
      rw [hr, List.range_succ_eq_map, List.map_cons, List.map_map]
      have hb := b.isLt
      congr 1
      · simp [BitVec.toNat_setWidth]
      · apply List.map_congr_left
        intro i _
        simp only [Function.comp, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow]
        have hd : b.toNat / 2 ^ 8 < 2 ^ (w - 8) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 8), ← Nat.pow_add]
          calc b.toNat < 2 ^ w := hb
            _ ≤ 2 ^ (w - 8 + 8) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.mod_eq_of_lt hd, Nat.div_div_eq_div_mul, Nat.pow_succ]
        congr 2
        rw [Nat.mul_comm]; exact (Nat.pow_succ 256 i).symm
    · have : w = 0 := by omega
      subst this
      simp

theorem be_bytes_w8 {ty : UScalarTy} (x : UScalar ty) (k : Nat) (hk : ty.numBits = 8 * k) :
    (x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)).map w8 = Model.beBytes k x.val := by
  have hle := toLEBytes_toNat _ x.bv
  have hn : (ty.numBits + 7) / 8 = k := by omega
  rw [hn] at hle
  have hlen : x.bv.toLEBytes.length = k := by rw [BitVec.toLEBytes_length]; omega
  apply List.ext_getElem
  · simp [BitVec.toBEBytes, hlen, Model.beBytes]
  · intro i h1 h2
    have hi : i < k := by simpa [BitVec.toBEBytes, hlen] using h1
    apply UInt8.toNat_inj.mp
    have hj := congrArg (fun l => l[k - 1 - i]?) hle
    simp only [List.getElem?_map, List.getElem?_range (by omega : k - 1 - i < k),
      Option.map_some] at hj
    rw [List.getElem?_eq_getElem (by omega)] at hj
    simp only [Option.map_some, Option.some.injEq] at hj
    have hv : x.bv.toNat = x.val := rfl
    rw [hv] at hj
    simp [BitVec.toBEBytes, Model.beBytes, w8, List.getElem_reverse, hlen]
    exact hj

end Sha2Hmac
