module
public import X86_64.Intrinsics
import all X86_64.Crypto
import all ArmA64.Crypto

/-!
# The instructions in the terms proofs use

`AESENC`'s round functions are Arm's `AESShiftRows`, `AESSubBytes` and `AESMixColumns`: both
manuals follow FIPS 197 on the same octet order. So a proof about Arm's functions covers these.
-/

public section

namespace X86_64

theorem ShiftRows_eq (s : BitVec 128) : ShiftRows s = ArmA64.AESShiftRows s := rfl

theorem SubBytes_eq (s : BitVec 128) : SubBytes s = ArmA64.AESSubBytes s := rfl

theorem MixColumns_eq (s : BitVec 128) : MixColumns s = ArmA64.AESMixColumns s := rfl

theorem AESENC_eq (s k : BitVec 128) :
    AESENC s k = ArmA64.AESMixColumns (ArmA64.AESSubBytes (ArmA64.AESShiftRows s)) ^^^ k := rfl

theorem AESENCLAST_eq (s k : BitVec 128) :
    AESENCLAST s k = ArmA64.AESSubBytes (ArmA64.AESShiftRows s) ^^^ k := rfl

theorem PCLMUL128_getLsbD (X Y : BitVec 64) (i : Nat) (hi : i < 128) :
    (PCLMUL128 X Y).getLsbD i = pclmulBit X Y i := by
  rw [PCLMUL128, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [hi]

theorem set_epi64x_low (e1 e0 : BitVec 64) : ArmA64.elem (_mm_set_epi64x e1 e0) 0 64 = e0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ArmA64.elem, _mm_set_epi64x, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem set_epi64x_high (e1 e0 : BitVec 64) : ArmA64.elem (_mm_set_epi64x e1 e0) 1 64 = e1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ArmA64.elem, _mm_set_epi64x, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

end X86_64
