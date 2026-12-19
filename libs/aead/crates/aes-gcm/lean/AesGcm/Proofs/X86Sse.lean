import AeadCiphers.Proofs.Registers
import AesGcm.Proofs.Armv8Encrypt
import AesGcm.X86.Funs
import X86_64.Lanes

/-!
# SSE registers and integers on x86_64

`from_u128` and `to_u128` (`src/sse.rs`) keep a value's bits, so the AES backend's loads and
stores of a block are `LD1 {Vt.16B}` and `ST1`, and the GHASH backend reads a product as its
number.
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Octets_length st1Into st1Into_length)

namespace AesGcm.X86

open ArmA64 AeadCiphers.Registers

@[step] theorem from_u128_step (x : Std.U128) :
    x86.sse.from_u128 x ⦃ r => r = x.bv ⦄ := by
  unfold x86.sse.from_u128
  step as ⟨i, _, hi⟩
  simp only [lift, bind_ok, core.core_arch.x86.sse2._mm_set_epi64x, X86_64._mm_set_epi64x,
    WP.spec_ok]
  refine Eq.trans ?_ (halves_append x.bv)
  exact congrArg
    (fun w : BitVec 128 => (BitVec.setWidth 64 w ++ BitVec.setWidth 64 x.bv : BitVec 128)) hi

@[step] theorem cvtsi128_step (a : BitVec 128) :
    core.core_arch.x86_64.sse2._mm_cvtsi128_si64 a ⦃ r => r.bv = a.extractLsb' 0 64 ⦄ := by
  simp only [core.core_arch.x86_64.sse2._mm_cvtsi128_si64, WP.spec_ok]
  rfl

@[step] theorem unpackhi_step (a b : BitVec 128) :
    core.core_arch.x86.sse2._mm_unpackhi_epi64 a b ⦃ r =>
      r.extractLsb' 0 64 = a.extractLsb' 64 64 ⦄ := by
  simp only [core.core_arch.x86.sse2._mm_unpackhi_epi64, X86_64._mm_unpackhi_epi64,
    X86_64.PUNPCKHQDQ, elem, WP.spec_ok]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem widen_bv (c : Std.I64) :
    (core.convert.num.FromU128U64.from (IScalar.hcast .U64 c)).bv = c.bv.setWidth 128 := by
  apply BitVec.eq_of_toNat_eq
  rw [UScalar.bv_toNat, core.convert.num.FromU128U64.from_val_eq, ← UScalar.bv_toNat]
  show (c.bv.signExtend 64).toNat = _
  rw [BitVec.signExtend_eq, BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt (lt_trans c.bv.isLt (by decide))).symm

@[step] theorem to_u128_step (v : BitVec 128) :
    x86.sse.to_u128 v ⦃ r => r.bv = v ∧ r.val = v.toNat ⦄ := by
  unfold x86.sse.to_u128
  step as ⟨low, hlow⟩
  simp only [lift, bind_ok]
  step as ⟨swapped, hswapped⟩
  step as ⟨high, hhigh⟩
  step as ⟨i, _, hi⟩
  rw [widen_bv, hhigh, hswapped] at hi
  have hl := widen_bv low
  rw [hlow] at hl
  have h : (i ||| core.convert.num.FromU128U64.from (IScalar.hcast .U64 low)).bv = v := by
    rw [UScalar.bv_or]
    exact (congrArg₂ (fun a b : BitVec 128 => a ||| b) hi hl).trans (halves_or v)
  exact ⟨h, by rw [← UScalar.bv_toNat, h]⟩

/-- `load` of `src/aes/x86.rs` is `LD1 {Vt.16B}`. -/
@[step] theorem load_bv (a : Std.Array Std.U8 16#usize) :
    x86.aes.x86.load a ⦃ r => r = ld1Octets a.val 0 ⦄ := by
  unfold x86.aes.x86.load
  simp only [lift, bind_ok]
  step as ⟨r, hr⟩
  rw [hr, from_le_bytes_bv]

/-- `octets` of `src/aes/x86.rs` is `ST1 {Vt.16B}`. -/
@[step] theorem octets_val (v : BitVec 128) :
    x86.aes.x86.octets v ⦃ r => r.val = st1Octets v ⦄ := by
  unfold x86.aes.x86.octets
  step as ⟨r, hr⟩
  rw [to_le_bytes_val, hr]

end AesGcm.X86
