/-
The premises the aarch64 kernels (src/arch/aarch64.rs) are proved against. Each says what the
portable code needs from its kernel, and the theorems about the shipped entry points first take
it as a hypothesis, never as an axiom:

- `adler32(check, bytes)` returns a count no greater than the bytes' length, and the check after
  that many leading bytes, from a check whose two sums are reduced;
- `crc32(register, bytes)` returns whether it ran and, when it did, the register after all the
  bytes, the register being RFC 1952's before its final inversion; when it declines it leaves the
  register as it was, returning `false` before it writes.

Both are proved through the Arm instruction models of `lean/arm-a64`: `Crc32Kernel` as
`crc32_kernel` in `Inflate.Proofs.Crc32Kernel`, `Adler32Kernel` as `adler32_kernel` in
`Inflate.Proofs.Adler32Kernel`.
-/
import Inflate.Proofs.Adler32Math
import Inflate.Checksum
open Aeneas Aeneas.Std Result

namespace inflate_decoder

/-- A check from its two sums, high above low. -/
def pack (s : Nat × Nat) : Nat := s.2 * 65536 + s.1

/-- A check's two sums, low and high. -/
def unpack (check : Nat) : Nat × Nat := (check % 65536, check / 65536)

/-- RFC 1952's register after a list of bytes, from any register. -/
def crcRegister (register : Nat) (l : List Nat) : Nat :=
  ((l.map UInt8.ofNat).foldl Inflate.Spec.crcByte (UInt32.ofNat register)).toNat

/-- The NEON Adler-32 kernel consumes some leading bytes and returns the check after them. -/
def Adler32Kernel : Prop :=
  ∀ (check : Std.U32) (bytes : Slice Std.U8),
    (unpack check.val).1 < 65521 → (unpack check.val).2 < 65521 →
    arch.aarch64.adler32 check bytes ⦃ r =>
      r.1.val ≤ bytes.length ∧
        r.2.val = pack ((nats (bytes.val.take r.1.val)).foldl adlerStep (unpack check.val)) ⦄

/-- The NEON CRC-32 kernel either declines and leaves the register as it was, or runs over all
the bytes and returns the register after them. -/
def Crc32Kernel : Prop :=
  ∀ (register : Std.U32) (bytes : Slice Std.U8),
    arch.aarch64.crc32 register bytes ⦃ r =>
      (r.1 = true → r.2.val = crcRegister register.val (nats bytes.val)) ∧
        (r.1 = false → r.2 = register) ⦄

end inflate_decoder
