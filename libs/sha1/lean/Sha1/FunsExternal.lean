/-
The items the extraction reaches and Aeneas's library does not define, written by hand.
`check.sh` fails when the extraction needs any other.

- `core::slice::from_ref` is the one-element slice of its argument.
- `<[T]>::as_chunks::<N>` splits the slice into its whole `N`-element arrays, in order, and the
  shorter rest. Rust rejects `N = 0` at compile time; the model fails there.
- The FEAT_SHA1 kernel (`src/aarch64.rs`) is extracted. Its intrinsics are the instructions Arm's
  Neon intrinsics reference names, through the models of Arm's pseudocode in `lean/arm-a64`
  (`ArmA64.Sha1`, `ArmA64.Intrinsics`); a lane index outside the range Rust accepts at compile
  time fails. A `p128` is a `u128`, whose bits are the vector's. They are declared in the
  namespace `sha1`, where the extraction's names resolve. Whether the CPU has `FEAT_SHA1`, and
  `FEAT_AES` for the kernel's 128-bit moves, is fixed for a run but unknown here, so
  `aarch64::available` reads the opaque `cpuHasSha1`, and a proof about `compress` covers both
  the kernel and the portable path.
-/
module
public import Aeneas
public import Sha1.Types
public import ArmA64.Sha1
public import ArmA64.Intrinsics
@[expose] public section
open Aeneas Aeneas.Std Result
open sha1

@[rust_fun "core::slice::raw::from_ref"]
def core.slice.raw.from_ref {T : Type _} (x : T) : Result (Slice T) :=
  ok (Slice.from [x] (by simp; scalar_tac))

/-- Chunk `i` of `l` in `N`-element pieces, while `N (i + 1) ≤ |l|`. -/
def chunkOf {T : Type _} (N : Std.Usize) (l : List T) (i : Fin (l.length / N.val)) : Array T N :=
  Array.from ((l.drop (N.val * i.val)).take N.val) (by
    have h1 : N.val * (i.val + 1) ≤ N.val * (l.length / N.val) := Nat.mul_le_mul_left _ i.isLt
    have h2 : N.val * (l.length / N.val) ≤ l.length := Nat.mul_div_le l.length N.val
    rw [Nat.mul_succ] at h1
    simp only [List.length_take, List.length_drop]
    omega)

@[rust_fun "core::slice::{[@T]}::as_chunks"]
def core.slice.Slice.as_chunks {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Slice (Array T N) × Slice T) :=
  if N.val = 0 then fail .panic else
    ok (Slice.from ((List.finRange (s.val.length / N.val)).map (chunkOf N s.val)) (by
        have := s.property
        have := Nat.div_le_self s.val.length N.val
        simp only [List.length_map, List.length_finRange]
        omega),
      Slice.from (s.val.drop (N.val * (s.val.length / N.val))) (by
        have := s.property
        simp only [List.length_drop]
        omega))

/-- Whether the CPU running the code has `FEAT_SHA1` and `FEAT_AES`: fixed for a run, unknown to
the proofs. -/
opaque cpuHasSha1 : Bool

def aarch64.available : Result Bool := ok cpuHasSha1

namespace sha1

open core.core_arch.arm_shared.neon

def core.core_arch.arm_shared.neon.generated.vaddq_u32 (a b : uint32x4_t) : Result uint32x4_t :=
  ok (ArmA64.vaddq_u32 a b)

def core.core_arch.arm_shared.neon.generated.vdupq_n_u32 (value : Std.U32) : Result uint32x4_t :=
  ok (ArmA64.vdupq_n_u32 value.bv)

def core.core_arch.arm_shared.neon.generated.vgetq_lane_u32 (IMM5 : Std.I32) (v : uint32x4_t) :
    Result Std.U32 :=
  if 0 ≤ IMM5.val ∧ IMM5.val ≤ 3 then ok ⟨ArmA64.vgetq_lane_u32 IMM5.val.toNat v⟩
  else fail .panic

def core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_p128 (a : Std.U128) :
    Result uint32x4_t :=
  ok (ArmA64.vreinterpretq_p128 a.bv)

def core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_p128 (a : Std.U128) :
    Result uint8x16_t :=
  ok (ArmA64.vreinterpretq_p128 a.bv)

def core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u8 (a : uint8x16_t) :
    Result uint32x4_t :=
  ok (ArmA64.vreinterpretq a)

def core.core_arch.arm_shared.neon.generated.vrev32q_u8 (a : uint8x16_t) : Result uint8x16_t :=
  ok (ArmA64.vrev32q_u8 a)

def core.core_arch.arm_shared.neon.generated.vsha1cq_u32 (hash_abcd : uint32x4_t)
    (hash_e : Std.U32) (wk : uint32x4_t) : Result uint32x4_t :=
  ok (ArmA64.vsha1cq_u32 hash_abcd hash_e.bv wk)

def core.core_arch.arm_shared.neon.generated.vsha1pq_u32 (hash_abcd : uint32x4_t)
    (hash_e : Std.U32) (wk : uint32x4_t) : Result uint32x4_t :=
  ok (ArmA64.vsha1pq_u32 hash_abcd hash_e.bv wk)

def core.core_arch.arm_shared.neon.generated.vsha1mq_u32 (hash_abcd : uint32x4_t)
    (hash_e : Std.U32) (wk : uint32x4_t) : Result uint32x4_t :=
  ok (ArmA64.vsha1mq_u32 hash_abcd hash_e.bv wk)

def core.core_arch.arm_shared.neon.generated.vsha1h_u32 (hash_e : Std.U32) : Result Std.U32 :=
  ok ⟨ArmA64.vsha1h_u32 hash_e.bv⟩

def core.core_arch.arm_shared.neon.generated.vsha1su0q_u32 (w0_3 w4_7 w8_11 : uint32x4_t) :
    Result uint32x4_t :=
  ok (ArmA64.vsha1su0q_u32 w0_3 w4_7 w8_11)

def core.core_arch.arm_shared.neon.generated.vsha1su1q_u32 (tw0_3 w12_15 : uint32x4_t) :
    Result uint32x4_t :=
  ok (ArmA64.vsha1su1q_u32 tw0_3 w12_15)

end sha1
