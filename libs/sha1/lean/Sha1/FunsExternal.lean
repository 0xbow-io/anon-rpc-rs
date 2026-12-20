/-
The items the extraction reaches and Aeneas's library does not define, written by hand.
`check.sh` fails when the extraction needs any other.

- `core::slice::from_ref` is the one-element slice of its argument.
- `<[T]>::as_chunks::<N>` splits the slice into its whole `N`-element arrays, in order, and the
  shorter rest. Rust rejects `N = 0` at compile time; the model fails there.
- The FEAT_SHA1 kernel (`src/aarch64.rs`) stays out of the extraction: its intrinsics have no
  model here, and the fuzz differential (`libs/sha1/fuzz`) checks it against the portable code
  and RustCrypto's `sha1`. Whether the CPU has `FEAT_SHA1`, and `FEAT_AES` for the kernel's
  128-bit moves, is fixed for a run but unknown here, so `aarch64::available` reads the opaque
  `cpuHasSha1`, and `aarch64::compress` is the opaque `kernelCompress`. A proof about the hasher covers the portable path outright, and the kernel's
  path under `KernelOk` (`Sha1.Proofs.Compress`), the statement the fuzz differential checks.
-/
module
public import Aeneas
public import Sha1.Types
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

instance : Nonempty (Result (Array Std.U32 5#usize)) := ⟨fail .panic⟩

/-- What the FEAT_SHA1 kernel returns for a state and its blocks: unknown to the proofs. -/
opaque kernelCompress : Array Std.U32 5#usize → Slice (Array Std.U8 64#usize) →
  Result (Array Std.U32 5#usize)

def aarch64.available : Result Bool := ok cpuHasSha1

def aarch64.compress (state : Array Std.U32 5#usize) (blocks : Slice (Array Std.U8 64#usize)) :
    Result (Array Std.U32 5#usize) :=
  kernelCompress state blocks
