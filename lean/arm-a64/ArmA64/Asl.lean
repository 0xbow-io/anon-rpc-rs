module
/-!
# ASL bit-vector primitives

The pseudocode of Arm's A64 ISA XML release 2026-09 (the archive
`ISA_A64_xml_A_profile-2026-09.tar.gz` from developer.arm.com, whose files name the 2026-06
directory; Arm's ASL 1.0) operates on `bits(N)`, an `N`-bit vector whose bit 0 is the least
significant. Here `bits(N)` is `BitVec N`, and each ASL operation the SHA-2, SHA-3 and Advanced
SIMD instructions use is defined as the text uses it:

- `x[hi:lo]` is `slice x hi lo`, and `x[e*:n]`, element `e` of size `n`, is `elem x e n`; an
  assignment to either is `setSlice`.
- `a :: b` (concatenation, `a` above `b`) is Lean's `a ++ b`; `AND`, `OR`, `XOR` and `NOT` are
  `&&&`, `|||`, `^^^` and `~~~`; `+` on `bits(N)` is addition modulo `2^N`.
- `ROR`, `ROL`, `LSR` and `LSL` are ASL standard-library functions, which the XML release uses
  without printing. They are transcribed from Arm DDI 0487's shared pseudocode
  (`shared/functions/common`): `ROR(x, 0) = x`, otherwise `ROR_C`'s result
  `LSR(x, m) OR LSL(x, N - m)` with `m = shift MOD N`; `LSR` and `LSL` through `LSR_C` and
  `LSL_C`, which shift into a zero-extended `shift + N`-bit vector and take `N` bits of it; and
  `ROL(x, shift) = ROR(x, N - shift)` for `0 < shift ≤ N`. The hardware known answers
  (`ArmA64Kat`) check every instruction built on them.
- A `var` of type `bits(N)` that the pseudocode declares without a value starts here as zeros.
  Each instruction below writes every bit of such a variable before reading it, so the starting
  value never reaches a result.
-/

@[expose] public section

namespace ArmA64

/-- `x[hi:lo]`: bits `lo` to `hi` of `x`. -/
def slice {N : Nat} (x : BitVec N) (hi lo : Nat) : BitVec (hi + 1 - lo) :=
  x.extractLsb' lo (hi + 1 - lo)

/-- `x[e*:n]`: bits `e * n` to `e * n + n - 1` of `x`, element `e` of size `n`. -/
def elem {N : Nat} (x : BitVec N) (e n : Nat) : BitVec n :=
  x.extractLsb' (e * n) n

/-- `x` with its `w` bits from bit `lo` replaced by `v`: the assignment `x[lo + w - 1:lo] = v`,
and `x[e*:n] = v` for `lo = e * n` and `w = n`. -/
def setSlice {N : Nat} (x : BitVec N) (lo w : Nat) (v : BitVec w) : BitVec N :=
  (x &&& ~~~((BitVec.allOnes w).setWidth N <<< lo)) ||| (v.setWidth N <<< lo)

/-- `x[e*:n] = v`. -/
def setElem {N : Nat} (x : BitVec N) (e n : Nat) (v : BitVec n) : BitVec N :=
  setSlice x (e * n) n v

/-- `ZeroExtend{M}(x)`: `x` with `M - N` zero bits above it. -/
def ZeroExtend {N : Nat} (M : Nat) (x : BitVec N) : BitVec M := x.setWidth M

/-- `Zeros{N}()`. -/
def Zeros (N : Nat) : BitVec N := 0#N

/-- `LSL_C(x, shift)` for `0 < shift < 256`: `extended_x = x :: Zeros(shift)`, the result
`extended_x[N-1:0]` and the carry `extended_x[N]`. -/
def LSL_C {N : Nat} (x : BitVec N) (shift : Nat) : BitVec N × Bool :=
  let extended_x : BitVec (N + shift) := x ++ Zeros shift
  (extended_x.extractLsb' 0 N, extended_x.getLsbD N)

/-- `LSL(x, shift)`: `x` if `shift = 0`, else `LSL_C`'s result. -/
def LSL {N : Nat} (x : BitVec N) (shift : Nat) : BitVec N :=
  if shift = 0 then x else (LSL_C x shift).1

/-- `LSR_C(x, shift)` for `0 < shift < 256`: `extended_x = ZeroExtend(x, shift + N)`, the result
`extended_x[shift+N-1:shift]` and the carry `extended_x[shift-1]`. -/
def LSR_C {N : Nat} (x : BitVec N) (shift : Nat) : BitVec N × Bool :=
  let extended_x : BitVec (shift + N) := ZeroExtend (shift + N) x
  (extended_x.extractLsb' shift N, extended_x.getLsbD (shift - 1))

/-- `LSR(x, shift)`: `x` if `shift = 0`, else `LSR_C`'s result. -/
def LSR {N : Nat} (x : BitVec N) (shift : Nat) : BitVec N :=
  if shift = 0 then x else (LSR_C x shift).1

/-- `ROR_C(x, shift)` for `0 < shift < 256`: `m = shift MOD N`, the result
`LSR(x, m) OR LSL(x, N - m)` and the carry, its top bit. -/
def ROR_C {N : Nat} (x : BitVec N) (shift : Nat) : BitVec N × Bool :=
  let m := shift % N
  let result := LSR x m ||| LSL x (N - m)
  (result, result.getLsbD (N - 1))

/-- `ROR(x, shift)`: `x` if `shift = 0`, else `ROR_C`'s result. -/
def ROR {N : Nat} (x : BitVec N) (shift : Nat) : BitVec N :=
  if shift = 0 then x else (ROR_C x shift).1

/-- `ROL(x, shift)` for `0 ≤ shift ≤ N`: `x` if `shift = 0`, else `ROR(x, N - shift)`. -/
def ROL {N : Nat} (x : BitVec N) (shift : Nat) : BitVec N :=
  if shift = 0 then x else ROR x (N - shift)

end ArmA64

namespace ArmA64

/-- `x[hi:lo] = v`. -/
def setBits {N : Nat} (x : BitVec N) (hi lo : Nat) (v : BitVec (hi + 1 - lo)) : BitVec N :=
  setSlice x lo (hi + 1 - lo) v

/-- `for e = 0 to n - 1 do body end`, the loop state threaded through `body e` in order. -/
def forLoop {α : Type} (n : Nat) (body : Nat → α → α) (init : α) : α :=
  (List.range n).foldl (fun s e => body e s) init

end ArmA64
