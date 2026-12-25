module
public import ArmA64.Crypto

/-!
# The SHA-1 instructions and their intrinsics

Each definition is the `Execute` pseudocode of the instruction's file in Arm's A64 ISA XML
release 2026-09, in the conventions of `ArmA64.Crypto`: an instruction's arguments are its
register operands in the order `d`, `n`, `m`, each the value `V[x]` holds when it starts, and the
result is the value it writes to `V[d]`. The `Decode` check of `FEAT_SHA1` and
`AArch64_CheckFPAdvSIMDEnabled()` are the conditions under which the instruction runs at all,
outside these definitions.

- `sha1c_advsimd.xml`, `sha1p_advsimd.xml`, `sha1m_advsimd.xml`, with `SHAchoose`, `SHAparity`
  and `SHAmajority` (`shared/functions/crypto`).
- `sha1h_advsimd.xml`, `sha1su0_advsimd.xml`, `sha1su1_advsimd.xml`.

`SHA1C`, `SHA1P` and `SHA1M` differ only in the function of `X[63:32]`, `X[95:64]` and
`X[127:96]` they add, so `SHA1hash` holds their shared loop with that function as an argument.
Its `Sn` operand is 32 bits wide: `V{32}(n)`, the scalar `S` register.

The intrinsics follow Arm's Neon intrinsics reference as `ArmA64.Intrinsics` does. A `u32`
argument or result is the `S` register's 32 bits, and a `p128` is the 128-bit vector itself, so
`vreinterpretq_u32_p128` and `vreinterpretq_u8_p128` are no instruction. The hardware known
answers (`ArmA64Kat`, `vectors/sha1.txt`) run each intrinsic on the CPU and compare.
-/

@[expose] public section

namespace ArmA64

/-- `SHAparity(x, y, z) = x XOR y XOR z`. -/
def SHAparity (x y z : BitVec 32) : BitVec 32 := x ^^^ y ^^^ z

/-- Iteration `e` of the loop of `SHA1C`, `SHA1P` and `SHA1M` on `(X, Y)`, with `f` the
instruction's function (`SHAchoose`, `SHAparity` or `SHAmajority{32}`):

```
let t : bits(32) = f(X[63:32], X[95:64], X[127:96]);
Y = Y + ROL(X[31:0], 5) + t + W[e*:32];
X[63:32] = ROL(X[63:32], 30);
let yx : bits(160) = ROL(Y :: X, 32);
(Y, X) = (yx[128+:32], yx[0+:128]);
``` -/
def SHA1hashStep (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (W : BitVec 128) (e : Nat)
    (xy : BitVec 128 × BitVec 32) : BitVec 128 × BitVec 32 :=
  let X := xy.1
  let Y := xy.2
  let t := f (slice X 63 32) (slice X 95 64) (slice X 127 96)
  let Y := Y + ROL (slice X 31 0) 5 + t + elem W e 32
  let X := setBits X 63 32 (ROL (slice X 63 32) 30)
  let yx : BitVec 160 := ROL (Y ++ X) 32
  (yx.extractLsb' 0 128, yx.extractLsb' 128 32)

/-- `X = V{}(d)`, `Y = V{32}(n)`, `W = V{}(m)`, then `for e = 0 to 3` of `SHA1hashStep`, and
`V{}(d) = X`. -/
def SHA1hash (f : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (d : BitVec 128)
    (n : BitVec 32) (m : BitVec 128) : BitVec 128 :=
  (forLoop 4 (SHA1hashStep f m) (d, n)).1

/-- `SHA1C Qd, Sn, Vm.4S`: `SHA1hash` with `SHAchoose`. -/
def SHA1C (d : BitVec 128) (n : BitVec 32) (m : BitVec 128) : BitVec 128 :=
  SHA1hash SHAchoose d n m

/-- `SHA1P Qd, Sn, Vm.4S`: `SHA1hash` with `SHAparity`. -/
def SHA1P (d : BitVec 128) (n : BitVec 32) (m : BitVec 128) : BitVec 128 :=
  SHA1hash SHAparity d n m

/-- `SHA1M Qd, Sn, Vm.4S`: `SHA1hash` with `SHAmajority{32}`. -/
def SHA1M (d : BitVec 128) (n : BitVec 32) (m : BitVec 128) : BitVec 128 :=
  SHA1hash SHAmajority d n m

/-- `SHA1H Sd, Sn`: `let operand : bits(32) = V{}(n); V{}(d) = ROL(operand, 30);`. -/
def SHA1H (n : BitVec 32) : BitVec 32 :=
  let operand := n
  ROL operand 30

/-- `SHA1SU0 Vd.4S, Vn.4S, Vm.4S`:

```
let operand1 : bits(128) = V{}(d);
let operand2 : bits(128) = V{}(n);
let operand3 : bits(128) = V{}(m);
result = operand2[63:0] :: operand1[127:64];
result = result XOR operand1 XOR operand3;
V{}(d) = result;
``` -/
def SHA1SU0 (d n m : BitVec 128) : BitVec 128 :=
  let operand1 := d
  let operand2 := n
  let operand3 := m
  let result : BitVec 128 := slice operand2 63 0 ++ slice operand1 127 64
  result ^^^ operand1 ^^^ operand3

/-- `SHA1SU1 Vd.4S, Vn.4S`:

```
let operand1 : bits(128) = V{}(d);
let operand2 : bits(128) = V{}(n);
let T : bits(128) = operand1 XOR LSR(operand2, 32);
result[31:0] = ROL(T[31:0], 1);
result[63:32] = ROL(T[63:32], 1);
result[95:64] = ROL(T[95:64], 1);
result[127:96] = ROL(T[127:96], 1) XOR ROL(T[31:0], 2);
V{}(d) = result;
``` -/
def SHA1SU1 (d n : BitVec 128) : BitVec 128 :=
  let operand1 := d
  let operand2 := n
  let T := operand1 ^^^ LSR operand2 32
  let result := setBits (Zeros 128) 31 0 (ROL (slice T 31 0) 1)
  let result := setBits result 63 32 (ROL (slice T 63 32) 1)
  let result := setBits result 95 64 (ROL (slice T 95 64) 1)
  setBits result 127 96 (ROL (slice T 127 96) 1 ^^^ ROL (slice T 31 0) 2)

/-- `vsha1cq_u32(hash_abcd, hash_e, wk)`: `SHA1C Qd, Sn, Vm.4S` with `Qd = hash_abcd`,
`Sn = hash_e`, `Vm = wk`. -/
def vsha1cq_u32 (hash_abcd : BitVec 128) (hash_e : BitVec 32) (wk : BitVec 128) : BitVec 128 :=
  SHA1C hash_abcd hash_e wk

/-- `vsha1pq_u32(hash_abcd, hash_e, wk)`: `SHA1P Qd, Sn, Vm.4S` with `Qd = hash_abcd`,
`Sn = hash_e`, `Vm = wk`. -/
def vsha1pq_u32 (hash_abcd : BitVec 128) (hash_e : BitVec 32) (wk : BitVec 128) : BitVec 128 :=
  SHA1P hash_abcd hash_e wk

/-- `vsha1mq_u32(hash_abcd, hash_e, wk)`: `SHA1M Qd, Sn, Vm.4S` with `Qd = hash_abcd`,
`Sn = hash_e`, `Vm = wk`. -/
def vsha1mq_u32 (hash_abcd : BitVec 128) (hash_e : BitVec 32) (wk : BitVec 128) : BitVec 128 :=
  SHA1M hash_abcd hash_e wk

/-- `vsha1h_u32(hash_e)`: `SHA1H Sd, Sn` with `Sn = hash_e`. -/
def vsha1h_u32 (hash_e : BitVec 32) : BitVec 32 := SHA1H hash_e

/-- `vsha1su0q_u32(w0_3, w4_7, w8_11)`: `SHA1SU0 Vd.4S, Vn.4S, Vm.4S` with `Vd = w0_3`,
`Vn = w4_7`, `Vm = w8_11`. -/
def vsha1su0q_u32 (w0_3 w4_7 w8_11 : BitVec 128) : BitVec 128 := SHA1SU0 w0_3 w4_7 w8_11

/-- `vsha1su1q_u32(tw0_3, w12_15)`: `SHA1SU1 Vd.4S, Vn.4S` with `Vd = tw0_3`, `Vn = w12_15`. -/
def vsha1su1q_u32 (tw0_3 w12_15 : BitVec 128) : BitVec 128 := SHA1SU1 tw0_3 w12_15

/-- `vreinterpretq_u32_p128(a)`, `vreinterpretq_u8_p128(a)`: no instruction; the `p128`'s bit `i`
is the vector's bit `i`. -/
def vreinterpretq_p128 (a : BitVec 128) : BitVec 128 := a

end ArmA64
