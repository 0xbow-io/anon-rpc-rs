module
public import ArmA64.Asl

/-!
# The SHA-2, SHA-3, AES and PMULL instructions

Each definition is the `Execute` pseudocode of the instruction's file in Arm's A64 ISA XML
release 2026-09, and the shared functions it calls are those of `shared_pseudocode.xml`
(`shared/functions/crypto`). An instruction's arguments are its register operands in the order
`d`, `n`, `m` (and `a`), each the 128-bit value `V[x]` holds when it starts; the result is the
value it writes to `V[d]`. The `Decode` feature checks (`FEAT_SHA256`, `FEAT_SHA512`,
`FEAT_SHA3`) and `AArch64_CheckFPAdvSIMDEnabled()` are the conditions under which the
instruction executes at all, outside these definitions: the kernels run only after the Rust has
checked the feature.

- `sha256h_advsimd.xml`, `sha256h2_advsimd.xml`, `sha256su0_advsimd.xml`,
  `sha256su1_advsimd.xml` (`FEAT_SHA256`), with `SHA256hash`, `SHAchoose`, `SHAmajority`,
  `SHA256hashSIGMA0` and `SHA256hashSIGMA1`.
- `sha512h_advsimd.xml`, `sha512h2_advsimd.xml`, `sha512su0_advsimd.xml`,
  `sha512su1_advsimd.xml` (`FEAT_SHA512`).
- `eor3_advsimd.xml`, `rax1_advsimd.xml`, `xar_advsimd.xml`, `bcax_advsimd.xml` (`FEAT_SHA3`).
- `aese_advsimd.xml` and `aesmc_advsimd.xml` (`FEAT_AES`), with `AESSubBytes`, `AESShiftRows`
  and `AESMixColumns`, and `pmull_advsimd.xml` at `size = '11'` (`FEAT_PMULL`), with
  `PolynomialMult`.

`AESSubBytes` reads the S-box `GF2_sbox`, whose 256 octets are FIPS 197's Table 4, and
`AESMixColumns` multiplies by `{02}` and `{03}` through `FFmul02` and `FFmul03`, whose tables are
`{02} • b` and `{03} • b` in GF(2^8). Here those products are computed as FIPS 197 section 4.2's
`XTIMES`, which equals Arm's tables entry by entry; the known answers check both.
-/

@[expose] public section

namespace ArmA64

/-- `SHAchoose(x, y, z) = ((y XOR z) AND x) XOR z`. -/
def SHAchoose (x y z : BitVec 32) : BitVec 32 := ((y ^^^ z) &&& x) ^^^ z

/-- `SHAmajority{N}(x, y, z) = (x AND y) OR ((x OR y) AND z)`, `N` 32 or 64. -/
def SHAmajority {N : Nat} (x y z : BitVec N) : BitVec N := (x &&& y) ||| ((x ||| y) &&& z)

/-- `SHA256hashSIGMA0(x) = ROR(x, 2) XOR ROR(x, 13) XOR ROR(x, 22)`. -/
def SHA256hashSIGMA0 (x : BitVec 32) : BitVec 32 := ROR x 2 ^^^ ROR x 13 ^^^ ROR x 22

/-- `SHA256hashSIGMA1(x) = ROR(x, 6) XOR ROR(x, 11) XOR ROR(x, 25)`. -/
def SHA256hashSIGMA1 (x : BitVec 32) : BitVec 32 := ROR x 6 ^^^ ROR x 11 ^^^ ROR x 25

/-- Iteration `e` of `SHA256hash`'s loop on `(x, y)`:

```
chs = SHAchoose(y[31:0], y[63:32], y[95:64]);
maj = SHAmajority{32}(x[31:0], x[63:32], x[95:64]);
t   = y[127:96] + SHA256hashSIGMA1(y[31:0]) + chs + w[e*:32];
x[127:96] = t + x[127:96];
y[127:96] = t + SHA256hashSIGMA0(x[31:0]) + maj;
let yx : bits(256) = ROL(y :: x, 32);
(y, x) = (yx[128+:128], yx[0+:128]);
``` -/
def SHA256hashStep (w : BitVec 128) (e : Nat) (xy : BitVec 128 × BitVec 128) :
    BitVec 128 × BitVec 128 :=
  let x := xy.1
  let y := xy.2
  let chs := SHAchoose (slice y 31 0) (slice y 63 32) (slice y 95 64)
  let maj := SHAmajority (slice x 31 0) (slice x 63 32) (slice x 95 64)
  let t : BitVec 32 := slice y 127 96 + SHA256hashSIGMA1 (slice y 31 0) + chs + elem w e 32
  let x := setBits x 127 96 (t + slice x 127 96)
  let y := setBits y 127 96 (t + SHA256hashSIGMA0 (slice x 31 0) + maj)
  let yx : BitVec 256 := ROL (y ++ x) 32
  (yx.extractLsb' 0 128, yx.extractLsb' 128 128)

/-- `SHA256hash(x_in, y_in, w, part1)`: `for e = 0 to 3` of `SHA256hashStep` from
`(x_in, y_in)`, then `x` if `part1`, else `y`. -/
def SHA256hash (x_in y_in w : BitVec 128) (part1 : Bool) : BitVec 128 :=
  let xy := forLoop 4 (SHA256hashStep w) (x_in, y_in)
  if part1 then xy.1 else xy.2

/-- `SHA256H Qd, Qn, Vm.4S`: `V[d] = SHA256hash(V[d], V[n], V[m], TRUE)`. -/
def SHA256H (d n m : BitVec 128) : BitVec 128 := SHA256hash d n m true

/-- `SHA256H2 Qd, Qn, Vm.4S`: `V[d] = SHA256hash(V[n], V[d], V[m], FALSE)`. -/
def SHA256H2 (d n m : BitVec 128) : BitVec 128 := SHA256hash n d m false

/-- `SHA256SU0 Vd.4S, Vn.4S`:

```
let operand1 : bits(128) = V{}(d);
let operand2 : bits(128) = V{}(n);
let T : bits(128) = operand2[31:0] :: operand1[127:32];
for e = 0 to 3 do
    elt = T[e*:32];
    elt = ROR(elt, 7) XOR ROR(elt, 18) XOR LSR(elt, 3);
    result[e*:32] = elt + operand1[e*:32];
end;
``` -/
def SHA256SU0 (d n : BitVec 128) : BitVec 128 :=
  let operand1 := d
  let operand2 := n
  let T : BitVec 128 := slice operand2 31 0 ++ slice operand1 127 32
  forLoop 4 (fun e result =>
    let elt := elem T e 32
    let elt := ROR elt 7 ^^^ ROR elt 18 ^^^ LSR elt 3
    setElem result e 32 (elt + elem operand1 e 32)) (Zeros 128)

/-- `SHA256SU1 Vd.4S, Vn.4S, Vm.4S`:

```
let operand1 : bits(128) = V{}(d);
let operand2 : bits(128) = V{}(n);
let operand3 : bits(128) = V{}(m);
let T0 : bits(128) = operand3[31:0] :: operand2[127:32];
T1 = operand3[127:64];
for e = 0 to 1 do
    elt = T1[e*:32];
    elt = ROR(elt, 17) XOR ROR(elt, 19) XOR LSR(elt, 10);
    elt = elt + operand1[e*:32] + T0[e*:32];
    result[e*:32] = elt;
end;
T1 = result[63:0];
for e = 2 to 3 do
    elt = T1[(e - 2)*:32];
    elt = ROR(elt, 17) XOR ROR(elt, 19) XOR LSR(elt, 10);
    elt = elt + operand1[e*:32] + T0[e*:32];
    result[e*:32] = elt;
end;
``` -/
def SHA256SU1 (d n m : BitVec 128) : BitVec 128 :=
  let operand1 := d
  let operand2 := n
  let operand3 := m
  let T0 : BitVec 128 := slice operand3 31 0 ++ slice operand2 127 32
  let T1 : BitVec 64 := slice operand3 127 64
  let result := forLoop 2 (fun e result =>
    let elt := elem T1 e 32
    let elt := ROR elt 17 ^^^ ROR elt 19 ^^^ LSR elt 10
    let elt := elt + elem operand1 e 32 + elem T0 e 32
    setElem result e 32 elt) (Zeros 128)
  let T1 : BitVec 64 := slice result 63 0
  forLoop 2 (fun i result =>
    let e := i + 2
    let elt := elem T1 (e - 2) 32
    let elt := ROR elt 17 ^^^ ROR elt 19 ^^^ LSR elt 10
    let elt := elt + elem operand1 e 32 + elem T0 e 32
    setElem result e 32 elt) result

/-- `SHA512H Qd, Qn, Vm.2D`:

```
let x : bits(128) = V{}(n);
let y : bits(128) = V{}(m);
let w : bits(128) = V{}(d);
MSigma1 =  ROR(y[127:64], 14) XOR ROR(y[127:64], 18) XOR ROR(y[127:64], 41);
Vtmp[127:64] =  (y[127:64] AND x[63:0]) XOR (NOT(y[127:64]) AND x[127:64]);
Vtmp[127:64] = (Vtmp[127:64] + MSigma1 +  w[127:64]);
tmp = Vtmp[127:64] + y[63:0];
MSigma1 = ROR(tmp, 14) XOR ROR(tmp, 18) XOR ROR(tmp, 41);
Vtmp[63:0] = (tmp AND y[127:64]) XOR (NOT(tmp) AND x[63:0]);
Vtmp[63:0] = (Vtmp[63:0] + MSigma1 + w[63:0]);
V{128}(d) =  Vtmp;
``` -/
def SHA512H (d n m : BitVec 128) : BitVec 128 :=
  let x := n
  let y := m
  let w := d
  let MSigma1 : BitVec 64 :=
    ROR (slice y 127 64) 14 ^^^ ROR (slice y 127 64) 18 ^^^ ROR (slice y 127 64) 41
  let Vtmp := setBits (Zeros 128) 127 64
    ((slice y 127 64 &&& slice x 63 0) ^^^ (~~~(slice y 127 64) &&& slice x 127 64))
  let Vtmp := setBits Vtmp 127 64 (slice Vtmp 127 64 + MSigma1 + slice w 127 64)
  let tmp : BitVec 64 := slice Vtmp 127 64 + slice y 63 0
  let MSigma1 : BitVec 64 := ROR tmp 14 ^^^ ROR tmp 18 ^^^ ROR tmp 41
  let Vtmp := setBits Vtmp 63 0 ((tmp &&& slice y 127 64) ^^^ (~~~tmp &&& slice x 63 0))
  setBits Vtmp 63 0 (slice Vtmp 63 0 + MSigma1 + slice w 63 0)

/-- `SHA512H2 Qd, Qn, Vm.2D`:

```
let x : bits(128) = V{}(n);
let y : bits(128) = V{}(m);
let w : bits(128) = V{}(d);
NSigma0 =  ROR(y[63:0], 28) XOR ROR(y[63:0], 34) XOR ROR(y[63:0], 39);
Vtmp[127:64] = SHAmajority{64}(x[63:0], y[127:64], y[63:0]);
Vtmp[127:64] = (Vtmp[127:64] + NSigma0 +  w[127:64]);
NSigma0 =  ROR(Vtmp[127:64], 28) XOR ROR(Vtmp[127:64], 34) XOR ROR(Vtmp[127:64], 39);
Vtmp[63:0] = SHAmajority{64}(Vtmp[127:64], y[63:0], y[127:64]);
Vtmp[63:0] =   (Vtmp[63:0] + NSigma0 + w[63:0]);
V{128}(d) = Vtmp;
``` -/
def SHA512H2 (d n m : BitVec 128) : BitVec 128 :=
  let x := n
  let y := m
  let w := d
  let NSigma0 : BitVec 64 :=
    ROR (slice y 63 0) 28 ^^^ ROR (slice y 63 0) 34 ^^^ ROR (slice y 63 0) 39
  let Vtmp := setBits (Zeros 128) 127 64 (SHAmajority (slice x 63 0) (slice y 127 64) (slice y 63 0))
  let Vtmp := setBits Vtmp 127 64 (slice Vtmp 127 64 + NSigma0 + slice w 127 64)
  let NSigma0 : BitVec 64 :=
    ROR (slice Vtmp 127 64) 28 ^^^ ROR (slice Vtmp 127 64) 34 ^^^ ROR (slice Vtmp 127 64) 39
  let Vtmp := setBits Vtmp 63 0 (SHAmajority (slice Vtmp 127 64) (slice y 63 0) (slice y 127 64))
  setBits Vtmp 63 0 (slice Vtmp 63 0 + NSigma0 + slice w 63 0)

/-- `SHA512SU0 Vd.2D, Vn.2D`:

```
let x : bits(128) = V{}(n);
let w : bits(128) = V{}(d);
sig0 = ROR(w[127:64], 1) XOR ROR(w[127:64], 8) XOR ('0000000'::w[127:71]);
Vtmp[63:0] = w[63:0] + sig0;
sig0 = ROR(x[63:0], 1) XOR ROR(x[63:0], 8) XOR ('0000000'::x[63:7]);
Vtmp[127:64] = w[127:64] + sig0;
V{128}(d) = Vtmp;
``` -/
def SHA512SU0 (d n : BitVec 128) : BitVec 128 :=
  let x := n
  let w := d
  let sig0 : BitVec 64 :=
    ROR (slice w 127 64) 1 ^^^ ROR (slice w 127 64) 8 ^^^ (0#7 ++ slice w 127 71)
  let Vtmp := setBits (Zeros 128) 63 0 (slice w 63 0 + sig0)
  let sig0 : BitVec 64 := ROR (slice x 63 0) 1 ^^^ ROR (slice x 63 0) 8 ^^^ (0#7 ++ slice x 63 7)
  setBits Vtmp 127 64 (slice w 127 64 + sig0)

/-- `SHA512SU1 Vd.2D, Vn.2D, Vm.2D`:

```
let x : bits(128) = V{}(n);
let y : bits(128) = V{}(m);
let w : bits(128) = V{}(d);
sig1 = ROR(x[127:64], 19) XOR ROR(x[127:64], 61) XOR ('000000'::x[127:70]);
Vtmp[127:64] = w[127:64] + sig1 + y[127:64];
sig1 = ROR(x[63:0], 19) XOR ROR(x[63:0], 61) XOR ('000000'::x[63:6]);
Vtmp[63:0] = w[63:0] + sig1 + y[63:0];
V{128}(d) = Vtmp;
``` -/
def SHA512SU1 (d n m : BitVec 128) : BitVec 128 :=
  let x := n
  let y := m
  let w := d
  let sig1 : BitVec 64 :=
    ROR (slice x 127 64) 19 ^^^ ROR (slice x 127 64) 61 ^^^ (0#6 ++ slice x 127 70)
  let Vtmp := setBits (Zeros 128) 127 64 (slice w 127 64 + sig1 + slice y 127 64)
  let sig1 : BitVec 64 := ROR (slice x 63 0) 19 ^^^ ROR (slice x 63 0) 61 ^^^ (0#6 ++ slice x 63 6)
  setBits Vtmp 63 0 (slice w 63 0 + sig1 + slice y 63 0)

/-- `EOR3 Vd.16B, Vn.16B, Vm.16B, Va.16B`: `operand1 = V[m]`, `operand2 = V[n]`,
`operand3 = V[a]`, and `V[d] = operand2 XOR operand1 XOR operand3`. -/
def EOR3 (n m a : BitVec 128) : BitVec 128 :=
  let operand1 := m
  let operand2 := n
  let operand3 := a
  operand2 ^^^ operand1 ^^^ operand3

/-- `RAX1 Vd.2D, Vn.2D, Vm.2D`: `V[d] = Vn XOR (ROL(Vm[127:64], 1)::ROL(Vm[63:0], 1))`. -/
def RAX1 (n m : BitVec 128) : BitVec 128 :=
  n ^^^ (ROL (slice m 127 64) 1 ++ ROL (slice m 63 0) 1)

/-- `XAR Vd.2D, Vn.2D, Vm.2D, #imm6`: `tmp = Vn XOR Vm`, and
`V[d] = ROR(tmp[127:64], UInt(imm6))::ROR(tmp[63:0], UInt(imm6))`. -/
def XAR (n m : BitVec 128) (imm6 : Nat) : BitVec 128 :=
  let tmp := n ^^^ m
  ROR (slice tmp 127 64) imm6 ++ ROR (slice tmp 63 0) imm6

/-- `BCAX Vd.16B, Vn.16B, Vm.16B, Va.16B`: `operand1 = V[m]`, `operand2 = V[n]`,
`operand3 = V[a]`, and `V[d] = operand2 XOR (operand1 AND NOT(operand3))`. -/
def BCAX (n m a : BitVec 128) : BitVec 128 :=
  let operand1 := m
  let operand2 := n
  let operand3 := a
  operand2 ^^^ (operand1 &&& ~~~operand3)

/-- `GF2_sbox`, the S-box `AESSubBytes` indexes: FIPS 197 Table 4, entry `16x + y`. -/
def sbox : List (BitVec 8) := [
  0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
  0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
  0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
  0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
  0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
  0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
  0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
  0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
  0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
  0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
  0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
  0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
  0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
  0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
  0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
  0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16]

/-- `AESSubBytes(op)`: `out[i*:8] = GF2_sbox[UInt(op[i*:8])*:8]` for `i = 0` to `15`. -/
def AESSubBytes (op : BitVec 128) : BitVec 128 :=
  forLoop 16 (fun i out => setElem out i 8 (sbox.getD (elem op i 8).toNat 0)) (Zeros 128)

/-- `AESShiftRows(op)`, as the concatenation the pseudocode returns, from its top octet down:
`op[88+:8] : op[48+:8] : op[8+:8] : op[96+:8] : op[56+:8] : op[16+:8] : op[104+:8] :
op[64+:8] : op[24+:8] : op[112+:8] : op[72+:8] : op[32+:8] : op[120+:8] : op[80+:8] :
op[40+:8] : op[0+:8]`. -/
def AESShiftRows (op : BitVec 128) : BitVec 128 :=
  elem op 11 8 ++ elem op 6 8 ++ elem op 1 8 ++ elem op 12 8 ++
  elem op 7 8 ++ elem op 2 8 ++ elem op 13 8 ++ elem op 8 8 ++
  elem op 3 8 ++ elem op 14 8 ++ elem op 9 8 ++ elem op 4 8 ++
  elem op 15 8 ++ elem op 10 8 ++ elem op 5 8 ++ elem op 0 8

/-- `FFmul02(b)`, `{02} • b` in GF(2^8): `b` shifted left, with `{1b}` added when its top bit
was set. -/
def FFmul02 (b : BitVec 8) : BitVec 8 := (b <<< 1) ^^^ (if b.getLsbD 7 then 0x1b else 0)

/-- `FFmul03(b)`, `{03} • b = {02} • b ⊕ b`. -/
def FFmul03 (b : BitVec 8) : BitVec 8 := FFmul02 b ^^^ b

/-- `AESMixColumns(op)`: with `in_r[c*:8] = op[(4c + r)*:8]`, row `r` of column `c` becomes
`FFmul02(in_r) ⊕ FFmul03(in_{r+1}) ⊕ in_{r+2} ⊕ in_{r+3}`, rows mod 4, and the result's octet
`4c + r` is `out_r[c*:8]`. -/
def AESMixColumns (op : BitVec 128) : BitVec 128 :=
  forLoop 16 (fun i out =>
    let c := i / 4
    let r := i % 4
    let a (k : Nat) := elem op (4 * c + (r + k) % 4) 8
    setElem out i 8 (FFmul02 (a 0) ^^^ FFmul03 (a 1) ^^^ a 2 ^^^ a 3)) (Zeros 128)

/-- `AESE Vd.16B, Vn.16B`: `result = AESSubBytes(AESShiftRows(V[d] EOR V[n]))`. -/
def AESE (d n : BitVec 128) : BitVec 128 := AESSubBytes (AESShiftRows (d ^^^ n))

/-- `AESMC Vd.16B, Vn.16B`: `result = AESMixColumns(V[n])`. -/
def AESMC (n : BitVec 128) : BitVec 128 := AESMixColumns n

/-- `PolynomialMult(op1, op2)` for 64-bit operands: `result = result EOR LSL(extended_op2, i)`
for each set bit `i` of `op1`, from `result = Zeros(128)` and
`extended_op2 = ZeroExtend(op2, 128)`. -/
def PolynomialMult (op1 op2 : BitVec 64) : BitVec 128 :=
  let extended_op2 : BitVec 128 := ZeroExtend 128 op2
  forLoop 64 (fun i result =>
    if op1.getLsbD i then result ^^^ LSL extended_op2 i else result) (Zeros 128)

/-- `PMULL Vd.1Q, Vn.1D, Vm.1D` (`part = 0`) and `PMULL2 Vd.1Q, Vn.2D, Vm.2D` (`part = 1`):
`PolynomialMult` of element `part` of each operand. -/
def PMULL (part : Nat) (n m : BitVec 128) : BitVec 128 :=
  PolynomialMult (elem n part 64) (elem m part 64)

end ArmA64
