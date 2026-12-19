module
public import ArmA64.Asl

/-!
# The SHA-256 instructions

Transcribed from the "Operation" sections of the Intel 64 and IA-32 Architectures Software
Developer's Manual, volume 2: `SHA256RNDS2`, `SHA256MSG1` and `SHA256MSG2`. The functions `Ch`,
`Maj`, `Σ0`, `Σ1`, `σ0` and `σ1` are the manual's volume 1 section on the SHA extensions, which takes
them from FIPS 180-4; its `ROR` and `SHR` are `ArmA64.Asl`'s rotation and logical shift.
-/

@[expose] public section

namespace X86_64

open ArmA64 (slice ROR LSR)

/-- `Ch(E, F, G) = (E AND F) XOR ((NOT E) AND G)`. -/
def Ch (E F G : BitVec 32) : BitVec 32 := (E &&& F) ^^^ (~~~E &&& G)

/-- `Maj(A, B, C) = (A AND B) XOR (A AND C) XOR (B AND C)`. -/
def Maj (A B C : BitVec 32) : BitVec 32 := (A &&& B) ^^^ (A &&& C) ^^^ (B &&& C)

/-- `Σ0(A) = (A ROR 2) XOR (A ROR 13) XOR (A ROR 22)`. -/
def Sigma0 (A : BitVec 32) : BitVec 32 := ROR A 2 ^^^ ROR A 13 ^^^ ROR A 22

/-- `Σ1(E) = (E ROR 6) XOR (E ROR 11) XOR (E ROR 25)`. -/
def Sigma1 (E : BitVec 32) : BitVec 32 := ROR E 6 ^^^ ROR E 11 ^^^ ROR E 25

/-- `σ0(W) = (W ROR 7) XOR (W ROR 18) XOR (W SHR 3)`. -/
def sigma0 (W : BitVec 32) : BitVec 32 := ROR W 7 ^^^ ROR W 18 ^^^ LSR W 3

/-- `σ1(W) = (W ROR 17) XOR (W ROR 19) XOR (W SHR 10)`. -/
def sigma1 (W : BitVec 32) : BitVec 32 := ROR W 17 ^^^ ROR W 19 ^^^ LSR W 10

/-- The variables `A_i` to `H_i` of `SHA256RNDS2`'s loop. -/
structure Rnds where
  A : BitVec 32
  B : BitVec 32
  C : BitVec 32
  D : BitVec 32
  E : BitVec 32
  F : BitVec 32
  G : BitVec 32
  H : BitVec 32

/-- One iteration of `SHA256RNDS2`'s loop, from `A_i` to `A_(i +1)`, with `WK = WKi`. -/
def Rnds.next (v : Rnds) (WK : BitVec 32) : Rnds where
  A := Ch v.E v.F v.G + Sigma1 v.E + WK + v.H + Maj v.A v.B v.C + Sigma0 v.A
  B := v.A
  C := v.B
  D := v.C
  E := Ch v.E v.F v.G + Sigma1 v.E + WK + v.H + v.D
  F := v.E
  G := v.F
  H := v.G

/-- `SHA256RNDS2 xmm1, xmm2, <XMM0>`:

```
A_0 := SRC2[127:96]; B_0 := SRC2[95:64]; C_0 := SRC1[127:96]; D_0 := SRC1[95:64];
E_0 := SRC2[63:32]; F_0 := SRC2[31:0]; G_0 := SRC1[63:32]; H_0 := SRC1[31:0];
WK0 := XMM0[31: 0];
WK1 := XMM0[63: 32];
FOR i = 0 to 1
    A_(i +1) := Ch (E_i, F_i, G_i) +Σ1( E_i) +WKi+ H_i + Maj(A_i , B_i, C_i) +Σ0( A_i);
    B_(i +1) := A_i; C_(i +1) := B_i ; D_(i +1) := C_i;
    E_(i +1) := Ch (E_i, F_i, G_i) +Σ1( E_i) +WKi+ H_i + D_i;
    F_(i +1) := E_i ; G_(i +1) := F_i; H_(i +1) := G_i;
ENDFOR
DEST[127:96] := A_2;
DEST[95:64] := B_2;
DEST[63:32] := E_2;
DEST[31:0] := F_2;
``` -/
def SHA256RNDS2 (src1 src2 xmm0 : BitVec 128) : BitVec 128 :=
  let v0 : Rnds :=
    { A := slice src2 127 96, B := slice src2 95 64, C := slice src1 127 96, D := slice src1 95 64
      E := slice src2 63 32, F := slice src2 31 0, G := slice src1 63 32, H := slice src1 31 0 }
  let v2 := (v0.next (slice xmm0 31 0)).next (slice xmm0 63 32)
  v2.A ++ v2.B ++ v2.E ++ v2.F

/-- `SHA256MSG1 xmm1, xmm2`:

```
W4 := SRC2[31: 0] ;
W3 := SRC1[127:96] ; W2 := SRC1[95:64] ; W1 := SRC1[63: 32] ; W0 := SRC1[31: 0] ;
DEST[127:96] := W3 + σ0( W4);
DEST[95:64] := W2 + σ0( W3);
DEST[63:32] := W1 + σ0( W2);
DEST[31:0] := W0 + σ0( W1);
``` -/
def SHA256MSG1 (src1 src2 : BitVec 128) : BitVec 128 :=
  let W4 : BitVec 32 := slice src2 31 0
  let W3 : BitVec 32 := slice src1 127 96
  let W2 : BitVec 32 := slice src1 95 64
  let W1 : BitVec 32 := slice src1 63 32
  let W0 : BitVec 32 := slice src1 31 0
  (W3 + sigma0 W4) ++ (W2 + sigma0 W3) ++ (W1 + sigma0 W2) ++ (W0 + sigma0 W1)

/-- `SHA256MSG2 xmm1, xmm2`:

```
W14 := SRC2[95:64] ; W15 := SRC2[127:96] ;
W16 := SRC1[31: 0] + σ1( W14) ;
W17 := SRC1[63: 32] + σ1( W15) ;
W18 := SRC1[95: 64] + σ1( W16) ;
W19 := SRC1[127: 96] + σ1( W17) ;
DEST[127:96] := W19 ; DEST[95:64] := W18 ; DEST[63:32] := W17 ; DEST[31:0] := W16;
``` -/
def SHA256MSG2 (src1 src2 : BitVec 128) : BitVec 128 :=
  let W14 : BitVec 32 := slice src2 95 64
  let W15 : BitVec 32 := slice src2 127 96
  let W16 := (slice src1 31 0 : BitVec 32) + sigma1 W14
  let W17 := (slice src1 63 32 : BitVec 32) + sigma1 W15
  let W18 := (slice src1 95 64 : BitVec 32) + sigma1 W16
  let W19 := (slice src1 127 96 : BitVec 32) + sigma1 W17
  W19 ++ W18 ++ W17 ++ W16

end X86_64
