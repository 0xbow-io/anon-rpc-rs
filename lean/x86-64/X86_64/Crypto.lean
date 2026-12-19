module
public import ArmA64.Crypto

/-!
# The AES-NI and PCLMULQDQ instructions

Transcribed from the "Operation" sections of the Intel 64 and IA-32 Architectures Software
Developer's Manual, volume 2, for the legacy SSE forms: `AESENC`, `AESENCLAST` and `PCLMULQDQ`.
The round functions `ShiftRows`, `SubBytes` and `MixColumns` are the manual's volume 1 section on
the AES transformations, which follows FIPS 197 and numbers a register's octets from its least
significant one, octet 0.

An `xmm` register is a `BitVec 128`; `x.qword[i]` is `elem x i 64` and octet `i` is `elem x i 8`.
A legacy SSE form leaves the bits of `DEST` above 127 unmodified, and no model here holds them.
The S-box and the products by `{02}` and `{03}` are FIPS 197's, which Arm's pseudocode uses too, so
they come from `ArmA64.Crypto`.
-/

@[expose] public section

namespace X86_64

open ArmA64 (elem setElem forLoop sbox FFmul02 FFmul03)

/-- `ShiftRows(STATE)`: with the state's octets named `P O N M L K J I H G F E D C B A` from 15
down to 0, the result is `L G B M H C N I D O J E P K F A`. -/
def ShiftRows (s : BitVec 128) : BitVec 128 :=
  let A := elem s 0 8
  let B := elem s 1 8
  let C := elem s 2 8
  let D := elem s 3 8
  let E := elem s 4 8
  let F := elem s 5 8
  let G := elem s 6 8
  let H := elem s 7 8
  let I := elem s 8 8
  let J := elem s 9 8
  let K := elem s 10 8
  let L := elem s 11 8
  let M := elem s 12 8
  let N := elem s 13 8
  let O := elem s 14 8
  let P := elem s 15 8
  L ++ G ++ B ++ M ++ H ++ C ++ N ++ I ++ D ++ O ++ J ++ E ++ P ++ K ++ F ++ A

/-- `SubBytes(STATE)`: each octet through the S-box. -/
def SubBytes (s : BitVec 128) : BitVec 128 :=
  forLoop 16 (fun i out => setElem out i 8 (sbox.getD (elem s i 8).toNat 0)) 0

/-- `MixColumns(STATE)`: octet `r` of column `c` becomes
`({02} • S_r) ⊕ ({03} • S_{r+1}) ⊕ S_{r+2} ⊕ S_{r+3}`, rows mod 4. -/
def MixColumns (s : BitVec 128) : BitVec 128 :=
  forLoop 16 (fun i out =>
    let c := i / 4
    let r := i % 4
    let S (k : Nat) := elem s (4 * c + (r + k) % 4) 8
    setElem out i 8 (FFmul02 (S 0) ^^^ FFmul03 (S 1) ^^^ S 2 ^^^ S 3)) 0

/-- `AESENC xmm1, xmm2`:

```
STATE := SRC1;
RoundKey := SRC2;
STATE := ShiftRows( STATE );
STATE := SubBytes( STATE );
STATE := MixColumns( STATE );
DEST[127:0] := STATE XOR RoundKey;
``` -/
def AESENC (src1 src2 : BitVec 128) : BitVec 128 :=
  MixColumns (SubBytes (ShiftRows src1)) ^^^ src2

/-- `AESENCLAST xmm1, xmm2`: `AESENC` without `MixColumns`. -/
def AESENCLAST (src1 src2 : BitVec 128) : BitVec 128 :=
  SubBytes (ShiftRows src1) ^^^ src2

/-- `TMP[i]` after `FOR j := first to first + count - 1:
TMP[i] := TMP[i] xor (X[j] and Y[i - j])`. -/
def xorTerms (X Y : BitVec 64) (i first count : Nat) (tmp : Bool) : Bool :=
  forLoop count (fun k t =>
    let j := first + k
    t ^^ (X.getLsbD j && Y.getLsbD (i - j))) tmp

/-- Bit `i` of `PCLMUL128(X, Y)`. -/
def pclmulBit (X Y : BitVec 64) (i : Nat) : Bool :=
  if i ≤ 63 then xorTerms X Y i 1 i (X.getLsbD 0 && Y.getLsbD i)
  else if i ≤ 126 then xorTerms X Y i (i - 63) (127 - i) false
  else false

/-- `PCLMUL128(X, Y)`:

```
FOR i := 0 to 63:
    TMP[ i ] := X[ 0 ] and Y[ i ]
    FOR j := 1 to i:
        TMP[ i ] := TMP[ i ] xor (X[ j ] and Y[ i - j ])
    DEST[ i ] := TMP[ i ]
FOR i := 64 to 126:
    TMP[ i ] := 0
    FOR j := i - 63 to 63:
        TMP[ i ] := TMP[ i ] xor (X[ j ] and Y[ i - j ])
    DEST[ i ] := TMP[ i ]
DEST[127] := 0;
``` -/
def PCLMUL128 (X Y : BitVec 64) : BitVec 128 :=
  (BitVec.ofBoolListLE ((List.range 128).map (pclmulBit X Y))).cast (by simp)

/-- `PCLMULQDQ xmm1, xmm2, imm8`: `imm8[0]` and `imm8[4]` select each operand's quadword:

```
IF imm8[0] = 0: TEMP1 := SRC1.qword[0]; ELSE: TEMP1 := SRC1.qword[1];
IF imm8[4] = 0: TEMP2 := SRC2.qword[0]; ELSE: TEMP2 := SRC2.qword[1];
DEST[127:0] := PCLMUL128(TEMP1, TEMP2);
``` -/
def PCLMULQDQ (src1 src2 : BitVec 128) (imm8 : Nat) : BitVec 128 :=
  let TEMP1 := if imm8.testBit 0 then elem src1 1 64 else elem src1 0 64
  let TEMP2 := if imm8.testBit 4 then elem src2 1 64 else elem src2 0 64
  PCLMUL128 TEMP1 TEMP2

/-- `PXOR xmm1, xmm2`: `DEST := DEST XOR SRC`. -/
def PXOR (dest src : BitVec 128) : BitVec 128 := dest ^^^ src

/-- `PUNPCKHQDQ xmm1, xmm2`, `INTERLEAVE_HIGH_QWORDS(SRC1, SRC2)`:

```
DEST[63:0] := SRC1[127:64]
DEST[127:64] := SRC2[127:64]
``` -/
def PUNPCKHQDQ (src1 src2 : BitVec 128) : BitVec 128 := elem src2 1 64 ++ elem src1 1 64

end X86_64
