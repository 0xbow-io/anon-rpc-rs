module
public import ArmA64.AesInverse

/-!
# The AES-NI decryption instructions

Transcribed from the "Operation" sections of the Intel 64 and IA-32 Architectures Software
Developer's Manual, volume 2, for the legacy SSE forms `AESDEC`, `AESDECLAST` and `AESIMC`, in
the conventions of `X86_64.Crypto`. `InvShiftRows`, `InvSubBytes` and `InvMixColumns` are the
manual's volume 1 section on the AES transformations, which follows FIPS 197; the inverse S-box
and the products by `{0e}`, `{0b}`, `{0d}` and `{09}` are FIPS 197's, so they come from
`ArmA64.AesInverse`.
-/

@[expose] public section

namespace X86_64

open ArmA64 (elem setElem forLoop invSbox FFmul09 FFmul0B FFmul0D FFmul0E)

/-- `InvShiftRows(STATE)`: with the state's octets named `P O N M L K J I H G F E D C B A` from
15 down to 0, the result is `D G J M P C F I L O B E H K N A`. -/
def InvShiftRows (s : BitVec 128) : BitVec 128 :=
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
  D ++ G ++ J ++ M ++ P ++ C ++ F ++ I ++ L ++ O ++ B ++ E ++ H ++ K ++ N ++ A

/-- `InvSubBytes(STATE)`: each octet through the inverse S-box. -/
def InvSubBytes (s : BitVec 128) : BitVec 128 :=
  forLoop 16 (fun i out => setElem out i 8 (invSbox.getD (elem s i 8).toNat 0)) 0

/-- `InvMixColumns(STATE)`: octet `r` of column `c` becomes
`({0e} • S_r) ⊕ ({0b} • S_{r+1}) ⊕ ({0d} • S_{r+2}) ⊕ ({09} • S_{r+3})`, rows mod 4. -/
def InvMixColumns (s : BitVec 128) : BitVec 128 :=
  forLoop 16 (fun i out =>
    let c := i / 4
    let r := i % 4
    let S (k : Nat) := elem s (4 * c + (r + k) % 4) 8
    setElem out i 8 (FFmul0E (S 0) ^^^ FFmul0B (S 1) ^^^ FFmul0D (S 2) ^^^ FFmul09 (S 3))) 0

/-- `AESDEC xmm1, xmm2`:

```
STATE := SRC1;
RoundKey := SRC2;
STATE := InvShiftRows( STATE );
STATE := InvSubBytes( STATE );
STATE := InvMixColumns( STATE );
DEST[127:0] := STATE XOR RoundKey;
``` -/
def AESDEC (src1 src2 : BitVec 128) : BitVec 128 :=
  InvMixColumns (InvSubBytes (InvShiftRows src1)) ^^^ src2

/-- `AESDECLAST xmm1, xmm2`: `AESDEC` without `InvMixColumns`. -/
def AESDECLAST (src1 src2 : BitVec 128) : BitVec 128 :=
  InvSubBytes (InvShiftRows src1) ^^^ src2

/-- `AESIMC xmm1, xmm2/m128`: `DEST[127:0] := InvMixColumns( SRC )`. -/
def AESIMC (src : BitVec 128) : BitVec 128 := InvMixColumns src

/-- `_mm_aesdec_si128(a, RoundKey)`: `AESDEC a, RoundKey`. -/
def _mm_aesdec_si128 (a roundKey : BitVec 128) : BitVec 128 := AESDEC a roundKey

/-- `_mm_aesdeclast_si128(a, RoundKey)`: `AESDECLAST a, RoundKey`. -/
def _mm_aesdeclast_si128 (a roundKey : BitVec 128) : BitVec 128 := AESDECLAST a roundKey

/-- `_mm_aesimc_si128(a)`: `AESIMC dst, a`. -/
def _mm_aesimc_si128 (a : BitVec 128) : BitVec 128 := AESIMC a

end X86_64
