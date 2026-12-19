module
public import ArmA64.Asl

/-!
# The SSE instructions on lanes and octets

Transcribed from the "Operation" sections of the Intel 64 and IA-32 Architectures Software
Developer's Manual, volume 2, for the legacy SSE forms: `PADDD`, `PSHUFD`, `PSHUFB`, `PALIGNR`,
`PBLENDW` and `PEXTRD`. An `xmm` register is a `BitVec 128`, and a destination that is also a
source is the first argument.
-/

@[expose] public section

namespace X86_64

open ArmA64 (elem setElem forLoop)

/-- `PADDD xmm1, xmm2`: `DEST[31:0] := DEST[31:0] + SRC[31:0]`, and the same for each doubleword. -/
def PADDD (dest src : BitVec 128) : BitVec 128 :=
  forLoop 4 (fun i out => setElem out i 32 (elem dest i 32 + elem src i 32)) 0

/-- `PSHUFD xmm1, xmm2, imm8`: `DEST[32 i + 31 : 32 i] := (SRC >> (ORDER[2 i + 1 : 2 i] * 32))[31:0]`
for `i` from 0 to 3. -/
def PSHUFD (src : BitVec 128) (order : Nat) : BitVec 128 :=
  forLoop 4 (fun i out => setElem out i 32 (elem src (order / 4 ^ i % 4) 32)) 0

/-- `PSHUFB xmm1, xmm2`:

```
TEMP := DEST
for i = 0 to 15 {
    if (SRC[(i * 8)+7] = 1 ) then
        DEST[(i*8)+7..(i*8)+0] := 0;
    else
        index[3..0] := SRC[(i*8)+3 .. (i*8)+0];
        DEST[(i*8)+7..(i*8)+0] := TEMP[(index*8+7)..(index*8+0)];
    endif
}
``` -/
def PSHUFB (dest src : BitVec 128) : BitVec 128 :=
  forLoop 16 (fun i out =>
    setElem out i 8 (if src.getLsbD (8 * i + 7) then 0
      else elem dest (src.extractLsb' (8 * i) 4).toNat 8)) 0

/-- `PALIGNR xmm1, xmm2, imm8`:

```
temp1[255:0] := ((DEST[127:0] << 128) OR SRC[127:0])>>(imm8*8);
DEST[127:0] := temp1[127:0]
``` -/
def PALIGNR (dest src : BitVec 128) (imm8 : Nat) : BitVec 128 :=
  ((dest ++ src : BitVec 256) >>> (imm8 * 8)).extractLsb' 0 128

/-- `PBLENDW xmm1, xmm2, imm8`: `IF (imm8[i] = 1) THEN` word `i` of `DEST` `:=` word `i` of `SRC`, for
`i` from 0 to 7. -/
def PBLENDW (dest src : BitVec 128) (imm8 : Nat) : BitVec 128 :=
  forLoop 8 (fun i out => setElem out i 16 (if imm8.testBit i then elem src i 16 else elem dest i 16)) 0

/-- `PEXTRD r32, xmm2, imm8`:

```
SEL := COUNT[1:0];
TEMP := (Src >> SEL*32) AND FFFF_FFFFH;
DEST := TEMP;
``` -/
def PEXTRD (src : BitVec 128) (count : Nat) : BitVec 32 := elem src (count % 4) 32

end X86_64
