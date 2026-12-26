module
public import ArmA64.Asl

/-!
# The Advanced SIMD instructions the kernels use

Each definition is the `Execute` pseudocode of the instruction's file in Arm's A64 ISA XML
release 2026-09, at the 128-bit form the kernels use (`Q = 1`), with the operands in the order
`d`, `n`, `m` as in `ArmA64.Crypto`. `esize` is the element size the encoding's `size` or `imm5`
field selects.

- `add_advsimd.xml` (ADD, vector), `eor_advsimd.xml` (EOR, vector), `bic_advsimd_reg.xml` (BIC,
  vector, register), `ext_advsimd.xml` (EXT), `zip1_advsimd.xml` and `zip2_advsimd.xml` (ZIP1 and
  ZIP2), `shl_advsimd.xml` (SHL, vector), `sri_advsimd.xml` (SRI, vector), `rev32_advsimd.xml` and
  `rev64_advsimd.xml` (REV32 and REV64, vector) with `Reverse` (`shared/functions/common`),
  `tbl_advsimd.xml` (TBL, one register),
  `dup_advsimd_gen.xml` (DUP, general), `dup_advsimd_elt.xml` (DUP, element, at its scalar form),
  `ins_advsimd_gen.xml` (INS, general), `ins_advsimd_elt.xml` (INS, element) and
  `umov_advsimd.xml` (UMOV).
- A result narrower than the register is written through the `V` accessor
  (`shared/functions/registers/V`), whose setter zero-extends it to the register: in both of its
  branches the low 128 bits are `ZeroExtend{128}(value)`.
- `ld1_advsimd_mult.xml` (LD1, one register, multiple structures): element `e` of the register
  is `Mem{esize}` at the address plus `e * esize / 8`. On a little-endian data access, which
  every target of these kernels uses, that is the `e`th `esize`-bit value stored from the
  address, so `LD1` here takes those values in memory order.
-/

@[expose] public section

namespace ArmA64

/-- `ADD Vd.<T>, Vn.<T>, Vm.<T>` with 128-bit `datasize`:

```
for e = 0 to elements-1 do
    element1 = operand1[e*:esize];
    element2 = operand2[e*:esize];
    result[e*:esize] = element1 + element2;
end;
``` -/
def ADD (esize : Nat) (n m : BitVec 128) : BitVec 128 :=
  let operand1 := n
  let operand2 := m
  forLoop (128 / esize) (fun e result =>
    let element1 := elem operand1 e esize
    let element2 := elem operand2 e esize
    setElem result e esize (element1 + element2)) (Zeros 128)

/-- `EOR Vd.16B, Vn.16B, Vm.16B`: `operand1 = V[m]`, `operand2 = Zeros`, `operand3 = Ones`,
`operand4 = V[n]`, and `V[d] = operand1 XOR ((operand2 XOR operand4) AND operand3)`. -/
def EOR (n m : BitVec 128) : BitVec 128 :=
  let operand1 := m
  let operand2 := Zeros 128
  let operand3 := BitVec.allOnes 128
  let operand4 := n
  operand1 ^^^ ((operand2 ^^^ operand4) &&& operand3)

/-- `BIC Vd.16B, Vn.16B, Vm.16B`: `operand1 = V[n]`, `operand2 = NOT(V[m])`, and
`V[d] = operand1 AND operand2`. -/
def BIC (n m : BitVec 128) : BitVec 128 :=
  let operand1 := n
  let operand2 := ~~~m
  operand1 &&& operand2

/-- `EXT Vd.16B, Vn.16B, Vm.16B, #imm4`: `hi = V[m]`, `lo = V[n]`, `concat = hi :: lo`, and
`V[d] = concat[(position+datasize)-1:position]` with `position = 8 * UInt(imm4)`. -/
def EXT (n m : BitVec 128) (imm4 : Nat) : BitVec 128 :=
  let hi := m
  let lo := n
  let concat : BitVec 256 := hi ++ lo
  let position := 8 * imm4
  concat.extractLsb' position 128

/-- `ZIP1` (`op = 0`) and `ZIP2` (`op = 1`) with 128-bit `datasize`: `part = UInt(op)`,
`pairs = elements DIV 2`, `operand1 = V[n]`, `operand2 = V[m]`, and

```
let base : integer = part * pairs;

for p = 0 to pairs-1 do
    result[(2*p+0)*:esize] = operand1[(base+p)*:esize];
    result[(2*p+1)*:esize] = operand2[(base+p)*:esize];
end;
``` -/
def ZIP (part esize : Nat) (n m : BitVec 128) : BitVec 128 :=
  let operand1 := n
  let operand2 := m
  let pairs := (128 / esize) / 2
  let base := part * pairs
  forLoop pairs (fun p result =>
    let result := setElem result (2 * p + 0) esize (elem operand1 (base + p) esize)
    setElem result (2 * p + 1) esize (elem operand2 (base + p) esize)) (Zeros 128)

/-- `ZIP1 Vd.<T>, Vn.<T>, Vm.<T>`. -/
def ZIP1 (esize : Nat) (n m : BitVec 128) : BitVec 128 := ZIP 0 esize n m

/-- `ZIP2 Vd.<T>, Vn.<T>, Vm.<T>`. -/
def ZIP2 (esize : Nat) (n m : BitVec 128) : BitVec 128 := ZIP 1 esize n m

/-- `SHL Vd.<T>, Vn.<T>, #<shift>` with 128-bit `datasize`, `shift = UInt(immh::immb) - esize`
the assembler's `#<shift>`, `operand = V[n]`:

```
for e = 0 to elements-1 do
    result[e*:esize] = LSL(operand[e*:esize], shift);
end;
``` -/
def SHL (esize shift : Nat) (n : BitVec 128) : BitVec 128 :=
  let operand := n
  forLoop (128 / esize) (fun e result =>
    setElem result e esize (LSL (elem operand e esize) shift)) (Zeros 128)

/-- `SRI Vd.<T>, Vn.<T>, #<shift>` with 128-bit `datasize`, `shift = (esize * 2) -
UInt(immh::immb)` the assembler's `#<shift>` (1 to `esize`), `operand = V[n]`,
`operand2 = V[d]` (the destination's bits the shift leaves are kept), and
`mask = LSR(Ones{esize}, shift)`:

```
for e = 0 to elements-1 do
    shifted = LSR(operand[e*:esize], shift);
    result[e*:esize] = (operand2[e*:esize] AND NOT(mask)) OR shifted;
end;
``` -/
def SRI (esize shift : Nat) (d n : BitVec 128) : BitVec 128 :=
  let operand := n
  let operand2 := d
  let mask : BitVec esize := LSR (BitVec.allOnes esize) shift
  forLoop (128 / esize) (fun e result =>
    let shifted := LSR (elem operand e esize) shift
    setElem result e esize ((elem operand2 e esize &&& ~~~mask) ||| shifted)) (Zeros 128)

/-- `Reverse{N}(word, M)`: the `M`-bit subwords of `word` in reverse order.

```
for s = 0 to sw-1 do
    result[((sw - 1) - s)*:swsize] = word[s*:swsize];
end;
``` -/
def Reverse {N : Nat} (word : BitVec N) (M : Nat) : BitVec N :=
  let swsize := M
  let sw := N / swsize
  forLoop sw (fun s result => setElem result ((sw - 1) - s) swsize (elem word s swsize)) (Zeros N)

/-- `REV32` and `REV64` (vector) with 128-bit `datasize`, container size `csize` (32 or 64) and
element size `esize`:

```
for c = 0 to containers-1 do
    let container : bits(csize) = operand[c*:csize];
    result[c*:csize] = Reverse{csize}(container, esize);
end;
``` -/
def REV (csize esize : Nat) (n : BitVec 128) : BitVec 128 :=
  let operand := n
  forLoop (128 / csize) (fun c result =>
    let container := elem operand c csize
    setElem result c csize (Reverse container esize)) (Zeros 128)

/-- `REV32 Vd.<T>, Vn.<T>` (`o0 = 0`, `U = 1`: `csize = 32`). -/
def REV32 (esize : Nat) (n : BitVec 128) : BitVec 128 := REV 32 esize n

/-- `REV64 Vd.<T>, Vn.<T>` (`o0 = 0`, `U = 0`: `csize = 64`). -/
def REV64 (esize : Nat) (n : BitVec 128) : BitVec 128 := REV 64 esize n

/-- `TBL Vd.16B, {Vn.16B}, Vm.16B` (one table register, `regs = 1`): `result` starts as `Zeros()`
and, for each byte `i`, `index = UInt(Elem[indices, i, 8])`, and `Elem[result, i, 8] =
Elem[table, index, 8]` when `index < 16 * regs`. -/
def TBL (table indices : BitVec 128) : BitVec 128 :=
  forLoop 16 (fun i result =>
    let index := (elem indices i 8).toNat
    setElem result i 8 (if index < 16 then elem table index 8 else 0)) (Zeros 128)

/-- `DUP Vd.<T>, <R><n>` with 128-bit `datasize`: `result[e*:esize] = element` for every
element, `element = X{esize}(n)`. -/
def DUP (esize : Nat) (element : BitVec esize) : BitVec 128 :=
  forLoop (128 / esize) (fun e result => setElem result e esize element) (Zeros 128)

/-- `INS Vd.<Ts>[<index>], <R><n>`: `result = V{128}(d)`, `result[index*:esize] = element`. -/
def INS (esize index : Nat) (d : BitVec 128) (element : BitVec esize) : BitVec 128 :=
  let result := d
  setElem result index esize element

/-- `DUP <V><d>, Vn.<T>[<index>]` (`MOV <V><d>, Vn.<T>[<index>]`), the scalar form:
`datasize = esize`, one element, `operand = V{idxdsize}(n)`,
`result[0*:esize] = operand[index*:esize]`, and `V{datasize}(d) = result`, which the `V` setter
zero-extends to the register. `idxdsize` is 64 or 128 and every index the encoding names lies
inside it, so the element is read from the whole register. -/
def DUPScalar (esize index : Nat) (n : BitVec 128) : BitVec 128 :=
  let operand := n
  let element := elem operand index esize
  let result := forLoop 1 (fun e result => setElem result e esize element) (Zeros esize)
  ZeroExtend 128 result

/-- `INS Vd.<Ts>[<index1>], Vn.<Ts>[<index2>]`: `operand = V{idxdsize}(n)`,
`result = V{128}(d)`, `result[dst_index*:esize] = operand[src_index*:esize]`. `idxdsize` holds
every index the encoding names, as in `DUPScalar`. -/
def INSElement (esize dst_index src_index : Nat) (d n : BitVec 128) : BitVec 128 :=
  let operand := n
  let result := d
  setElem result dst_index esize (elem operand src_index esize)

/-- `UMOV <R><d>, Vn.<Ts>[<index>]`: `X{datasize}(d) = ZeroExtend{datasize}(operand[index*:esize])`,
here at `datasize = esize` (`UMOV Wd, Vn.S[i]` and `UMOV Xd, Vn.D[i]`). -/
def UMOV (esize index : Nat) (n : BitVec 128) : BitVec esize :=
  let operand := n
  ZeroExtend esize (elem operand index esize)

/-- `LD1 {Vt.<T>}, [Xn]` with 128-bit `datasize`: `rval[e*:esize] = Mem{esize}(eaddr, …)` for
`e = 0` to `elements - 1`, from `rval = V{datasize}(t)`; `mem e` is the `e`th value. Every element
is written, so `V[t]`'s previous value doesn't reach the result. -/
def LD1 (esize : Nat) (mem : Nat → BitVec esize) : BitVec 128 :=
  forLoop (128 / esize) (fun e rval => setElem rval e esize (mem e)) (Zeros 128)

/-- `DUP Vd.<T>, Vn.<Ts>[<index>]`, the vector form with 128-bit `datasize`:
`element = operand[index*:esize]` with `operand = V{idxdsize}(n)`, and `result[e*:esize] =
element` for every element. -/
def DUPElement (esize index : Nat) (n : BitVec 128) : BitVec 128 :=
  let operand := n
  let element := elem operand index esize
  forLoop (128 / esize) (fun e result => setElem result e esize element) (Zeros 128)

end ArmA64
