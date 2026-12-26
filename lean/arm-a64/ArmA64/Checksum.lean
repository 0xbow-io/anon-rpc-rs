module
public import ArmA64.Simd

/-!
# The instructions the Adler-32 and CRC-32 kernels use

Each definition is the `Execute` pseudocode of the instruction's file in Arm's A64 ISA XML
release 2026-09, as `ArmA64.Simd` takes it, with the shared functions it calls:

- `crc32.xml` (CRC32B, CRC32H, CRC32W, CRC32X) with `BitReverse` and `Poly32Mod2`
  (`shared/functions/common` and `shared/functions/crc`);
- `uaddlp_advsimd.xml` (UADDLP) and `uadalp_advsimd.xml` (UADALP), one `Execute` with `acc`;
- `uaddw_advsimd.xml` (UADDW, UADDW2), `ushll_advsimd.xml` (USHLL, USHLL2, whose alias at
  `shift = 0` is UXTL, UXTL2) and `umlal_advsimd_vec.xml` (UMLAL, UMLAL2), each reading the
  narrow operand through `Vpart` (`shared/functions/registers/Vpart`): `part = UInt(Q)`, part 0
  the register's low 64 bits and part 1 its high 64 bits;
- `addv_advsimd.xml` (ADDV) with `Reduce` (`shared/functions/vector/Reduce`).

`Int(x, unsigned)` is `x.toNat`, and `n[k-1:0]` of an integer `n` is `BitVec.ofNat k n`. A
`for i = a downto b` loop is `forLoop (a + 1 - b)` over `i = a - k`.
-/

@[expose] public section

namespace ArmA64

/-- `BitReverse(data)`:

```
for i = 0 to N-1 do
    result[(N-i)-1] = data[i];
end;
``` -/
def BitReverse {N : Nat} (data : BitVec N) : BitVec N :=
  forLoop N (fun i result => setElem result ((N - i) - 1) 1 (elem data i 1)) (Zeros N)

/-- `Poly32Mod2(data_in, poly)` for `N > 32`:

```
var data : bits(N) = data_in;
let zeros : bits(N-32) = Zeros(N-32);
for i = N-1 downto 32 do
    if data[i] == '1' then
        data[i-1:0] = data[i-1:0] XOR (poly :: zeros[i-33:0]);
    end;
end;
return data[31:0];
```

`zeros[i-33:0]` is `Zeros(i-32)`, so `poly :: zeros[i-33:0]` has the `i` bits of `data[i-1:0]`
for every `i` the loop takes. -/
def Poly32Mod2 {N : Nat} (data_in : BitVec N) (poly : BitVec 32) : BitVec 32 :=
  let data := forLoop (N - 32) (fun k data =>
    let i := (N - 1) - k
    if data.getLsbD i then
      setSlice data 0 i (data.extractLsb' 0 i ^^^ (poly ++ Zeros (i - 32)).setWidth i)
    else data) data_in
  slice data 31 0

/-- `CRC32B`, `CRC32H`, `CRC32W` and `CRC32X` (`crc32c = FALSE`), `size` 8, 16, 32 or 64:

```
let acc : bits(32) = X{32}(n);       // accumulator
let val : bits(size) = X{size}(m);   // input value
let poly : bits(32) = 0x04C11DB7[31:0];
let tempacc : bits(32+size) = BitReverse(acc) :: Zeros(size);
let tempval : bits(size+32) = BitReverse(val) :: Zeros(32);
X{32}(d) = BitReverse(Poly32Mod2(tempacc XOR tempval, poly));
``` -/
def CRC32 (size : Nat) (acc : BitVec 32) (val : BitVec size) : BitVec 32 :=
  let poly : BitVec 32 := 0x04C11DB7#32
  let tempacc : BitVec (32 + size) := BitReverse acc ++ Zeros size
  let tempval : BitVec (size + 32) := BitReverse val ++ Zeros 32
  BitReverse (Poly32Mod2 (tempacc ^^^ tempval.cast (Nat.add_comm size 32)) poly)

/-- `CRC32B Wd, Wn, Wm`. -/
def CRC32B (acc : BitVec 32) (val : BitVec 8) : BitVec 32 := CRC32 8 acc val

/-- `CRC32X Wd, Wn, Xm`. -/
def CRC32X (acc : BitVec 32) (val : BitVec 64) : BitVec 32 := CRC32 64 acc val

/-- `Vpart{64}(n, part)`: part 0 is `V[n]`'s low 64 bits, part 1 its high 64 bits. -/
def Vpart (n : BitVec 128) (part : Nat) : BitVec 64 := elem n part 64

/-- `UADDLP` (`acc = FALSE`) and `UADALP` (`acc = TRUE`) with 128-bit `datasize`, `esize` the
source element size and `elements = datasize DIV (2 * esize)`; `operand = V[n]`, and `result`
starts as `V[d]` when `acc`:

```
for e = 0 to elements-1 do
    op1 = Int(operand[(2*e+0)*:esize], unsigned);
    op2 = Int(operand[(2*e+1)*:esize], unsigned);
    sum = (op1 + op2)[2*esize-1:0];
    if acc then
        result[e*:2*esize] = result[e*:2*esize] + sum;
    else
        result[e*:2*esize] = sum;
    end;
end;
```

Without `acc` every element is written, so `result`'s starting value (zeros here) doesn't reach
the result. -/
def PairwiseLong (acc : Bool) (esize : Nat) (d n : BitVec 128) : BitVec 128 :=
  let operand := n
  forLoop (128 / (2 * esize)) (fun e result =>
    let op1 := (elem operand (2 * e + 0) esize).toNat
    let op2 := (elem operand (2 * e + 1) esize).toNat
    let sum := BitVec.ofNat (2 * esize) (op1 + op2)
    if acc then setElem result e (2 * esize) (elem result e (2 * esize) + sum)
    else setElem result e (2 * esize) sum) (if acc then d else Zeros 128)

/-- `UADDLP Vd.<Ta>, Vn.<Tb>`. -/
def UADDLP (esize : Nat) (n : BitVec 128) : BitVec 128 := PairwiseLong false esize (Zeros 128) n

/-- `UADALP Vd.<Ta>, Vn.<Tb>`, `Vd` read before. -/
def UADALP (esize : Nat) (d n : BitVec 128) : BitVec 128 := PairwiseLong true esize d n

/-- `UADDW{2} Vd.<Ta>, Vn.<Ta>, Vm.<Tb>` (`sub_op = FALSE`) with 64-bit `datasize`,
`operand1 = V{128}(n)`, `operand2 = Vpart{64}(m, part)`:

```
for e = 0 to elements-1 do
    element1 = Int(operand1[e*:2*esize], unsigned);
    element2 = Int(operand2[e*:esize], unsigned);
    sum = element1 + element2;
    result[e*:2*esize] = sum[2*esize-1:0];
end;
``` -/
def UADDW (part esize : Nat) (n m : BitVec 128) : BitVec 128 :=
  let operand1 := n
  let operand2 := Vpart m part
  forLoop (64 / esize) (fun e result =>
    let element1 := (elem operand1 e (2 * esize)).toNat
    let element2 := (elem operand2 e esize).toNat
    let sum := element1 + element2
    setElem result e (2 * esize) (BitVec.ofNat (2 * esize) sum)) (Zeros 128)

/-- `USHLL{2} Vd.<Ta>, Vn.<Tb>, #shift` with 64-bit `datasize`, `operand = Vpart{64}(n, part)`:

```
for e = 0 to elements-1 do
    element = Int(operand[e*:esize], unsigned) << shift;
    result[e*:2*esize] = element[2*esize-1:0];
end;
``` -/
def USHLL (part esize shift : Nat) (n : BitVec 128) : BitVec 128 :=
  let operand := Vpart n part
  forLoop (64 / esize) (fun e result =>
    let element := (elem operand e esize).toNat <<< shift
    setElem result e (2 * esize) (BitVec.ofNat (2 * esize) element)) (Zeros 128)

/-- `UXTL{2} Vd.<Ta>, Vn.<Tb>`: `USHLL{2}` with `shift = 0`. -/
def UXTL (part esize : Nat) (n : BitVec 128) : BitVec 128 := USHLL part esize 0 n

/-- `UMLAL{2} Vd.<Ta>, Vn.<Tb>, Vm.<Tb>` (`sub_op = FALSE`) with 64-bit `datasize`,
`operand1 = Vpart{64}(n, part)`, `operand2 = Vpart{64}(m, part)`, `operand3 = V{128}(d)`:

```
for e = 0 to elements-1 do
    element1 = Int(operand1[e*:esize], unsigned);
    element2 = Int(operand2[e*:esize], unsigned);
    product = (element1 * element2)[2*esize-1:0];
    accum = operand3[e*:2*esize] + product;
    result[e*:2*esize] = accum;
end;
``` -/
def UMLAL (part esize : Nat) (d n m : BitVec 128) : BitVec 128 :=
  let operand1 := Vpart n part
  let operand2 := Vpart m part
  let operand3 := d
  forLoop (64 / esize) (fun e result =>
    let element1 := (elem operand1 e esize).toNat
    let element2 := (elem operand2 e esize).toNat
    let product := BitVec.ofNat (2 * esize) (element1 * element2)
    let accum := elem operand3 e (2 * esize) + product
    setElem result e (2 * esize) accum) (Zeros 128)

/-- `Reduce(ReduceOp_ADD, input, esize)` on the `esize * 2^k` bits of `input` from bit `lo`:

```
if N == esize then return input[esize-1:0];
let half : integer = N DIV 2;
hi = Reduce(op, input[N-1:half], esize);
lo = Reduce(op, input[half-1:0], esize);
result = lo + hi;
```

The recursion is on `k`, with the slices as offsets into the register. -/
def ReduceAdd {N : Nat} (input : BitVec N) (esize lo : Nat) : Nat → BitVec esize
  | 0 => input.extractLsb' lo esize
  | k + 1 =>
    let half := esize * 2 ^ k
    let hi := ReduceAdd input esize (lo + half) k
    let lo := ReduceAdd input esize lo k
    lo + hi

/-- `ADDV <V><d>, Vn.<T>` with 128-bit `datasize`, `elements = 2^k`:
`V{esize}(d) = Reduce(ReduceOp_ADD, V[n], esize)`. -/
def ADDV (esize k : Nat) (n : BitVec 128) : BitVec esize :=
  let operand := n
  ReduceAdd operand esize 0 k

end ArmA64
