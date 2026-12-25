module
public import ArmA64.Intrinsics
public import ArmA64.Checksum

/-!
# The intrinsics the Adler-32 and CRC-32 kernels call, as instructions

As in `ArmA64.Intrinsics`: each intrinsic is the instruction Arm's Neon intrinsics reference
gives it, with its arguments in the registers that reference names. A 64-bit vector
(`uint8x8_t`, `uint16x4_t`) is the register's low 64 bits, its `V{64}`; an instruction that reads
it as `Vpart(·, 0)` reads only those bits, so the register's upper half (zeros here) doesn't
reach the result. A 128-bit vector is the register's 128 bits.
-/

@[expose] public section

namespace ArmA64

/-- `__crc32b(crc, data)`: `CRC32B Wd, Wn, Wm` with `Wn = crc`, `Wm = data`. -/
def crc32b (crc : BitVec 32) (data : BitVec 8) : BitVec 32 := CRC32B crc data

/-- `__crc32d(crc, data)`: `CRC32X Wd, Wn, Xm` with `Wn = crc`, `Xm = data`. -/
def crc32d (crc : BitVec 32) (data : BitVec 64) : BitVec 32 := CRC32X crc data

/-- `vpaddlq_u8(a)`: `UADDLP Vd.8H, Vn.16B` with `Vn = a`. -/
def vpaddlq_u8 (a : BitVec 128) : BitVec 128 := UADDLP 8 a

/-- `vpadalq_u8(a, b)`: `UADALP Vd.8H, Vn.16B` with `Vd = a` before and `Vn = b`. -/
def vpadalq_u8 (a b : BitVec 128) : BitVec 128 := UADALP 8 a b

/-- `vpadalq_u16(a, b)`: `UADALP Vd.4S, Vn.8H` with `Vd = a` before and `Vn = b`. -/
def vpadalq_u16 (a b : BitVec 128) : BitVec 128 := UADALP 16 a b

/-- `vaddw_u8(a, b)`: `UADDW Vd.8H, Vn.8H, Vm.8B` with `Vn = a`, `Vm.8B = b`. -/
def vaddw_u8 (a : BitVec 128) (b : BitVec 64) : BitVec 128 := UADDW 0 8 a (ZeroExtend 128 b)

/-- `vaddw_high_u8(a, b)`: `UADDW2 Vd.8H, Vn.8H, Vm.16B` with `Vn = a`, `Vm = b`. -/
def vaddw_high_u8 (a b : BitVec 128) : BitVec 128 := UADDW 1 8 a b

/-- `vmovl_u8(a)`: `UXTL Vd.8H, Vn.8B` with `Vn.8B = a`. -/
def vmovl_u8 (a : BitVec 64) : BitVec 128 := UXTL 0 8 (ZeroExtend 128 a)

/-- `vmovl_high_u8(a)`: `UXTL2 Vd.8H, Vn.16B` with `Vn = a`. -/
def vmovl_high_u8 (a : BitVec 128) : BitVec 128 := UXTL 1 8 a

/-- `vmlal_u16(a, b, c)`: `UMLAL Vd.4S, Vn.4H, Vm.4H` with `Vd = a` before, `Vn.4H = b`,
`Vm.4H = c`. -/
def vmlal_u16 (a : BitVec 128) (b c : BitVec 64) : BitVec 128 :=
  UMLAL 0 16 a (ZeroExtend 128 b) (ZeroExtend 128 c)

/-- `vmlal_high_u16(a, b, c)`: `UMLAL2 Vd.4S, Vn.8H, Vm.8H` with `Vd = a` before, `Vn = b`,
`Vm = c`. -/
def vmlal_high_u16 (a b c : BitVec 128) : BitVec 128 := UMLAL 1 16 a b c

/-- `vaddvq_u32(a)`: `ADDV Sd, Vn.4S` with `Vn = a`, four elements (`k = 2`). -/
def vaddvq_u32 (a : BitVec 128) : BitVec 32 := ADDV 32 2 a

/-- `vdupq_n_u16(value)`: `DUP Vd.8H, Wn` with `Wn = value`. -/
def vdupq_n_u16 (value : BitVec 16) : BitVec 128 := DUP 16 value

/-- `vget_low_u8(a)`, `vget_low_u16(a)`: `DUP Vd.1D, Vn.D[0]` with `Vn = a`, the result `Vd.1D`,
the low 64 bits of `DUP`'s zero-extended scalar. -/
def vget_low (a : BitVec 128) : BitVec 64 := elem (DUPScalar 64 0 a) 0 64

end ArmA64
