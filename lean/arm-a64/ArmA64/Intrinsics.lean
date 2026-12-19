module
public import ArmA64.Crypto
public import ArmA64.Simd

/-!
# The Neon intrinsics the kernels call, as instructions

Rust's `core::arch::aarch64` intrinsics follow Arm's Neon intrinsics reference
(developer.arm.com, "Neon Intrinsics"), which gives each intrinsic's instruction and which
argument goes to which register operand. A vector argument or result (`uint8x16_t`,
`uint32x4_t`, `uint64x2_t`) is the register's 128 bits, lane `i` its element `i`; a reinterpret
is no instruction, so it is the identity on those bits. A `uint64x1_t` is the register's low 64
bits, its `.1D` arrangement (`V{64}`). A scalar is the general register's low `esize` bits.

The hardware known answers (`ArmA64Kat`) run each intrinsic through Rust on the CPU and compare
its result with the definition here, which checks the operand order along with the instruction
model.
-/

@[expose] public section

namespace ArmA64

/-- `vsha256hq_u32(hash_abcd, hash_efgh, wk)`: `SHA256H Qd, Qn, Vm.4S` with `Qd = hash_abcd`,
`Qn = hash_efgh`, `Vm = wk`. -/
def vsha256hq_u32 (hash_abcd hash_efgh wk : BitVec 128) : BitVec 128 :=
  SHA256H hash_abcd hash_efgh wk

/-- `vsha256h2q_u32(hash_efgh, hash_abcd, wk)`: `SHA256H2 Qd, Qn, Vm.4S` with `Qd = hash_efgh`,
`Qn = hash_abcd`, `Vm = wk`. -/
def vsha256h2q_u32 (hash_efgh hash_abcd wk : BitVec 128) : BitVec 128 :=
  SHA256H2 hash_efgh hash_abcd wk

/-- `vsha256su0q_u32(w0_3, w4_7)`: `SHA256SU0 Vd.4S, Vn.4S` with `Vd = w0_3`, `Vn = w4_7`. -/
def vsha256su0q_u32 (w0_3 w4_7 : BitVec 128) : BitVec 128 := SHA256SU0 w0_3 w4_7

/-- `vsha256su1q_u32(tw0_3, w8_11, w12_15)`: `SHA256SU1 Vd.4S, Vn.4S, Vm.4S` with `Vd = tw0_3`,
`Vn = w8_11`, `Vm = w12_15`. -/
def vsha256su1q_u32 (tw0_3 w8_11 w12_15 : BitVec 128) : BitVec 128 :=
  SHA256SU1 tw0_3 w8_11 w12_15

/-- `vsha512hq_u64(a, b, c)`: `SHA512H Qd, Qn, Vm.2D` with `Qd = a`, `Qn = b`, `Vm = c`. -/
def vsha512hq_u64 (a b c : BitVec 128) : BitVec 128 := SHA512H a b c

/-- `vsha512h2q_u64(a, b, c)`: `SHA512H2 Qd, Qn, Vm.2D` with `Qd = a`, `Qn = b`, `Vm = c`. -/
def vsha512h2q_u64 (a b c : BitVec 128) : BitVec 128 := SHA512H2 a b c

/-- `vsha512su0q_u64(a, b)`: `SHA512SU0 Vd.2D, Vn.2D` with `Vd = a`, `Vn = b`. -/
def vsha512su0q_u64 (a b : BitVec 128) : BitVec 128 := SHA512SU0 a b

/-- `vsha512su1q_u64(a, b, c)`: `SHA512SU1 Vd.2D, Vn.2D, Vm.2D` with `Vd = a`, `Vn = b`,
`Vm = c`. -/
def vsha512su1q_u64 (a b c : BitVec 128) : BitVec 128 := SHA512SU1 a b c

/-- `veor3q_u64(a, b, c)`: `EOR3 Vd.16B, Vn.16B, Vm.16B, Va.16B` with `Vn = a`, `Vm = b`,
`Va = c`. -/
def veor3q_u64 (a b c : BitVec 128) : BitVec 128 := EOR3 a b c

/-- `vrax1q_u64(a, b)`: `RAX1 Vd.2D, Vn.2D, Vm.2D` with `Vn = a`, `Vm = b`. -/
def vrax1q_u64 (a b : BitVec 128) : BitVec 128 := RAX1 a b

/-- `vxarq_u64::<IMM6>(a, b)`: `XAR Vd.2D, Vn.2D, Vm.2D, #IMM6` with `Vn = a`, `Vm = b`. -/
def vxarq_u64 (imm6 : Nat) (a b : BitVec 128) : BitVec 128 := XAR a b imm6

/-- `vbcaxq_u64(a, b, c)`: `BCAX Vd.16B, Vn.16B, Vm.16B, Va.16B` with `Vn = a`, `Vm = b`,
`Va = c`. -/
def vbcaxq_u64 (a b c : BitVec 128) : BitVec 128 := BCAX a b c

/-- `vaddq_u32(a, b)`: `ADD Vd.4S, Vn.4S, Vm.4S` with `Vn = a`, `Vm = b`. -/
def vaddq_u32 (a b : BitVec 128) : BitVec 128 := ADD 32 a b

/-- `vaddq_u64(a, b)`: `ADD Vd.2D, Vn.2D, Vm.2D` with `Vn = a`, `Vm = b`. -/
def vaddq_u64 (a b : BitVec 128) : BitVec 128 := ADD 64 a b

/-- `veorq_u64(a, b)`: `EOR Vd.16B, Vn.16B, Vm.16B` with `Vn = a`, `Vm = b`. -/
def veorq_u64 (a b : BitVec 128) : BitVec 128 := EOR a b

/-- `vextq_u64::<N>(a, b)`: `EXT Vd.16B, Vn.16B, Vm.16B, #(N << 3)` with `Vn = a`, `Vm = b`. -/
def vextq_u64 (N : Nat) (a b : BitVec 128) : BitVec 128 := EXT a b (N * 8)

/-- `vrev32q_u8(a)`: `REV32 Vd.16B, Vn.16B` with `Vn = a`. -/
def vrev32q_u8 (a : BitVec 128) : BitVec 128 := REV32 8 a

/-- `vrev64q_u8(a)`: `REV64 Vd.16B, Vn.16B` with `Vn = a`. -/
def vrev64q_u8 (a : BitVec 128) : BitVec 128 := REV64 8 a

/-- `vrev32q_u16(a)`: `REV32 Vd.8H, Vn.8H` with `Vn = a`. -/
def vrev32q_u16 (a : BitVec 128) : BitVec 128 := REV32 16 a

/-- `vqtbl1q_u8(t, idx)`: `TBL Vd.16B, {Vn.16B}, Vm.16B` with `Vn = t`, `Vm = idx`. -/
def vqtbl1q_u8 (t idx : BitVec 128) : BitVec 128 := TBL t idx

/-- `vbicq_u64(a, b)`: `BIC Vd.16B, Vn.16B, Vm.16B` with `Vn = a`, `Vm = b`. -/
def vbicq_u64 (a b : BitVec 128) : BitVec 128 := BIC a b

/-- `vzip1q_u64(a, b)`: `ZIP1 Vd.2D, Vn.2D, Vm.2D` with `Vn = a`, `Vm = b`. -/
def vzip1q_u64 (a b : BitVec 128) : BitVec 128 := ZIP1 64 a b

/-- `vzip2q_u64(a, b)`: `ZIP2 Vd.2D, Vn.2D, Vm.2D` with `Vn = a`, `Vm = b`. -/
def vzip2q_u64 (a b : BitVec 128) : BitVec 128 := ZIP2 64 a b

/-- `vshlq_n_u64::<N>(a)`, `0 ≤ N ≤ 63`: `SHL Vd.2D, Vn.2D, #N` with `Vn = a`. -/
def vshlq_n_u64 (N : Nat) (a : BitVec 128) : BitVec 128 := SHL 64 N a

/-- `vsriq_n_u64::<N>(a, b)`, `1 ≤ N ≤ 64`: `SRI Vd.2D, Vn.2D, #N` with `Vd = a` before and
`Vn = b`. -/
def vsriq_n_u64 (N : Nat) (a b : BitVec 128) : BitVec 128 := SRI 64 N a b

/-- `vcreate_u64(a)`: `INS Vd.D[0], Xn` with `Xn = a`, the result `Vd.1D`. `INS` writes all of
`D[0]`, which is the whole result, so `Vd`'s previous value (zeros here) doesn't reach it. -/
def vcreate_u64 (a : BitVec 64) : BitVec 64 := elem (INS 64 0 (Zeros 128) a) 0 64

/-- `vcombine_u64(low, high)`: `DUP Vd.1D, Vn.D[0]` then `INS Vd.D[1], Vm.D[0]` with
`Vn.1D = low`, `Vm.1D = high`, the result `Vd.2D`. Both instructions read only `D[0]` of `Vn` and
`Vm`, so their upper halves (zeros here) don't reach the result. -/
def vcombine_u64 (low high : BitVec 64) : BitVec 128 :=
  INSElement 64 1 0 (DUPScalar 64 0 (ZeroExtend 128 low)) (ZeroExtend 128 high)

/-- `vgetq_lane_u32::<LANE>(v)`: `UMOV Wd, Vn.S[LANE]` with `Vn = v`. -/
def vgetq_lane_u32 (lane : Nat) (v : BitVec 128) : BitVec 32 := UMOV 32 lane v

/-- `vgetq_lane_u64::<LANE>(v)`: `UMOV Xd, Vn.D[LANE]` with `Vn = v`. -/
def vgetq_lane_u64 (lane : Nat) (v : BitVec 128) : BitVec 64 := UMOV 64 lane v

/-- `vdupq_n_u64(value)`: `DUP Vd.2D, Xn` with `Xn = value`. -/
def vdupq_n_u64 (value : BitVec 64) : BitVec 128 := DUP 64 value

/-- `vsetq_lane_u64::<LANE>(a, v)`: `INS Vd.D[LANE], Xn` with `Xn = a` and `Vd = v` before. -/
def vsetq_lane_u64 (lane : Nat) (a : BitVec 64) (v : BitVec 128) : BitVec 128 := INS 64 lane v a

/-- `vld1q_u8(ptr)`: `LD1 {Vt.16B}, [Xn]`, `ptr[e]` the `e`th byte. -/
def vld1q_u8 (ptr : Nat → BitVec 8) : BitVec 128 := LD1 8 ptr

/-- `vld1q_u32(ptr)`: `LD1 {Vt.4S}, [Xn]`, `ptr[e]` the `e`th word. -/
def vld1q_u32 (ptr : Nat → BitVec 32) : BitVec 128 := LD1 32 ptr

/-- `vld1q_u64(ptr)`: `LD1 {Vt.2D}, [Xn]`, `ptr[e]` the `e`th doubleword. -/
def vld1q_u64 (ptr : Nat → BitVec 64) : BitVec 128 := LD1 64 ptr

/-- `vreinterpretq_u32_u8(a)`, `vreinterpretq_u64_u8(a)`: no instruction. -/
def vreinterpretq (a : BitVec 128) : BitVec 128 := a

/-- `vaeseq_u8(data, key)`: `AESE Vd.16B, Vn.16B` with `Vd = data` before and `Vn = key`. -/
def vaeseq_u8 (data key : BitVec 128) : BitVec 128 := AESE data key

/-- `vaesmcq_u8(data)`: `AESMC Vd.16B, Vn.16B` with `Vn = data`. -/
def vaesmcq_u8 (data : BitVec 128) : BitVec 128 := AESMC data

/-- `vmull_p64(a, b)`: `PMULL Vd.1Q, Vn.1D, Vm.1D` with `Vn.D[0] = a`, `Vm.D[0] = b`, which
reads element 0 of each operand: `PolynomialMult(a, b)`. -/
def vmull_p64 (a b : BitVec 64) : BitVec 128 := PolynomialMult a b

/-- `vmull_high_p64(a, b)`: `PMULL2 Vd.1Q, Vn.2D, Vm.2D` with `Vn = a`, `Vm = b`. -/
def vmull_high_p64 (a b : BitVec 128) : BitVec 128 := PMULL 1 a b

/-- `veorq_u8(a, b)`, `veorq_u32(a, b)`: `EOR Vd.16B, Vn.16B, Vm.16B` with `Vn = a`, `Vm = b`. -/
def veorq (a b : BitVec 128) : BitVec 128 := EOR a b

/-- `vextq_u32::<N>(a, b)`: `EXT Vd.16B, Vn.16B, Vm.16B, #(N << 2)` with `Vn = a`, `Vm = b`. -/
def vextq_u32 (N : Nat) (a b : BitVec 128) : BitVec 128 := EXT a b (N * 4)

/-- `vshlq_n_u32::<N>(a)`, `0 ≤ N ≤ 31`: `SHL Vd.4S, Vn.4S, #N` with `Vn = a`. -/
def vshlq_n_u32 (N : Nat) (a : BitVec 128) : BitVec 128 := SHL 32 N a

/-- `vsriq_n_u32::<N>(a, b)`, `1 ≤ N ≤ 32`: `SRI Vd.4S, Vn.4S, #N` with `Vd = a` before and
`Vn = b`. -/
def vsriq_n_u32 (N : Nat) (a b : BitVec 128) : BitVec 128 := SRI 32 N a b

/-- `vdupq_laneq_u32::<N>(a)`: `DUP Vd.4S, Vn.S[N]` with `Vn = a`. -/
def vdupq_laneq_u32 (N : Nat) (a : BitVec 128) : BitVec 128 := DUPElement 32 N a

/-- `vdupq_n_u8(value)`: `DUP Vd.16B, Wn` with `Wn = value`. -/
def vdupq_n_u8 (value : BitVec 8) : BitVec 128 := DUP 8 value

/-- `vdupq_n_u32(value)`: `DUP Vd.4S, Wn` with `Wn = value`. -/
def vdupq_n_u32 (value : BitVec 32) : BitVec 128 := DUP 32 value

/-- `vsetq_lane_u32::<LANE>(a, v)`: `INS Vd.S[LANE], Wn` with `Wn = a` and `Vd = v` before. -/
def vsetq_lane_u32 (lane : Nat) (a : BitVec 32) (v : BitVec 128) : BitVec 128 := INS 32 lane v a

end ArmA64
