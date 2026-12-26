module

/-!
# The WebAssembly simd128 intrinsics the kernels call

Rust's `core::arch::wasm32` intrinsics are each one instruction of the WebAssembly core
specification's vector instructions (§4.3.3, "Vector Operations"), which act on a `v128`'s lanes.
A `v128` is 128 bits, lane 0 least significant. It is held here as its two 64-bit lanes, the form
keccak-kmac's proofs use, because the two lanes are the whole value; the four 32-bit lanes of the
`i32x4` interpretation are the halves of those two.

The known answers (`WasmSimd128Kat`) run each intrinsic through Rust under node and compare its
result with the definition here, which checks the operand order along with the lane layout.
-/

@[expose] public section

namespace WasmSimd128

/-- A `v128` as its two 64-bit lanes: lane `k` is bits `64k` to `64k + 63`. -/
abbrev V128 : Type := Fin 2 → BitVec 64

/-- 32-bit lane `k`: bits `32k` to `32k + 31`. -/
def V128.lane32 (v : V128) (k : Fin 4) : BitVec 32 :=
  (v ⟨k.val / 2, by omega⟩).extractLsb' (32 * (k.val % 2)) 32

/-- Octet `i`: bits `8i` to `8i + 7` (lane `i` of the `i8x16` interpretation). -/
def V128.octet (v : V128) (i : Fin 16) : BitVec 8 :=
  (v ⟨i.val / 8, by omega⟩).extractLsb' (8 * (i.val % 8)) 8

/-- The `v128` whose 32-bit lane `k` is `f k`. -/
def ofLanes32 (f : Fin 4 → BitVec 32) : V128 :=
  fun k => f ⟨2 * k.val + 1, by omega⟩ ++ f ⟨2 * k.val, by omega⟩

/-! ## Construction and lanes -/

/-- `u32x4(a0, a1, a2, a3)`: lane `k` is `ak`. -/
def u32x4 (a0 a1 a2 a3 : BitVec 32) : V128 :=
  ofLanes32 fun k => match k with
    | 0 => a0
    | 1 => a1
    | 2 => a2
    | 3 => a3

/-- `u64x2(a0, a1)`: 64-bit lane `k` is `ak`. -/
def u64x2 (a0 a1 : BitVec 64) : V128 := fun k => match k with
  | 0 => a0
  | 1 => a1

/-- `u64x2_splat(a)`: both lanes are `a`. -/
def u64x2_splat (a : BitVec 64) : V128 := fun _ => a

/-- `u64x2_extract_lane::<N>(a)`: 64-bit lane `N`. -/
def u64x2_extract_lane (N : Fin 2) (a : V128) : BitVec 64 := a N

/-- `u32x4_splat(a)`: every lane is `a`. -/
def u32x4_splat (a : BitVec 32) : V128 := ofLanes32 fun _ => a

/-- `u32x4_extract_lane::<N>(a)`: lane `N`. -/
def u32x4_extract_lane (N : Fin 4) (a : V128) : BitVec 32 := a.lane32 N

/-- `i32x4_shuffle::<I0, I1, I2, I3>(a, b)`: lane `k` is lane `Ik` of the eight lanes of `a`, then
`b`. -/
def i32x4_shuffle (I0 I1 I2 I3 : Fin 8) (a b : V128) : V128 :=
  let pick (i : Fin 8) : BitVec 32 :=
    if h : i.val < 4 then a.lane32 ⟨i.val, h⟩ else b.lane32 ⟨i.val - 4, by omega⟩
  u32x4 (pick I0) (pick I1) (pick I2) (pick I3)

/-- `i64x2_shuffle::<I0, I1>(a, b)` (also `u64x2_shuffle`): lane `k` is lane `Ik` of the four
64-bit lanes of `a`, then `b`. -/
def i64x2_shuffle (I0 I1 : Fin 4) (a b : V128) : V128 :=
  let pick (i : Fin 4) : BitVec 64 :=
    if h : i.val < 2 then a ⟨i.val, h⟩ else b ⟨i.val - 2, by omega⟩
  u64x2 (pick I0) (pick I1)

/-- `i8x16_shuffle::<I0, …, I15>(a, b)`: octet `k` is octet `Ik` of the 32 octets of `a`, then
`b`. -/
def i8x16_shuffle (I : Fin 16 → Fin 32) (a b : V128) : V128 :=
  let pick (k : Fin 16) : BitVec 8 :=
    if h : (I k).val < 16 then a.octet ⟨(I k).val, h⟩ else b.octet ⟨(I k).val - 16, by omega⟩
  fun k => match k with
    | 0 => pick 7 ++ pick 6 ++ pick 5 ++ pick 4 ++ pick 3 ++ pick 2 ++ pick 1 ++ pick 0
    | 1 => pick 15 ++ pick 14 ++ pick 13 ++ pick 12 ++ pick 11 ++ pick 10 ++ pick 9 ++ pick 8

/-! ## Arithmetic, modulo the lane's width -/

/-- `i32x4_add(a, b)`: each 32-bit lane's sum modulo `2^32`. -/
def i32x4_add (a b : V128) : V128 := ofLanes32 fun k => a.lane32 k + b.lane32 k

/-- `i32x4_sub(a, b)`: each 32-bit lane's difference modulo `2^32`. -/
def i32x4_sub (a b : V128) : V128 := ofLanes32 fun k => a.lane32 k - b.lane32 k

/-- `i32x4_mul(a, b)`: each 32-bit lane's product modulo `2^32`. -/
def i32x4_mul (a b : V128) : V128 := ofLanes32 fun k => a.lane32 k * b.lane32 k

/-- `i64x2_add(a, b)`: each 64-bit lane's sum modulo `2^64`. -/
def i64x2_add (a b : V128) : V128 := fun k => a k + b k

/-- `i64x2_extmul_low_u32x4(a, b)` (also `u64x2_extmul_low_u32x4`): the 64-bit products of the
unsigned 32-bit lanes 0 and 1. -/
def i64x2_extmul_low_u32x4 (a b : V128) : V128 :=
  fun k => (a.lane32 ⟨k.val, by omega⟩).setWidth 64 * (b.lane32 ⟨k.val, by omega⟩).setWidth 64

/-- `i64x2_extmul_high_u32x4(a, b)` (also `u64x2_extmul_high_u32x4`): the 64-bit products of the
unsigned 32-bit lanes 2 and 3. -/
def i64x2_extmul_high_u32x4 (a b : V128) : V128 :=
  fun k => (a.lane32 ⟨k.val + 2, by omega⟩).setWidth 64 *
    (b.lane32 ⟨k.val + 2, by omega⟩).setWidth 64

/-! ## Bits -/

/-- `i32x4_shl(a, amt)` (also `u32x4_shl`): each 32-bit lane shifted left by `amt` modulo 32. -/
def i32x4_shl (a : V128) (amt : BitVec 32) : V128 :=
  ofLanes32 fun k => a.lane32 k <<< (amt.toNat % 32)

/-- `u32x4_shr(a, amt)`: each 32-bit lane shifted right, filling with zeros, by `amt` modulo
32. -/
def u32x4_shr (a : V128) (amt : BitVec 32) : V128 :=
  ofLanes32 fun k => a.lane32 k >>> (amt.toNat % 32)

/-- `i64x2_shl(a, amt)` (also `u64x2_shl`): each 64-bit lane shifted left by `amt` modulo 64. -/
def i64x2_shl (a : V128) (amt : BitVec 32) : V128 := fun k => a k <<< (amt.toNat % 64)

/-- `u64x2_shr(a, amt)`: each 64-bit lane shifted right, filling with zeros, by `amt` modulo
64. -/
def u64x2_shr (a : V128) (amt : BitVec 32) : V128 := fun k => a k >>> (amt.toNat % 64)

/-- `v128_and(a, b)`: `a AND b`. -/
def v128_and (a b : V128) : V128 := fun k => a k &&& b k

/-- `v128_andnot(a, b)`: `a AND (NOT b)`. -/
def v128_andnot (a b : V128) : V128 := fun k => a k &&& ~~~(b k)

/-- `v128_or(a, b)`: `a OR b`. -/
def v128_or (a b : V128) : V128 := fun k => a k ||| b k

/-- `v128_xor(a, b)`: `a XOR b`. -/
def v128_xor (a b : V128) : V128 := fun k => a k ^^^ b k

/-! ## 16-bit lanes

The `i16x8` interpretation and the extending operations of §4.3.3, which inflate's Adler-32
kernel calls: `extend` widens the low or high half of the lanes, `extadd_pairwise` adds each pair
of neighbouring lanes into one lane twice as wide, and `extmul` multiplies the low or high half of
the lanes into lanes twice as wide, every operand unsigned. -/

/-- 16-bit lane `k`: bits `16k` to `16k + 15`. -/
def V128.lane16 (v : V128) (k : Fin 8) : BitVec 16 :=
  (v ⟨k.val / 4, by omega⟩).extractLsb' (16 * (k.val % 4)) 16

/-- The `v128` whose 16-bit lane `k` is `f k`. -/
def ofLanes16 (f : Fin 8 → BitVec 16) : V128 :=
  fun k => f ⟨4 * k.val + 3, by omega⟩ ++ f ⟨4 * k.val + 2, by omega⟩ ++
    f ⟨4 * k.val + 1, by omega⟩ ++ f ⟨4 * k.val, by omega⟩

/-- `u16x8(a0, …, a7)`: 16-bit lane `k` is `ak`. -/
def u16x8 (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 16) : V128 :=
  ofLanes16 fun k => match k with
    | 0 => a0
    | 1 => a1
    | 2 => a2
    | 3 => a3
    | 4 => a4
    | 5 => a5
    | 6 => a6
    | 7 => a7

/-- `u16x8_splat(a)`: every 16-bit lane is `a`. -/
def u16x8_splat (a : BitVec 16) : V128 := ofLanes16 fun _ => a

/-- `i16x8_add(a, b)` (also `u16x8_add`): each 16-bit lane's sum modulo `2^16`. -/
def i16x8_add (a b : V128) : V128 := ofLanes16 fun k => a.lane16 k + b.lane16 k

/-- `i16x8_extadd_pairwise_u8x16(a)` (also `u16x8_extadd_pairwise_u8x16`): 16-bit lane `k` is the
sum of the unsigned octets `2k` and `2k + 1`. -/
def i16x8_extadd_pairwise_u8x16 (a : V128) : V128 :=
  ofLanes16 fun k => (a.octet ⟨2 * k.val, by omega⟩).setWidth 16 +
    (a.octet ⟨2 * k.val + 1, by omega⟩).setWidth 16

/-- `i16x8_extend_low_u8x16(a)` (also `u16x8_extend_low_u8x16`): 16-bit lane `k` is the unsigned
octet `k`. -/
def i16x8_extend_low_u8x16 (a : V128) : V128 :=
  ofLanes16 fun k => (a.octet ⟨k.val, by omega⟩).setWidth 16

/-- `i16x8_extend_high_u8x16(a)` (also `u16x8_extend_high_u8x16`): 16-bit lane `k` is the
unsigned octet `k + 8`. -/
def i16x8_extend_high_u8x16 (a : V128) : V128 :=
  ofLanes16 fun k => (a.octet ⟨k.val + 8, by omega⟩).setWidth 16

/-- `i32x4_extadd_pairwise_u16x8(a)` (also `u32x4_extadd_pairwise_u16x8`): 32-bit lane `k` is the
sum of the unsigned 16-bit lanes `2k` and `2k + 1`. -/
def i32x4_extadd_pairwise_u16x8 (a : V128) : V128 :=
  ofLanes32 fun k => (a.lane16 ⟨2 * k.val, by omega⟩).setWidth 32 +
    (a.lane16 ⟨2 * k.val + 1, by omega⟩).setWidth 32

/-- `i32x4_extmul_low_u16x8(a, b)` (also `u32x4_extmul_low_u16x8`): the 32-bit products of the
unsigned 16-bit lanes 0 to 3. -/
def i32x4_extmul_low_u16x8 (a b : V128) : V128 :=
  ofLanes32 fun k => (a.lane16 ⟨k.val, by omega⟩).setWidth 32 * (b.lane16 ⟨k.val, by omega⟩).setWidth 32

/-- `i32x4_extmul_high_u16x8(a, b)` (also `u32x4_extmul_high_u16x8`): the 32-bit products of the
unsigned 16-bit lanes 4 to 7. -/
def i32x4_extmul_high_u16x8 (a b : V128) : V128 :=
  ofLanes32 fun k => (a.lane16 ⟨k.val + 4, by omega⟩).setWidth 32 *
    (b.lane16 ⟨k.val + 4, by omega⟩).setWidth 32

end WasmSimd128
