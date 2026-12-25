import ArmA64.Intrinsics
import ArmA64.Sha1
import ArmA64.AesInverse
import ArmA64.ChecksumIntrinsics

/-!
# Evaluating one known-answer line

A line is an intrinsic's name and `key=value` fields, as the `examples/*_arm_kat*.rs` of
sha2-hmac, keccak-kmac, aes-gcm, chacha20-poly1305, sha1 and inflate print them: the operands `a`, `b` and `c` and the result
`r` are 128-bit registers written as one hexadecimal number, lane 0 least significant; `n` is a
lane (and `m` the source lane of `vcopyq_laneq_u64`), an `EXT` count, an `XAR` rotation or a shift in decimal; `x` and `y` are scalars in
hexadecimal, a general register, a `uint64x1_t` or other 64-bit vector, a `poly64_t` or SHA-1's `S` register, as wide
as the intrinsic's element, or a `p128` of 128 bits; `p` is the 16 bytes a load reads, the byte at the lowest address least significant.
`#` starts a comment line.
-/

namespace ArmA64.Kat

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHex (s : String) : Except String Nat :=
  if s.isEmpty then throw "empty hex field" else
  s.foldl (fun acc c => do
    let v ← acc
    match hexDigit c with
    | some d => pure (16 * v + d)
    | none => throw s!"bad hex digit '{c}' in '{s}'") (pure 0)

abbrev Fields := List (String × String)

def parseFields (words : List String) : Except String Fields :=
  words.mapM fun w =>
    match w.splitOn "=" with
    | [k, v] => pure (k, v)
    | _ => throw s!"bad field '{w}'"

def Fields.hex (fs : Fields) (k : String) : Except String Nat :=
  match fs.lookup k with
  | some v => parseHex v
  | none => throw s!"missing field '{k}'"

def Fields.dec (fs : Fields) (k : String) : Except String Nat :=
  match fs.lookup k with
  | some v => match v.toNat? with
    | some n => pure n
    | none => throw s!"field '{k}' is not a number: '{v}'"
  | none => throw s!"missing field '{k}'"

def Fields.reg (fs : Fields) (k : String) : Except String (BitVec 128) := do
  let v ← fs.hex k
  if v < 2 ^ 128 then pure (BitVec.ofNat 128 v) else throw s!"field '{k}' is over 128 bits"

/-- The `i`th `w`-bit value of the little-endian number `p`. -/
def memElem (w p i : Nat) : BitVec w := BitVec.ofNat w (p / 2 ^ (w * i))

/-- The model's result for the line's intrinsic, as a number. -/
def model (name : String) (fs : Fields) : Except String Nat := do
  let r3 (f : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128) : Except String Nat := do
    pure (f (← fs.reg "a") (← fs.reg "b") (← fs.reg "c")).toNat
  let r2 (f : BitVec 128 → BitVec 128 → BitVec 128) : Except String Nat := do
    pure (f (← fs.reg "a") (← fs.reg "b")).toNat
  let r1 (f : BitVec 128 → BitVec 128) : Except String Nat := do
    pure (f (← fs.reg "a")).toNat
  match name with
  | "vsha256hq_u32" => r3 vsha256hq_u32
  | "vsha256h2q_u32" => r3 vsha256h2q_u32
  | "vsha256su0q_u32" => r2 vsha256su0q_u32
  | "vsha256su1q_u32" => r3 vsha256su1q_u32
  | "vsha512hq_u64" => r3 vsha512hq_u64
  | "vsha512h2q_u64" => r3 vsha512h2q_u64
  | "vsha512su0q_u64" => r2 vsha512su0q_u64
  | "vsha512su1q_u64" => r3 vsha512su1q_u64
  | "veor3q_u64" => r3 veor3q_u64
  | "vrax1q_u64" => r2 vrax1q_u64
  | "vxarq_u64" => r2 (vxarq_u64 (← fs.dec "n"))
  | "vbcaxq_u64" => r3 vbcaxq_u64
  | "vaddq_u32" => r2 vaddq_u32
  | "vaddq_u64" => r2 vaddq_u64
  | "veorq_u64" => r2 veorq_u64
  | "vextq_u64" => r2 (vextq_u64 (← fs.dec "n"))
  | "vbicq_u64" => r2 vbicq_u64
  | "vzip1q_u64" => r2 vzip1q_u64
  | "vzip2q_u64" => r2 vzip2q_u64
  | "vshlq_n_u64" => r1 (vshlq_n_u64 (← fs.dec "n"))
  | "vsriq_n_u64" => r2 (vsriq_n_u64 (← fs.dec "n"))
  | "vcreate_u64" => pure (vcreate_u64 (BitVec.ofNat 64 (← fs.hex "x"))).toNat
  | "vcombine_u64" =>
    pure (vcombine_u64 (BitVec.ofNat 64 (← fs.hex "x")) (BitVec.ofNat 64 (← fs.hex "y"))).toNat
  | "vrev32q_u8" => r1 vrev32q_u8
  | "vrev64q_u8" => r1 vrev64q_u8
  | "vrev32q_u16" => r1 vrev32q_u16
  | "vqtbl1q_u8" => r2 vqtbl1q_u8
  | "vgetq_lane_u32" => do
    let n ← fs.dec "n"
    r1 (fun a => (vgetq_lane_u32 n a).setWidth 128)
  | "vgetq_lane_u64" => do
    let n ← fs.dec "n"
    r1 (fun a => (vgetq_lane_u64 n a).setWidth 128)
  | "vdupq_n_u64" => pure (vdupq_n_u64 (BitVec.ofNat 64 (← fs.hex "x"))).toNat
  | "vsetq_lane_u64" =>
    r1 (vsetq_lane_u64 (← fs.dec "n") (BitVec.ofNat 64 (← fs.hex "x")))
  | "vld1q_u8" => do let p ← fs.hex "p"; pure (vld1q_u8 (memElem 8 p)).toNat
  | "vld1q_u32" => do let p ← fs.hex "p"; pure (vld1q_u32 (memElem 32 p)).toNat
  | "vld1q_u64" => do let p ← fs.hex "p"; pure (vld1q_u64 (memElem 64 p)).toNat
  | "vaeseq_u8" => r2 vaeseq_u8
  | "vaesmcq_u8" => r1 vaesmcq_u8
  | "vmull_p64" =>
    pure (vmull_p64 (BitVec.ofNat 64 (← fs.hex "x")) (BitVec.ofNat 64 (← fs.hex "y"))).toNat
  | "vmull_high_p64" => r2 vmull_high_p64
  | "veorq_u8" => r2 veorq
  | "veorq_u32" => r2 veorq
  | "vextq_u32" => r2 (vextq_u32 (← fs.dec "n"))
  | "vshlq_n_u32" => r1 (vshlq_n_u32 (← fs.dec "n"))
  | "vsriq_n_u32" => r2 (vsriq_n_u32 (← fs.dec "n"))
  | "vdupq_laneq_u32" => r1 (vdupq_laneq_u32 (← fs.dec "n"))
  | "vdupq_n_u8" => pure (vdupq_n_u8 (BitVec.ofNat 8 (← fs.hex "x"))).toNat
  | "vdupq_n_u32" => pure (vdupq_n_u32 (BitVec.ofNat 32 (← fs.hex "x"))).toNat
  | "vsetq_lane_u32" =>
    r1 (vsetq_lane_u32 (← fs.dec "n") (BitVec.ofNat 32 (← fs.hex "x")))
  | "vsha1cq_u32" => do
    let x := BitVec.ofNat 32 (← fs.hex "x")
    pure (vsha1cq_u32 (← fs.reg "a") x (← fs.reg "b")).toNat
  | "vsha1pq_u32" => do
    let x := BitVec.ofNat 32 (← fs.hex "x")
    pure (vsha1pq_u32 (← fs.reg "a") x (← fs.reg "b")).toNat
  | "vsha1mq_u32" => do
    let x := BitVec.ofNat 32 (← fs.hex "x")
    pure (vsha1mq_u32 (← fs.reg "a") x (← fs.reg "b")).toNat
  | "vsha1h_u32" => pure (vsha1h_u32 (BitVec.ofNat 32 (← fs.hex "x"))).toNat
  | "vsha1su0q_u32" => r3 vsha1su0q_u32
  | "vsha1su1q_u32" => r2 vsha1su1q_u32
  | "vreinterpretq_u32_p128" => pure (vreinterpretq_p128 (← fs.reg "x")).toNat
  | "vreinterpretq_u8_p128" => pure (vreinterpretq_p128 (← fs.reg "x")).toNat
  | "vaesdq_u8" => r2 vaesdq_u8
  | "vaesimcq_u8" => r1 vaesimcq_u8
  | "vaddq_u8" => r2 vaddq_u8
  | "vcopyq_laneq_u64" => r2 (vcopyq_laneq_u64 (← fs.dec "n") (← fs.dec "m"))
  | "__crc32b" =>
    pure (crc32b (BitVec.ofNat 32 (← fs.hex "x")) (BitVec.ofNat 8 (← fs.hex "y"))).toNat
  | "__crc32d" =>
    pure (crc32d (BitVec.ofNat 32 (← fs.hex "x")) (BitVec.ofNat 64 (← fs.hex "y"))).toNat
  | "vpaddlq_u8" => r1 vpaddlq_u8
  | "vpadalq_u8" => r2 vpadalq_u8
  | "vpadalq_u16" => r2 vpadalq_u16
  | "vaddw_u8" => do
    let x := BitVec.ofNat 64 (← fs.hex "x")
    r1 (fun a => vaddw_u8 a x)
  | "vaddw_high_u8" => r2 vaddw_high_u8
  | "vmovl_u8" => pure (vmovl_u8 (BitVec.ofNat 64 (← fs.hex "x"))).toNat
  | "vmovl_high_u8" => r1 vmovl_high_u8
  | "vmlal_u16" => do
    let x := BitVec.ofNat 64 (← fs.hex "x")
    let y := BitVec.ofNat 64 (← fs.hex "y")
    r1 (fun a => vmlal_u16 a x y)
  | "vmlal_high_u16" => r3 vmlal_high_u16
  | "vaddvq_u32" => r1 (fun a => (vaddvq_u32 a).setWidth 128)
  | "vdupq_n_u16" => pure (vdupq_n_u16 (BitVec.ofNat 16 (← fs.hex "x"))).toNat
  | "vget_low_u8" => r1 (fun a => (vget_low a).setWidth 128)
  | "vget_low_u16" => r1 (fun a => (vget_low a).setWidth 128)
  | _ => throw s!"unknown intrinsic '{name}'"

/-- `none` for a blank or comment line, else the intrinsic's name and whether the model's result
equals the line's `r`, with both. -/
def evalLine (line : String) : Except String (Option (String × Bool × Nat × Nat)) := do
  let words := (line.splitOn " ").filter (· ≠ "")
  match words with
  | [] => pure none
  | w :: rest =>
    if w.startsWith "#" then pure none else
    let fs ← parseFields rest
    let got ← model w fs
    let expected ← fs.hex "r"
    pure (some (w, got == expected, got, expected))

end ArmA64.Kat
