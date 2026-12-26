import WasmSimd128.Intrinsics

/-!
# Evaluating one known-answer line

A line is an intrinsic's name and `key=value` fields, as each crate's `examples/<crate>_wasm_kat.rs` prints
them: the operands `a` and `b` and the result `r` are 128-bit values written as one hexadecimal
number, lane 0 least significant; `x0` to `x3`, or to `x7`, are lanes in hexadecimal; `n` is a lane or a
shift in decimal, and `i0` to `i3`, or to `i15`, are a shuffle's lanes. `#` starts a comment line.
-/

namespace WasmSimd128.Kat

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

/-- A register's two 64-bit lanes. -/
def toLanes (v : BitVec 128) : V128 := fun k => v.extractLsb' (64 * k.val) 64

def ofLanes (v : V128) : BitVec 128 := v 1 ++ v 0

def Fields.fin (n : Nat) (fs : Fields) (k : String) : Except String (Fin n) := do
  let v ← fs.dec k
  if h : v < n then pure ⟨v, h⟩ else throw s!"field '{k}' is not below {n}: '{v}'"

/-- The model's result for the line's intrinsic, as a number. -/
def model (name : String) (fs : Fields) : Except String Nat := do
  let word (k : String) : Except String (BitVec 32) := do pure (BitVec.ofNat 32 (← fs.hex k))
  let r2 (f : V128 → V128 → V128) : Except String Nat := do
    pure (ofLanes (f (toLanes (← fs.reg "a")) (toLanes (← fs.reg "b")))).toNat
  let half (k : String) : Except String (BitVec 16) := do pure (BitVec.ofNat 16 (← fs.hex k))
  let r1 (f : V128 → V128) : Except String Nat := do
    pure (ofLanes (f (toLanes (← fs.reg "a")))).toNat
  let shift (f : V128 → BitVec 32 → V128) : Except String Nat := do
    pure (ofLanes (f (toLanes (← fs.reg "a")) (BitVec.ofNat 32 (← fs.dec "n")))).toNat
  match name with
  | "u32x4" =>
    pure (ofLanes (u32x4 (← word "x0") (← word "x1") (← word "x2") (← word "x3"))).toNat
  | "u32x4_splat" => pure (ofLanes (u32x4_splat (← word "x0"))).toNat
  | "u32x4_extract_lane" =>
    pure (u32x4_extract_lane (← fs.fin 4 "n") (toLanes (← fs.reg "a"))).toNat
  | "u64x2" =>
    pure (ofLanes (u64x2 (BitVec.ofNat 64 (← fs.hex "x0")) (BitVec.ofNat 64 (← fs.hex "x1")))).toNat
  | "u64x2_splat" => pure (ofLanes (u64x2_splat (BitVec.ofNat 64 (← fs.hex "x0")))).toNat
  | "u64x2_extract_lane" =>
    pure (u64x2_extract_lane (← fs.fin 2 "n") (toLanes (← fs.reg "a"))).toNat
  | "i32x4_shuffle" =>
    r2 (i32x4_shuffle (← fs.fin 8 "i0") (← fs.fin 8 "i1") (← fs.fin 8 "i2") (← fs.fin 8 "i3"))
  | "i64x2_shuffle" => r2 (i64x2_shuffle (← fs.fin 4 "i0") (← fs.fin 4 "i1"))
  | "i8x16_shuffle" =>
    let is ← (List.range 16).mapM fun k => fs.fin 32 s!"i{k}"
    r2 (i8x16_shuffle fun k => is.getD k.val 0)
  | "i32x4_add" => r2 i32x4_add
  | "i32x4_sub" => r2 i32x4_sub
  | "i32x4_mul" => r2 i32x4_mul
  | "i64x2_add" => r2 i64x2_add
  | "u64x2_extmul_low_u32x4" => r2 i64x2_extmul_low_u32x4
  | "u64x2_extmul_high_u32x4" => r2 i64x2_extmul_high_u32x4
  | "u32x4_shl" => shift i32x4_shl
  | "u32x4_shr" => shift u32x4_shr
  | "i64x2_shl" => shift i64x2_shl
  | "u64x2_shr" => shift u64x2_shr
  | "v128_and" => r2 v128_and
  | "v128_andnot" => r2 v128_andnot
  | "v128_or" => r2 v128_or
  | "v128_xor" => r2 v128_xor
  | "i16x8_add" => r2 i16x8_add
  | "i16x8_extadd_pairwise_u8x16" => r1 i16x8_extadd_pairwise_u8x16
  | "i16x8_extend_low_u8x16" => r1 i16x8_extend_low_u8x16
  | "i16x8_extend_high_u8x16" => r1 i16x8_extend_high_u8x16
  | "i32x4_extadd_pairwise_u16x8" => r1 i32x4_extadd_pairwise_u16x8
  | "i32x4_extmul_low_u16x8" => r2 i32x4_extmul_low_u16x8
  | "i32x4_extmul_high_u16x8" => r2 i32x4_extmul_high_u16x8
  | "u16x8" =>
    pure (ofLanes (u16x8 (← half "x0") (← half "x1") (← half "x2") (← half "x3") (← half "x4")
      (← half "x5") (← half "x6") (← half "x7"))).toNat
  | "u16x8_splat" => pure (ofLanes (u16x8_splat (← half "x0"))).toNat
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

end WasmSimd128.Kat
