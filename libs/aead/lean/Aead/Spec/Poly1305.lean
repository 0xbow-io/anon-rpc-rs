import Aead.Spec.Bytes

/-!
# Poly1305 (RFC 8439 section 2.5)

A 32-octet one-time key `r || s` and a message give a 16-octet tag. The arithmetic is on `Nat`:
the accumulator is reduced modulo `P = 2^130 - 5` after every block, and the final sum with `s`
is taken modulo `2^128`.
-/

namespace Aead.Spec.Poly1305

open Aead.Spec

/-- Section 2.5.1's `clamp(r): r &= 0x0ffffffc0ffffffc0ffffffc0fffffff`. Section 2.5 states the
same mask octet by octet (`r[3], r[7], r[11], r[15]` below 16, `r[4], r[8], r[12]` divisible by
4); `Tables.clampMask_octets` checks the two agree. -/
def clampMask : Nat := 0x0ffffffc0ffffffc0ffffffc0fffffff

/-- Section 2.5.1's `clamp(r)`. -/
def clamp (r : Nat) : Nat := r &&& clampMask

/-- Section 2.5: "the constant prime "P" be 2^130-5". -/
def P : Nat := 2 ^ 130 - 5

/-- Section 2.5.1's loop: for each 16-octet block of `msg` (the last may be shorter),
`n = le_bytes_to_num(block | [0x01])`, `a += n`, `a = (r * a) % p`, from `a = 0`. -/
def accumulate (r : Nat) (msg : ByteArray) : Nat :=
  (List.range ((msg.size + 15) / 16)).foldl (fun a i =>
    let n := leBytesToNum (slice msg (16 * i) (16 * i + 16) ++ ⟨#[1]⟩)
    (r * (a + n)) % P) 0

/-- Section 2.5.1's `r = le_bytes_to_num(key[0..15])`, clamped. -/
def rOf (key : Vector UInt8 32) : Nat := clamp (leBytesToNum (slice (toBytes key) 0 16))

/-- Section 2.5.1's `s = le_bytes_to_num(key[16..31])`. -/
def sOf (key : Vector UInt8 32) : Nat := leBytesToNum (slice (toBytes key) 16 32)

/-- Section 2.5.1's `poly1305_mac(msg, key)`: `a += s` and `num_to_16_le_bytes(a)`, "the 128
least significant bits serialized in little-endian order" (section 2.5). -/
def mac (msg : ByteArray) (key : Vector UInt8 32) : Vector UInt8 16 :=
  let a := accumulate (rOf key) msg + sOf key
  Vector.ofFn fun i => UInt8.ofNat (a / 256 ^ i.val)

end Aead.Spec.Poly1305
