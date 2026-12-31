/-
The Internet checksum's sum, as the Rust `checksum::sum` computes it, against RFC 1071. The Rust
loop reads eight bytes at a time as a big-endian `u64` and adds its two 32-bit halves (`halves`,
proven in `Checksum.lean`); the last zero to seven bytes are padded with zeros to eight. RFC 1071
adds 16-bit big-endian words, an odd last byte padded with zero. The two agree modulo 0xffff,
which is all the folds keep. `sum` itself is not extracted: Charon gives no Lean model of
`chunks_exact`, so `blockSum` transcribes its loop by hand.
-/
import Tcpip.Proofs.Checksum

namespace tcpip

/-- RFC 1071's sum of 16-bit big-endian words, an odd last byte padded with zero. -/
def wordSum : List Nat → Nat
  | a :: b :: rest => a * 256 + b + wordSum rest
  | [a] => a * 256
  | [] => 0

/-- Eight bytes read as a big-endian `u64`, then its two 32-bit halves added. -/
def word8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  let value := b0 * 2 ^ 56 + b1 * 2 ^ 48 + b2 * 2 ^ 40 + b3 * 2 ^ 32 + b4 * 2 ^ 24 + b5 * 2 ^ 16 +
    b6 * 2 ^ 8 + b7
  value / 4294967296 + value % 4294967296

/-- The last zero to seven bytes, padded with zeros to eight. -/
def tail8 (rest : List Nat) : Nat :=
  if rest = [] then 0 else
    word8 (rest.getD 0 0) (rest.getD 1 0) (rest.getD 2 0) (rest.getD 3 0) (rest.getD 4 0)
      (rest.getD 5 0) (rest.getD 6 0) (rest.getD 7 0)

/-- The Rust loop: whole eight-byte words, then the rest padded with zeros to eight bytes. -/
def blockSum (bytes : List Nat) : Nat :=
  if 8 ≤ bytes.length then
    word8 (bytes.getD 0 0) (bytes.getD 1 0) (bytes.getD 2 0) (bytes.getD 3 0) (bytes.getD 4 0)
      (bytes.getD 5 0) (bytes.getD 6 0) (bytes.getD 7 0) + blockSum (bytes.drop 8)
  else tail8 bytes
termination_by bytes.length

theorem halves_mod (v : Nat) : (v / 4294967296 + v % 4294967296) % 65535 = v % 65535 := by
  omega

theorem word8_mod (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) :
    word8 b0 b1 b2 b3 b4 b5 b6 b7 % 65535 =
      (b0 * 256 + b1 + (b2 * 256 + b3) + (b4 * 256 + b5) + (b6 * 256 + b7)) % 65535 := by
  simp only [word8]
  rw [halves_mod]
  omega

set_option maxRecDepth 16384 in
theorem tail8_mod (rest : List Nat) (h : rest.length < 8) :
    tail8 rest % 65535 = wordSum rest % 65535 := by
  match rest, h with
  | [], _ => simp [tail8, wordSum]
  | [a], _ => have := word8_mod a 0 0 0 0 0 0 0; simp [tail8, wordSum] at *; omega
  | [a, b], _ => have := word8_mod a b 0 0 0 0 0 0; simp [tail8, wordSum] at *; omega
  | [a, b, c], _ => have := word8_mod a b c 0 0 0 0 0; simp [tail8, wordSum] at *; omega
  | [a, b, c, d], _ => have := word8_mod a b c d 0 0 0 0; simp [tail8, wordSum] at *; omega
  | [a, b, c, d, e], _ => have := word8_mod a b c d e 0 0 0; simp [tail8, wordSum] at *; omega
  | [a, b, c, d, e, f], _ => have := word8_mod a b c d e f 0 0; simp [tail8, wordSum] at *; omega
  | [a, b, c, d, e, f, g], _ =>
    have := word8_mod a b c d e f g 0; simp [tail8, wordSum] at *; omega

/-- The Rust loop's sum and RFC 1071's agree modulo 0xffff on any bytes. -/
theorem blockSum_mod (bytes : List Nat) : blockSum bytes % 65535 = wordSum bytes % 65535 := by
  rw [blockSum]
  split
  · rename_i hlong
    match bytes, hlong with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
      have hr := blockSum_mod rest
      have hw := word8_mod b0 b1 b2 b3 b4 b5 b6 b7
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero,
        wordSum] at *
      omega
  · rename_i hshort
    exact tail8_mod bytes (by omega)
termination_by bytes.length

end tcpip
