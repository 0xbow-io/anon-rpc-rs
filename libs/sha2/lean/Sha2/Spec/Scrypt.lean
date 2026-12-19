import Sha2.Spec.Pbkdf2

/-!
# scrypt (RFC 7914)

Octet strings are `ByteArray`s and words `UInt32`s. RFC 7914 section 2 states the conditions on
`N`, `r` and `p` (`N` larger than 1, a power of 2 and less than `2^(128 * r / 8)`; `r` and `p`
positive) as requirements on the caller. The bound on `p` and the one on `dkLen` are PBKDF2's
(section 6), and are the `none` of `scrypt`.
-/

namespace Sha2.Spec.Scrypt

open Sha2.Spec

/-- Word `i` of a 64-octet block, little-endian (section 3 states the core on words "without
endianness conversion"; section 8's vectors read the octets little-endian). -/
def le32 (b : ByteArray) (i : Nat) : UInt32 :=
  b[4 * i]!.toUInt32 ||| (b[4 * i + 1]!.toUInt32 <<< 8) ||| (b[4 * i + 2]!.toUInt32 <<< 16) |||
    (b[4 * i + 3]!.toUInt32 <<< 24)

/-- The sixteen words of a 64-octet block. -/
def words (b : ByteArray) : Array UInt32 := (Array.range 16).map (le32 b)

/-- The octets of sixteen words, each little-endian. -/
def unwords (x : Array UInt32) : ByteArray :=
  ⟨(x.map fun (w : UInt32) => #[w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]).flatten⟩

/-- `R(a,b) = (a << b) | (a >> (32 - b))` (section 3). -/
def R (a b : UInt32) : UInt32 := (a <<< b) ||| (a >>> (32 - b))

/-- `x[t] ^= R(x[u]+x[v], k)`, one statement of section 3's loop body. -/
def step (x : Array UInt32) (t u v : Nat) (k : UInt32) : Array UInt32 :=
  x.set! t (x[t]! ^^^ R (x[u]! + x[v]!) k)

/-- The first half of section 3's loop body, "Operate on columns", in the order the RFC lists its
statements. -/
def colRound (x : Array UInt32) : Array UInt32 :=
  let x := step x 4 0 12 7;   let x := step x 8 4 0 9
  let x := step x 12 8 4 13;  let x := step x 0 12 8 18
  let x := step x 9 5 1 7;    let x := step x 13 9 5 9
  let x := step x 1 13 9 13;  let x := step x 5 1 13 18
  let x := step x 14 10 6 7;  let x := step x 2 14 10 9
  let x := step x 6 2 14 13;  let x := step x 10 6 2 18
  let x := step x 3 15 11 7;  let x := step x 7 3 15 9
  let x := step x 11 7 3 13
  step x 15 11 7 18

/-- The second half of section 3's loop body, "Operate on rows". -/
def rowRound (x : Array UInt32) : Array UInt32 :=
  let x := step x 1 0 3 7;    let x := step x 2 1 0 9
  let x := step x 3 2 1 13;   let x := step x 0 3 2 18
  let x := step x 6 5 4 7;    let x := step x 7 6 5 9
  let x := step x 4 7 6 13;   let x := step x 5 4 7 18
  let x := step x 11 10 9 7;  let x := step x 8 11 10 9
  let x := step x 9 8 11 13;  let x := step x 10 9 8 18
  let x := step x 12 15 14 7; let x := step x 13 12 15 9
  let x := step x 14 13 12 13
  step x 15 14 13 18

/-- One pass of section 3's loop body: the column round, then the row round. -/
def doubleRound (x : Array UInt32) : Array UInt32 := rowRound (colRound x)

/-- `salsa20_word_specification` (section 3): the loop runs for `i = 8, 6, 4, 2`, four double
rounds, then `out[i] = x[i] + in[i]`. -/
def salsa20_8Words (inp : Array UInt32) : Array UInt32 :=
  let x := doubleRound (doubleRound (doubleRound (doubleRound inp)))
  Array.zipWith (· + ·) x inp

/-- Salsa20/8 Core on a 64-octet block (section 3). -/
def salsa (b : ByteArray) : ByteArray := unwords (salsa20_8Words (words b))

/-- Block `i` of an octet string of 64-octet blocks. -/
def blk (B : ByteArray) (i : Nat) : ByteArray := B.extract (64 * i) (64 * i + 64)

/-- The octet strings of a list, concatenated. -/
def concat (l : List ByteArray) : ByteArray := l.foldl (· ++ ·) ByteArray.empty

/-- `scryptBlockMix` (section 4). Step 1: `X = B[2 * r - 1]`. Step 2: for `i = 0` to `2 * r - 1`,
`T = X xor B[i]`, `X = Salsa (T)`, `Y[i] = X`. Step 3:
`B' = (Y[0], Y[2], …, Y[2 * r - 2], Y[1], Y[3], …, Y[2 * r - 1])`. -/
def blockMix (r : Nat) (B : ByteArray) : ByteArray :=
  let Y := ((List.range (2 * r)).foldl
    (fun (acc : ByteArray × Array ByteArray) i =>
      let X := salsa (xorBytes acc.1 (blk B i))
      (X, acc.2.push X))
    (blk B (2 * r - 1), #[])).2
  concat ((List.range r).map fun i => Y[2 * i]!) ++ concat ((List.range r).map fun i => Y[2 * i + 1]!)

/-- An octet string read as a little-endian integer. -/
def leNat (b : ByteArray) : Nat := b.data.foldr (fun x acc => x.toNat + 256 * acc) 0

/-- `Integerify (B[0] … B[2 * r - 1])`, "the result of interpreting B[2 * r - 1] as a little-endian
integer" (section 5). -/
def integerify (r : Nat) (X : ByteArray) : Nat := leNat (blk X (2 * r - 1))

/-- `scryptROMix` (section 5). Step 1: `X = B`. Step 2: for `i = 0` to `N - 1`, `V[i] = X` and
`X = scryptBlockMix (X)`. Step 3: for `i = 0` to `N - 1`, `j = Integerify (X) mod N`,
`T = X xor V[j]`, `X = scryptBlockMix (T)`. Step 4: `B' = X`. -/
def roMix (r N : Nat) (B : ByteArray) : ByteArray :=
  let XV := (List.range N).foldl
    (fun (acc : ByteArray × Array ByteArray) _ => (blockMix r acc.1, acc.2.push acc.1))
    (B, #[])
  (List.range N).foldl
    (fun X _ => blockMix r (xorBytes X XV.2[integerify r X % N]!))
    XV.1

/-- `scrypt (P, S, N, r, p, dkLen)` (section 6) over PBKDF2-HMAC-SHA-256. Step 1:
`B[0] || … || B[p - 1] = PBKDF2-HMAC-SHA256 (P, S, 1, p * 128 * r)`. Step 2: for `i = 0` to `p - 1`,
`B[i] = scryptROMix (r, B[i], N)`. Step 3: `DK = PBKDF2-HMAC-SHA256 (P, B[0] || … || B[p - 1], 1,
dkLen)`. -/
def scrypt (P S : ByteArray) (N r p dkLen : Nat) : Option ByteArray := do
  let B ← Pbkdf2.pbkdf2 .sha256 P S 1 (p * 128 * r)
  let B' := concat ((List.range p).map fun i => roMix r N (B.extract (128 * r * i) (128 * r * (i + 1))))
  Pbkdf2.pbkdf2 .sha256 P B' 1 dkLen

end Sha2.Spec.Scrypt
