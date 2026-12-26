import Aead.Spec.Bytes

/-!
# ChaCha20 (RFC 8439 sections 2.1 to 2.4)

The quarter round, the block function and the stream cipher, with a 256-bit key, a 96-bit nonce
and a 32-bit block counter. Words are `UInt32`, so `+` is section 2.1's "addition modulo 2^32".
-/

namespace Aead.Spec.ChaCha20

open Aead.Spec

/-- The ChaCha state: sixteen 32-bit words, numbered 0 to 15 (section 2.2). -/
abbrev State := Vector UInt32 16

/-- Section 2.1's `<<< n`: "an n-bit left roll (towards the high bits)", for `0 < n < 32`. -/
def rotl (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- Section 2.1: the quarter round on four words.

    a += b; d ^= a; d <<<= 16;
    c += d; b ^= c; b <<<= 12;
    a += b; d ^= a; d <<<= 8;
    c += d; b ^= c; b <<<= 7; -/
def quarterRound (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b
  let d := rotl (d ^^^ a) 16
  let c := c + d
  let b := rotl (b ^^^ c) 12
  let a := a + b
  let d := rotl (d ^^^ a) 8
  let c := c + d
  let b := rotl (b ^^^ c) 7
  (a, b, c, d)

/-- Section 2.2's `QUARTERROUND(x, y, z, w)`: the quarter round on the words at indices `x`, `y`,
`z` and `w` of the state, leaving the others alone. -/
def qround (s : State) (x y z w : Fin 16) : State :=
  let (a, b, c, d) := quarterRound s[x] s[y] s[z] s[w]
  ((s.set x a).set y b |>.set z c).set w d

/-- Section 2.3.1's `inner_block`: a column round (quarter rounds 1 to 4) then a diagonal round
(5 to 8), as listed in section 2.3. -/
def innerBlock (s : State) : State :=
  let s := qround s 0 4 8 12
  let s := qround s 1 5 9 13
  let s := qround s 2 6 10 14
  let s := qround s 3 7 11 15
  let s := qround s 0 5 10 15
  let s := qround s 1 6 11 12
  let s := qround s 2 7 8 13
  qround s 3 4 9 14

/-- Section 2.3: words 0 to 3 are the constants `0x61707865, 0x3320646e, 0x79622d32,
0x6b206574`. -/
def constants : Vector UInt32 4 := #v[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574]

/-- Section 2.3: `state = constants | key | counter | nonce`. Words 4 to 11 are the key "reading
the bytes in little-endian order, in 4-byte chunks", word 12 the block counter, and words 13 to
15 the nonce, each 32 bits of it "taken as a little-endian integer". -/
def initState (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12) : State :=
  let k := toBytes key
  let n := toBytes nonce
  Vector.ofFn fun i =>
    if h : i.val < 4 then constants[i.val]
    else if i.val < 12 then le32At k (4 * (i.val - 4))
    else if i.val = 12 then counter
    else le32At n (4 * (i.val - 13))

/-- Section 2.3: "20 rounds (or 10 iterations of the above list)", alternating column and
diagonal rounds; section 2.3.1's `for i=1 upto 10 inner_block(state)`. -/
def rounds (s : State) : State := Nat.repeat innerBlock 10 s

/-- Section 2.3: the state after the 20 rounds with the original input words added, modulo 2^32
(section 2.3.1's `state += initial_state`). -/
def blockState (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12) : State :=
  let s := initState key counter nonce
  Vector.zipWith (· + ·) (rounds s) s

/-- Section 2.3: the state serialized "by sequencing the words one-by-one in little-endian
order": octet `i` is octet `i mod 4` (least significant first) of word `⌊i / 4⌋`. -/
def serialize (s : State) : Vector UInt8 64 :=
  Vector.ofFn fun i => (s[i.val / 4] >>> (8 * (i.val % 4)).toUInt32).toUInt8

/-- Section 2.3.1's `chacha20_block(key, counter, nonce)`: 64 octets of keystream. -/
def block (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12) : Vector UInt8 64 :=
  serialize (blockState key counter nonce)

/-- Section 2.4.1's `chacha20_encrypt(key, counter, nonce, plaintext)`: the plaintext XORed with
the keystream of blocks `counter`, `counter + 1`, …, the last block's surplus keystream
discarded. The empty plaintext gives the empty ciphertext.

The block count is a 32-bit parameter (section 2.3), and section 2.3 limits a (key, nonce) pair to
2^32 blocks: there is no block count past `2^32 - 1`, so a plaintext that would need one has no
encryption and the result is `none`, rather than reusing keystream from block 0. Section 2.8's
note 1 and its `P_MAX` follow from the same limit. -/
def encrypt (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12)
    (plaintext : ByteArray) : Option ByteArray :=
  let n := (plaintext.size + 63) / 64
  if 2 ^ 32 < counter.toNat + n then none
  else
    some <| (List.range n).foldl (fun out j =>
      let keyStream := toBytes (block key (UInt32.ofNat (counter.toNat + j)) nonce)
      out ++ xorBytes (slice plaintext (64 * j) (64 * j + 64)) keyStream) ByteArray.empty

end Aead.Spec.ChaCha20
