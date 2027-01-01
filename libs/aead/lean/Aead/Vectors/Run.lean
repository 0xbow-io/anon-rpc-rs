import Aead
import Aead.Vectors.Hex

/-!
# Evaluating one vector line

A line is a function name followed by `key=value` fields; `#` starts a comment line. Octet fields
are hexadecimal (`Hex.lean`); an expected value of `error` means the function must refuse (return
`none`). Words of the ChaCha state are 8 hexadecimal digits each, most significant first, as RFC
8439 prints them. Counters and sequence numbers are decimal.

Every authenticated decryption that is expected to succeed is also run once more with one bit of
its tag flipped (bit `line mod 8·|tag|`), and must then return `none`; these count as their own
function, `<name>/tag-bit-flip`.
-/

namespace Aead.Vectors

open Aead.Spec

abbrev Fields := List (String × String)

def parseFields (words : List String) : Except String Fields :=
  words.mapM fun w =>
    match w.splitOn "=" with
    | [k, v] => pure (k, v)
    | _ => throw s!"bad field '{w}'"

def Fields.str (fs : Fields) (k : String) : Except String String :=
  match fs.lookup k with
  | some v => pure v
  | none => throw s!"missing field '{k}'"

def Fields.hex (fs : Fields) (k : String) : Except String ByteArray := do
  parseHex (← fs.str k)

/-- A hex field that may be `error`, the expected value of a refusal. -/
def Fields.hexOrError (fs : Fields) (k : String) : Except String (Option ByteArray) := do
  let v ← fs.str k
  if v == "error" then pure none else some <$> parseHex v

def Fields.nat (fs : Fields) (k : String) : Except String Nat := do
  let v ← fs.str k
  match v.toNat? with
  | some n => pure n
  | none => throw s!"field '{k}' is not a number: '{v}'"

/-- A fixed-length octet field. -/
def Fields.vec (fs : Fields) (k : String) (n : Nat) : Except String (Vector UInt8 n) := do
  let b ← fs.hex k
  match toVector? b n with
  | some v => pure v
  | none => throw s!"field '{k}' is {b.size} octets, not {n}"

/-- The result of one vector: the computed value and the expected value, `none` for a
refusal. -/
structure Outcome where
  got : Option ByteArray
  expected : Option ByteArray

def Outcome.ok (o : Outcome) : Bool := (o.got.map (·.data)) == (o.expected.map (·.data))

def Outcome.of (got expected : ByteArray) : Outcome :=
  { got := some got, expected := some expected }

/-- The big-endian octets of words, as RFC 8439 prints a ChaCha state. -/
def wordsBytes (ws : List UInt32) : ByteArray :=
  ws.foldl (fun acc w => acc ++ numToBeBytes w.toNat 4) ByteArray.empty

def stateBytes (s : ChaCha20.State) : ByteArray := wordsBytes s.toList

/-- Words from their big-endian octets. -/
def bytesWords (b : ByteArray) : List UInt32 :=
  (List.range (b.size / 4)).map fun i => UInt32.ofNat (beBytesToNum (slice b (4 * i) (4 * i + 4)))

def Fields.counter (fs : Fields) : Except String UInt32 := do
  let n ← fs.nat "counter"
  if n ≥ 2 ^ 32 then throw "counter is not a 32-bit value"
  pure n.toUInt32

/-- `chacha-qround a=<word> b=<word> c=<word> d=<word> out=<4 words>`: RFC 8439 section 2.1. -/
def chachaQround (fs : Fields) : Except String Outcome := do
  let w (k : String) : Except String UInt32 := do
    match bytesWords (← fs.hex k) with
    | [x] => pure x
    | _ => throw s!"field '{k}' is not one word"
  let (a, b, c, d) := ChaCha20.quarterRound (← w "a") (← w "b") (← w "c") (← w "d")
  pure (.of (wordsBytes [a, b, c, d]) (← fs.hex "out"))

/-- `chacha-qround-state state=<16 words> idx=x,y,z,w out=<16 words>`: section 2.2. -/
def chachaQroundState (fs : Fields) : Except String Outcome := do
  let ws := bytesWords (← fs.hex "state")
  if ws.length ≠ 16 then throw "state is not 16 words"
  let s : ChaCha20.State := Vector.ofFn fun i => ws.getD i.val 0
  match (← fs.str "idx").splitOn "," |>.map String.toNat? with
  | [some x, some y, some z, some w] =>
    if h : x < 16 ∧ y < 16 ∧ z < 16 ∧ w < 16 then
      pure (.of (stateBytes (ChaCha20.qround s ⟨x, h.1⟩ ⟨y, h.2.1⟩ ⟨z, h.2.2.1⟩ ⟨w, h.2.2.2⟩))
        (← fs.hex "out"))
    else throw "index out of range"
  | _ => throw "bad idx"

/-- `chacha-setup`, `chacha-rounds`, `chacha-block-state key=<32> counter=<n> nonce=<12>
state=<16 words>`: section 2.3's state as set up, after the 20 rounds, and with the input
added. -/
def chachaState (which : String) (fs : Fields) : Except String Outcome := do
  let key ← fs.vec "key" 32
  let nonce ← fs.vec "nonce" 12
  let counter ← fs.counter
  let s := ChaCha20.initState key counter nonce
  let s := match which with
    | "setup" => s
    | "rounds" => ChaCha20.rounds s
    | _ => ChaCha20.blockState key counter nonce
  pure (.of (stateBytes s) (← fs.hex "state"))

/-- `chacha-block key=<32> counter=<n> nonce=<12> out=<64>`: section 2.3.1's
`chacha20_block`. -/
def chachaBlock (fs : Fields) : Except String Outcome := do
  pure (.of (toBytes (ChaCha20.block (← fs.vec "key" 32) (← fs.counter) (← fs.vec "nonce" 12)))
    (← fs.hex "out"))

/-- `chacha20 key=<32> counter=<n> nonce=<12> pt=<P> ct=<C|error>`: section 2.4.1. -/
def chacha20 (fs : Fields) : Except String Outcome := do
  pure { got := ChaCha20.encrypt (← fs.vec "key" 32) (← fs.counter) (← fs.vec "nonce" 12)
           (← fs.hex "pt"),
         expected := ← fs.hexOrError "ct" }

/-- `poly1305 key=<32> msg=<M> tag=<16>`: section 2.5.1's `poly1305_mac`. -/
def poly1305 (fs : Fields) : Except String Outcome := do
  pure (.of (toBytes (Poly1305.mac (← fs.hex "msg") (← fs.vec "key" 32))) (← fs.hex "tag"))

/-- `poly1305-r key=<32> r=<number>`, `poly1305-s key=<32> s=<number>`, and `poly1305-acc
key=<32> msg=<M> acc=<number>` (the accumulator before `s` is added): section 2.5.2's trace,
numbers in hexadecimal. -/
def poly1305Num (which : String) (fs : Fields) : Except String Outcome := do
  let key ← fs.vec "key" 32
  let got := match which with
    | "r" => Poly1305.rOf key
    | "s" => Poly1305.sOf key
    | _ => 0
  let got ← if which == "acc" then pure (Poly1305.accumulate (Poly1305.rOf key) (← fs.hex "msg"))
    else pure got
  let expected ← parseHexNat (← fs.str which)
  pure (.of (numToBeBytes got 17) (numToBeBytes expected 17))

/-- `poly1305-keygen key=<32> nonce=<12> otk=<32>`: section 2.6.1. -/
def poly1305KeyGen (fs : Fields) : Except String Outcome := do
  pure (.of (toBytes (ChaCha20Poly1305.poly1305KeyGen (← fs.vec "key" 32) (← fs.vec "nonce" 12)))
    (← fs.hex "otk"))

/-- `chacha-aead-macdata aad=<A> ct=<C> data=<D>`: section 2.8.1's `mac_data`. -/
def chachaMacData (fs : Fields) : Except String Outcome := do
  pure (.of (ChaCha20Poly1305.macData (← fs.hex "aad") (← fs.hex "ct")) (← fs.hex "data"))

/-- The nonce of a `chacha-aead-*` line: `nonce=<12>`, or section 2.8.1's `constant=<4> iv=<8>`. -/
def chachaNonce (fs : Fields) : Except String (Vector UInt8 12) := do
  if (fs.lookup "nonce").isSome then fs.vec "nonce" 12
  else pure (ChaCha20Poly1305.nonceOf (← fs.vec "constant" 4) (← fs.vec "iv" 8))

/-- `chacha-aead-seal key=<32> nonce=<12> aad=<A> pt=<P> out=<C || T | error>`: section 2.8.1's
`chacha20_aead_encrypt`. -/
def chachaSeal (fs : Fields) : Except String Outcome := do
  let r := ChaCha20Poly1305.encrypt (← fs.vec "key" 32) (← chachaNonce fs) (← fs.hex "aad")
    (← fs.hex "pt")
  pure { got := r.map fun (c, t) => c ++ toBytes t, expected := ← fs.hexOrError "out" }

/-- `chacha-aead-open key=<32> nonce=<12> aad=<A> ct=<C> tag=<16> pt=<P|error>`: section 2.8's
decryption. -/
def chachaOpen (flip : Option Nat) (fs : Fields) : Except String Outcome := do
  let tag ← fs.vec "tag" 16
  let tag := match flip with
    | some i => tag.set! (i / 8 % 16) (tag[i / 8 % 16]! ^^^ (1 <<< (i % 8).toUInt8))
    | none => tag
  let pt ← fs.hexOrError "pt"
  pure { got := ChaCha20Poly1305.decrypt (← fs.vec "key" 32) (← chachaNonce fs) (← fs.hex "aad")
           (← fs.hex "ct") tag,
         expected := if flip.isSome then none else pt }

/-- `xchacha-hchacha key=<32> nonce=<16> out=<32>`: draft-irtf-cfrg-xchacha-03 section 2.2. -/
def hchacha (fs : Fields) : Except String Outcome := do
  pure (.of (toBytes (XChaCha20.hchacha20 (← fs.vec "key" 32) (← fs.vec "nonce" 16)))
    (← fs.hex "out"))

/-- `xchacha20 key=<32> counter=<n> nonce=<24> pt=<P> ct=<C|error>`: section 2.3.1. -/
def xchacha20 (fs : Fields) : Except String Outcome := do
  pure { got := XChaCha20.encrypt (← fs.vec "key" 32) (← fs.counter) (← fs.vec "nonce" 24)
           (← fs.hex "pt"),
         expected := ← fs.hexOrError "ct" }

/-- `xchacha-aead-seal key=<32> nonce=<24> aad=<A> pt=<P> out=<C || T | error>`. -/
def xchachaSeal (fs : Fields) : Except String Outcome := do
  let r := XChaCha20.aeadEncrypt (← fs.vec "key" 32) (← fs.vec "nonce" 24) (← fs.hex "aad")
    (← fs.hex "pt")
  pure { got := r.map fun (c, t) => c ++ toBytes t, expected := ← fs.hexOrError "out" }

/-- `xchacha-aead-open key=<32> nonce=<24> aad=<A> ct=<C> tag=<16> pt=<P|error>`. -/
def xchachaOpen (flip : Option Nat) (fs : Fields) : Except String Outcome := do
  let tag ← fs.vec "tag" 16
  let tag := match flip with
    | some i => tag.set! (i / 8 % 16) (tag[i / 8 % 16]! ^^^ (1 <<< (i % 8).toUInt8))
    | none => tag
  let pt ← fs.hexOrError "pt"
  pure { got := XChaCha20.aeadDecrypt (← fs.vec "key" 32) (← fs.vec "nonce" 24)
           (← fs.hex "aad") (← fs.hex "ct") tag,
         expected := if flip.isSome then none else pt }

def algorithms : List (String × Rfc5116.Algorithm) :=
  [("chacha20-poly1305", Rfc5116.chacha20Poly1305), ("aes-128-gcm", Rfc5116.aes128Gcm),
   ("aes-256-gcm", Rfc5116.aes256Gcm)]

def Fields.alg (fs : Fields) : Except String Rfc5116.Algorithm := do
  let n ← fs.str "alg"
  let some a := algorithms.lookup n | throw s!"unknown algorithm '{n}'"
  pure a

/-- Flips bit `i mod 8·|b|` of the last octets of `b` that hold its tag (`tagLen` octets). -/
def flipTagBit (b : ByteArray) (tagLen i : Nat) : ByteArray :=
  if b.size < tagLen ∨ tagLen = 0 then b
  else
    let j := b.size - tagLen + i / 8 % tagLen
    b.set! j (b.get! j ^^^ (1 <<< (i % 8).toUInt8))

/-- `aead-seal alg=<name> key=<K> nonce=<N> aad=<A> pt=<P> out=<C | error>`: RFC 5116 section
2.1. -/
def aeadSeal (fs : Fields) : Except String Outcome := do
  pure { got := (← fs.alg).encrypt (← fs.hex "key") (← fs.hex "nonce") (← fs.hex "aad")
           (← fs.hex "pt"),
         expected := ← fs.hexOrError "out" }

/-- `aead-open alg=<name> key=<K> nonce=<N> aad=<A> ct=<C> pt=<P | error>`: RFC 5116 section 2.2,
`C` with its tag. -/
def aeadOpen (flip : Option Nat) (fs : Fields) : Except String Outcome := do
  let alg ← fs.alg
  let ct ← fs.hex "ct"
  let ct := match flip with | some i => flipTagBit ct alg.tagLen i | none => ct
  let pt ← fs.hexOrError "pt"
  pure { got := alg.decrypt (← fs.hex "key") (← fs.hex "nonce") (← fs.hex "aad") ct,
         expected := if flip.isSome then none else pt }

def variantOf (key : ByteArray) : Except String Aes.Variant :=
  match key.size with
  | 16 => pure Aes.aes128
  | 24 => pure Aes.aes192
  | 32 => pure Aes.aes256
  | n => throw s!"no AES variant has a {n}-octet key"

/-- The forward cipher of an AES key of any of the three sizes. -/
def ciphOf (key : ByteArray) : Except String (Gcm.Block → Gcm.Block) := do
  let v ← variantOf key
  match toVector? key (4 * v.Nk) with
  | some k => pure (Gcm.aesCiph v k)
  | none => throw "bad key"

def wordsOf (w : Array Aes.Word) : ByteArray :=
  w.foldl (fun acc x => acc ++ toBytes x) ByteArray.empty

/-- `constant name=<sbox|invsbox|rcon> bytes=<octets>`: a table of the spec against the octets a
script read from FIPS 197's text. -/
def constantVector (fs : Fields) : Except String Outcome := do
  let got ← match ← fs.str "name" with
    | "sbox" => pure (toBytes Tables.sboxTable)
    | "invsbox" => pure (toBytes Tables.invSboxTable)
    | "rcon" => pure (toBytes Tables.rconTable)
    | n => throw s!"unknown constant '{n}'"
  pure (.of got (← fs.hex "bytes"))

/-- `aes-keyexp key=<K> w=<words>`: FIPS 197 section 5.2's `KEYEXPANSION()`, all
`4·(Nr+1)` words, or `w=<word> i=<i>` for the word `w[i]` alone. -/
def aesKeyExp (fs : Fields) : Except String Outcome := do
  let key ← fs.hex "key"
  let v ← variantOf key
  let w := Aes.keyExpansion v.Nk v.Nr key
  match fs.lookup "i" with
  | some _ => pure (.of (toBytes (w.getD (← fs.nat "i") #v[0, 0, 0, 0])) (← fs.hex "w"))
  | none => pure (.of (wordsOf w) (← fs.hex "w"))

/-- `aes-encrypt`, `aes-decrypt`, `aes-eqdecrypt key=<K> in=<16> out=<16>`: equation 5.1 with
`CIPHER()`, `INVCIPHER()` or `EQINVCIPHER()`. -/
def aesBlock (which : String) (fs : Fields) : Except String Outcome := do
  let key ← fs.hex "key"
  let v ← variantOf key
  let some k := toVector? key (4 * v.Nk) | throw "bad key"
  let x ← fs.vec "in" 16
  let y := match which with
    | "encrypt" => Aes.encrypt v k x
    | "decrypt" => Aes.decrypt v k x
    | _ => Aes.eqDecrypt v k x
  pure (.of (toBytes y) (← fs.hex "out"))

/-- `aes-trace mode=<cipher|inv|eqinv> key=<K> in=<16> round=<r> step=<name> value=<16>`: the
state at one step of round `r`, as FIPS 197 (2001) Appendix C prints it. The state is rebuilt
from the spec's transformations in the order of Algorithm 1, 3 or 4; the steps are `start`,
`s_box`, `s_row`, `m_col`, `k_sch` (cipher), `istart`, `is_row`, `is_box`, `ik_sch`, `ik_add`
(inverse cipher) and `istart`, `is_box`, `is_row`, `im_col`, `ik_sch`, `ik_add` (equivalent
inverse cipher); `k_sch` and `ik_sch` are the round key. Round 0's `input`, `iinput`, `k_sch`
and `ik_sch` and the last round's `output` and `ioutput` are the ends. -/
def aesTrace (fs : Fields) : Except String Outcome := do
  let key ← fs.hex "key"
  let v ← variantOf key
  let x ← fs.vec "in" 16
  let r ← fs.nat "round"
  let step ← fs.str "step"
  let mode ← fs.str "mode"
  let Nr := v.Nr
  let roundKey (w : Array Aes.Word) (i : Nat) : ByteArray :=
    (List.range 4).foldl (fun acc c => acc ++ toBytes (w.getD (4 * i + c) #v[0, 0, 0, 0]))
      ByteArray.empty
  let got ← match mode with
    | "cipher" =>
      let w := Aes.keyExpansion v.Nk Nr key
      let start (k : Nat) : Aes.State :=
        (List.range' 1 (k - 1)).foldl (fun s round =>
          Aes.addRoundKey (Aes.mixColumns (Aes.shiftRows (Aes.subBytes s))) w round)
          (Aes.addRoundKey x w 0)
      match step with
      | "input" => pure (toBytes x)
      | "k_sch" => pure (roundKey w r)
      | "start" => pure (toBytes (start r))
      | "s_box" => pure (toBytes (Aes.subBytes (start r)))
      | "s_row" => pure (toBytes (Aes.shiftRows (Aes.subBytes (start r))))
      | "m_col" => pure (toBytes (Aes.mixColumns (Aes.shiftRows (Aes.subBytes (start r)))))
      | "output" => pure (toBytes (Aes.cipher x Nr w))
      | s => throw s!"unknown step '{s}'"
    | "inv" =>
      let w := Aes.keyExpansion v.Nk Nr key
      -- Appendix C numbers the inverse cipher's rounds 1 to Nr in the order they run: its
      -- round `k` uses round key `Nr - k`.
      let start (k : Nat) : Aes.State :=
        (List.range' 1 (k - 1)).foldl (fun s j =>
          Aes.invMixColumns (Aes.addRoundKey (Aes.invSubBytes (Aes.invShiftRows s)) w (Nr - j)))
          (Aes.addRoundKey x w Nr)
      match step with
      | "iinput" => pure (toBytes x)
      | "ik_sch" => pure (roundKey w (Nr - r))
      | "istart" => pure (toBytes (start r))
      | "is_row" => pure (toBytes (Aes.invShiftRows (start r)))
      | "is_box" => pure (toBytes (Aes.invSubBytes (Aes.invShiftRows (start r))))
      | "ik_add" =>
        pure (toBytes (Aes.addRoundKey (Aes.invSubBytes (Aes.invShiftRows (start r))) w (Nr - r)))
      | "ioutput" => pure (toBytes (Aes.invCipher x Nr w))
      | s => throw s!"unknown step '{s}'"
    | "eqinv" =>
      let dw := Aes.keyExpansionEIC v.Nk Nr key
      let start (k : Nat) : Aes.State :=
        (List.range' 1 (k - 1)).foldl (fun s j =>
          Aes.addRoundKey (Aes.invMixColumns (Aes.invShiftRows (Aes.invSubBytes s))) dw (Nr - j))
          (Aes.addRoundKey x dw Nr)
      match step with
      | "iinput" => pure (toBytes x)
      | "ik_sch" => pure (roundKey dw (Nr - r))
      | "istart" => pure (toBytes (start r))
      | "is_box" => pure (toBytes (Aes.invSubBytes (start r)))
      | "is_row" => pure (toBytes (Aes.invShiftRows (Aes.invSubBytes (start r))))
      | "im_col" => pure (toBytes (Aes.invMixColumns (Aes.invShiftRows (Aes.invSubBytes (start r)))))
      | "ik_add" =>
        let s := Aes.invShiftRows (Aes.invSubBytes (start r))
        let s := if r = Nr then s else Aes.invMixColumns s
        pure (toBytes (Aes.addRoundKey s dw (Nr - r)))
      | "ioutput" => pure (toBytes (Aes.eqInvCipher x Nr dw))
      | s => throw s!"unknown step '{s}'"
    | m => throw s!"unknown mode '{m}'"
  pure (.of got (← fs.hex "value"))

/-- `ghash h=<16> x=<16m> y=<16>`: SP 800-38D section 6.4's `GHASH_H(X)`. -/
def ghashVector (fs : Fields) : Except String Outcome := do
  pure { got := (Gcm.ghash (← fs.vec "h" 16) (← fs.hex "x")).map toBytes,
         expected := ← fs.hexOrError "y" }

/-- `polyval h=<16> x=<16s> y=<16>`: RFC 8452 section 3's `POLYVAL(H, X_1, ..., X_s)`, the
blocks of `x` in order. -/
def polyvalVector (fs : Fields) : Except String Outcome := do
  let x ← fs.hex "x"
  if x.size % 16 ≠ 0 then throw s!"field 'x' is {x.size} octets, not whole blocks"
  pure (.of (toBytes (Polyval.polyval (← fs.vec "h" 16) (Polyval.padBlocks x))) (← fs.hex "y"))

/-- `gcm-h key=<K> h=<16>`: section 7.1 step 1, `H = CIPH_K(0^128)`. -/
def gcmH (fs : Fields) : Except String Outcome := do
  pure (.of (toBytes ((← ciphOf (← fs.hex "key")) (Gcm.ofInt 0))) (← fs.hex "h"))

/-- `gcm-j0 key=<K> iv=<IV> j0=<16>`: section 7.1 step 2's pre-counter block. -/
def gcmJ0 (fs : Fields) : Except String Outcome := do
  let ciph ← ciphOf (← fs.hex "key")
  pure { got := (Gcm.j0 (ciph (Gcm.ofInt 0)) (← fs.hex "iv")).map toBytes,
         expected := ← fs.hexOrError "j0" }

/-- `gcm-ae key=<K> iv=<IV> aad=<A> pt=<P> t=<bits> ct=<C | error> tag=<T>`: section 7.1's
`GCM-AE_K(IV, P, A)`, compared as `C || T`; `t` defaults to `8·|T|`. -/
def gcmAe (fs : Fields) : Except String Outcome := do
  let ct ← fs.hexOrError "ct"
  let t ← match fs.lookup "t" with
    | some _ => fs.nat "t"
    | none => pure (8 * (← fs.hex "tag").size)
  let expected ← match ct with
    | some c => pure (some (c ++ (← fs.hex "tag")))
    | none => pure none
  let r := Gcm.encrypt (← ciphOf (← fs.hex "key")) t (← fs.hex "iv") (← fs.hex "pt") (← fs.hex "aad")
  pure { got := r.map fun (c, tag) => c ++ tag, expected }

/-- `gcm-tag key=<K> iv=<IV> aad=<A> pt=<P> tag=<T>`: the tag alone of `GCM-AE_K(IV, P, A)`,
`t = 8·|T|`. -/
def gcmTag (fs : Fields) : Except String Outcome := do
  let tag ← fs.hex "tag"
  let r := Gcm.encrypt (← ciphOf (← fs.hex "key")) (8 * tag.size) (← fs.hex "iv") (← fs.hex "pt")
    (← fs.hex "aad")
  pure { got := r.map (·.2), expected := some tag }

/-- `gcm-ad key=<K> iv=<IV> aad=<A> ct=<C> tag=<T> t=<bits> pt=<P | error>`: section 7.2's
`GCM-AD_K(IV, C, A, T)`; `t` defaults to `8·|T|`. -/
def gcmAd (flip : Option Nat) (fs : Fields) : Except String Outcome := do
  let tag ← fs.hex "tag"
  let t ← match fs.lookup "t" with
    | some _ => fs.nat "t"
    | none => pure (8 * tag.size)
  let tag := match flip with | some i => flipTagBit tag tag.size i | none => tag
  let pt ← fs.hexOrError "pt"
  pure { got := Gcm.decrypt (← ciphOf (← fs.hex "key")) t (← fs.hex "iv") (← fs.hex "ct")
           (← fs.hex "aad") tag,
         expected := if flip.isSome then none else pt }

/-- `gcm-siv-seal key=<32> nonce=<12> aad=<A> pt=<P> out=<C || T | error>`: RFC 8452 section 4's
encryption with a 32-octet key-generating key, compared as the ciphertext with the tag appended. -/
def gcmSivSeal (fs : Fields) : Except String Outcome := do
  let r := GcmSiv.encrypt (← fs.vec "key" (4 * Aes.aes256.Nk)) (← fs.vec "nonce" 12) (← fs.hex "pt")
    (← fs.hex "aad")
  pure { got := r.map fun (c, t) => c ++ toBytes t, expected := ← fs.hexOrError "out" }

/-- `gcm-siv-open key=<32> nonce=<12> aad=<A> out=<C || T> pt=<P | error>`: section 5's
decryption of the ciphertext with its last 16 octets as the tag. -/
def gcmSivOpen (flip : Option Nat) (fs : Fields) : Except String Outcome := do
  let out ← fs.hex "out"
  let out := match flip with | some i => flipTagBit out 16 i | none => out
  if out.size < 16 then throw s!"field 'out' is {out.size} octets, shorter than a tag"
  let some t := toVector? (slice out (out.size - 16) out.size) 16 | throw "bad tag"
  let pt ← fs.hexOrError "pt"
  pure { got := GcmSiv.decrypt (← fs.vec "key" (4 * Aes.aes256.Nk)) (← fs.vec "nonce" 12)
           (slice out 0 (out.size - 16)) (← fs.hex "aad") t,
         expected := if flip.isSome then none else pt }

def suites : List (String × Tls13.CipherSuite) :=
  [("TLS_AES_128_GCM_SHA256", .aes128GcmSha256), ("TLS_AES_256_GCM_SHA384", .aes256GcmSha384),
   ("TLS_CHACHA20_POLY1305_SHA256", .chacha20Poly1305Sha256)]

def Fields.suite (fs : Fields) : Except String Tls13.CipherSuite := do
  let n ← fs.str "suite"
  let some s := suites.lookup n | throw s!"unknown cipher suite '{n}'"
  pure s

def Fields.seq (fs : Fields) : Except String UInt64 := do
  let n ← fs.nat "seq"
  if n ≥ 2 ^ 64 then throw "seq is not a 64-bit value"
  pure n.toUInt64

/-- `tls13-nonce iv=<IV> seq=<n> nonce=<N>`: RFC 8446 section 5.3's per-record nonce. -/
def tlsNonce (fs : Fields) : Except String Outcome := do
  pure (.of (Tls13.perRecordNonce (← fs.hex "iv") (← fs.seq)) (← fs.hex "nonce"))

/-- `tls13-protect suite=<name> key=<K> iv=<IV> seq=<n> content=<octets> type=<n>
padding=<n> record=<TLSCiphertext | error>`: RFC 8446 section 5.2's protection of the
`TLSInnerPlaintext` of `content`, `type` and `padding` zero octets. -/
def tlsProtect (fs : Fields) : Except String Outcome := do
  let type ← fs.nat "type"
  let inner := Tls13.innerPlaintext (← fs.hex "content") type.toUInt8 (← fs.nat "padding")
  pure { got := Tls13.protect (← fs.suite) (← fs.hex "key") (← fs.hex "iv") (← fs.seq) inner,
         expected := ← fs.hexOrError "record" }

/-- `tls13-deprotect suite=<name> key=<K> iv=<IV> seq=<n> record=<TLSCiphertext>
inner=<TLSInnerPlaintext | error>`: section 5.2's deprotection. -/
def tlsDeprotect (flip : Option Nat) (fs : Fields) : Except String Outcome := do
  let record ← fs.hex "record"
  let record := match flip with | some i => flipTagBit record 16 i | none => record
  let inner ← fs.hexOrError "inner"
  pure { got := Tls13.deprotect (← fs.suite) (← fs.hex "key") (← fs.hex "iv") (← fs.seq) record,
         expected := if flip.isSome then none else inner }

/-- The functions of the vector files; the second component flips a tag bit when given one. -/
def evaluators : List (String × (Option Nat → Fields → Except String Outcome)) :=
  [ ("chacha-qround", fun _ => chachaQround),
    ("chacha-qround-state", fun _ => chachaQroundState),
    ("chacha-setup", fun _ => chachaState "setup"),
    ("chacha-rounds", fun _ => chachaState "rounds"),
    ("chacha-block-state", fun _ => chachaState "block"),
    ("chacha-block", fun _ => chachaBlock),
    ("chacha20", fun _ => chacha20),
    ("poly1305", fun _ => poly1305),
    ("poly1305-r", fun _ => poly1305Num "r"),
    ("poly1305-s", fun _ => poly1305Num "s"),
    ("poly1305-acc", fun _ => poly1305Num "acc"),
    ("poly1305-keygen", fun _ => poly1305KeyGen),
    ("chacha-aead-macdata", fun _ => chachaMacData),
    ("chacha-aead-seal", fun _ => chachaSeal),
    ("chacha-aead-open", chachaOpen),
    ("xchacha-hchacha", fun _ => hchacha),
    ("xchacha20", fun _ => xchacha20),
    ("xchacha-aead-seal", fun _ => xchachaSeal),
    ("xchacha-aead-open", xchachaOpen),
    ("aead-seal", fun _ => aeadSeal),
    ("aead-open", aeadOpen),
    ("constant", fun _ => constantVector),
    ("aes-keyexp", fun _ => aesKeyExp),
    ("aes-encrypt", fun _ => aesBlock "encrypt"),
    ("aes-decrypt", fun _ => aesBlock "decrypt"),
    ("aes-eqdecrypt", fun _ => aesBlock "eqdecrypt"),
    ("aes-trace", fun _ => aesTrace),
    ("ghash", fun _ => ghashVector),
    ("polyval", fun _ => polyvalVector),
    ("gcm-h", fun _ => gcmH),
    ("gcm-j0", fun _ => gcmJ0),
    ("gcm-ae", fun _ => gcmAe),
    ("gcm-tag", fun _ => gcmTag),
    ("gcm-ad", gcmAd),
    ("gcm-siv-seal", fun _ => gcmSivSeal),
    ("gcm-siv-open", gcmSivOpen),
    ("tls13-nonce", fun _ => tlsNonce),
    ("tls13-protect", fun _ => tlsProtect),
    ("tls13-deprotect", tlsDeprotect) ]

/-- The functions whose successful vectors are rerun with a tag bit flipped. -/
def flippable : List String :=
  ["chacha-aead-open", "xchacha-aead-open", "aead-open", "gcm-ad", "gcm-siv-open",
   "tls13-deprotect"]

/-- Evaluates a vector line: `[]` for a blank or comment line, else each function name it ran
with its outcome (two for a flippable function expected to succeed). `number` picks the flipped
bit. -/
def evalLine (line : String) (number : Nat) : Except String (List (String × Outcome)) := do
  let words := (line.splitOn " ").filter (· ≠ "")
  match words with
  | [] => pure []
  | name :: rest =>
    if name.startsWith "#" then pure []
    else
      let some f := evaluators.lookup name | throw s!"unknown function '{name}'"
      let fs ← parseFields rest
      let o ← f none fs
      if flippable.contains name && o.expected.isSome then
        pure [(name, o), (name ++ "/tag-bit-flip", ← f (some number) fs)]
      else pure [(name, o)]

end Aead.Vectors
