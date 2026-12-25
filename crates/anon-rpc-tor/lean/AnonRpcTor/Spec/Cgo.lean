import Aead.Spec.Aes
import Aead.Spec.Ctr
import Aead.Spec.Polyval

/-!
# Counter Galois Onion relay encryption (proposal 359)

Proposal 359, "Further Counter Galois Onion", builds the relay cell crypto in four levels, each
defined here as the proposal writes it:

- Level 1, the primitives: `UH` is POLYVAL (RFC 8452 section 3, `Aead.Spec.Polyval`) with a
  16-octet key over the message padded with zeros to whole blocks, `ENC_BC` and `DEC_BC` are
  AES-128 (FIPS 197, `Aead.Spec.Aes`), and `CTR_n(K, X)` is the first `n` octets of
  `ENC_BC(K, X) | ENC_BC(K, X+1) | …` (SP 800-38A counter mode, `Aead.Spec.Ctr`).
- Level 2: the tweakable block cipher `ET`, the LRW2 construction
  `ENC_ET((KB, KU), T, M) = UH(KU, T) ⊕ ENC_BC(KB, M ⊕ UH(KU, T))` and its inverse with
  `DEC_BC`, and the pseudorandom function
  `PRF((K, B), T, t) = CTR_{n_t}(K, MASK(UH(B, T)) + t·C)`, where `MASK` clears the low six bits
  of the final octet, `C = 31`, `n_0 = 493` and `n_1 = 80`.
- Level 3, the wide-block cipher UIV+ keyed by `(J, S)`:
  `ENC_UIV((J, S), H, (X_L, X_R)) = (Y_L, Y_R)` with `Y_L = ENC_ET(J, H | X_R, X_L)` and
  `Y_R = X_R ⊕ PRF(S, Y_L, 0)`; `DEC_UIV` undoes it, `X_R` first; and
  `UPDATE_UIV((J, S), N)` splits `PRF(S, N, 1)` into the next `J | S` and the next nonce.
- Level 4, the onion: each hop and direction keeps `(K, N, T')`, the UIV+ key, the nonce and
  the last tag, with `T'` zero at the start, and the tweak of a cell is `H = T' | AD`. A cell
  body is a 16-octet tag `T` and the 493-octet rest `C`, `X_L` and `X_R` of UIV+. The client
  uses `DEC_UIV` and the relays `ENC_UIV`:
  - `ENC_OP_DEST` (`encOpDest`): the client puts `N` in the tag of the message for the hop it
    sends to, decrypts with that hop's state and updates it with the old `N`.
  - `ENC_OP_MID` (`encOpMid`): each hop before it adds a layer with `DEC_UIV`.
  - `DEC_OR` (`decOr`): a relay encrypts a forward cell with `ENC_UIV`; the cell is for this
    relay when the new tag equals `N`, and then the relay updates its state with `N`.
  - `ENC_OR` (`encOr`): a relay originates a backward cell with `N` in the tag and updates its
    state with the tag the cell leaves with.
  - `PROC_OR` (`procOr`): a relay adds its layer to a backward cell from a farther hop.
  - `DEC_OP` (`decOpHop`, `decOp`): the client peels the hops from the first, and the cell is
    from hop `i` when the tag after hop `i`'s `DEC_UIV` equals `N_i`; that hop then updates
    with the tag the cell arrived with.
  Every step stores in `T'` the tag the proposal names: the arriving tag for the client's
  operations and the leaving tag for the relay's.
- Key setup: the circuit handshake's key material lists the forward `K` and `N`, the backward
  `K` and `N`, and `KH`, the 20-octet binding, in that order (`ofMaterial`).

The proposal leaves two encodings to its reference implementation, which the test vectors fix:
`+ t·C` adds to the 128-bit value of the masked hash read big-endian (SP 800-38D's `int`, the
order counter mode increments in), and a key or a seed splits in the order the proposal lists
its parts (`KB | KU`, `K | B`, `J | S`, `J' | S' | N'`). Because `MASK` clears the low six bits
of the final octet and `C < 64`, the addition only fills those bits.

The authenticated SENDME of the proposal's integration section uses a cell's tag "after UIV
encryption/decryption" for its originator and before for its receiver: `encOpDest` and `encOr`
give the tag of the cell they send, and `decOr` and `decOpHop` the tag a recognized cell arrived
with.
-/

namespace AnonRpcTor.Spec.Cgo

open Aead.Spec

/-- A 16-octet block, `BLK_LEN`. -/
abbrev Block := Vector UInt8 16

/-- `C`, the counter offset of `PRF(…, 1)`. -/
def counterOffset : Nat := 31

/-- `n_0`, the length of `PRF(…, 0)`: the cell body after its tag. -/
def payloadLen : Nat := 493

/-- `n_1`, the length of `PRF(…, 1)`: the next UIV+ key and nonce. -/
def seedLen : Nat := 80

/-- `KLEN_UIV`, the octets of a UIV+ key. -/
def uivKeyLen : Nat := 64

/-- The octets of the circuit key material: each direction's `K` and `N`, then `KH`. -/
def materialLen : Nat := 2 * (uivKeyLen + 16) + 20

/-- Octet-wise exclusive-or of two blocks. -/
def xorBlock (a b : Block) : Block := Vector.zipWith (· ^^^ ·) a b

/-- `n` octets of `b` from `i`, as a fixed-length string; zero past the end of `b`. -/
def take (b : ByteArray) (i n : Nat) : Vector UInt8 n := Vector.ofFn fun j => b.get! (i + j.val)

/-- Octets `i` to `i + n` of a fixed-length string. -/
def part {m : Nat} (v : Vector UInt8 m) (i n : Nat) (h : i + n ≤ m) : Vector UInt8 n :=
  Vector.ofFn fun j => v[i + j.val]'(by omega)

/-! ## Level 1 -/

/-- `UH(K, M)`: POLYVAL keyed by `K` over `M` padded with zeros to whole blocks. -/
def uh (K : Block) (M : ByteArray) : Block := Polyval.polyval K (Polyval.padBlocks M)

/-- `ENC_BC(K, M)`: AES-128. -/
def encBc (K M : Block) : Block := Aes.encrypt Aes.aes128 K M

/-- `DEC_BC(K, M)`: the AES-128 inverse cipher. -/
def decBc (K M : Block) : Block := Aes.decrypt Aes.aes128 K M

/-- `CTR_n(K, X)`: the first `n` octets of `ENC_BC(K, X) | ENC_BC(K, X+1) | …`, the counter-mode
keystream from the initial block `X`, which is counter mode's encryption of `n` zero octets. -/
def ctr (K X : Block) (n : Nat) : ByteArray := Ctr.encrypt (encBc K) X (zeros n)

/-! ## Level 2 -/

/-- An `ET` key `(KB, KU)`: the block cipher key and the universal hash key. -/
structure EtKey where
  kb : Block
  ku : Block

/-- `KB | KU`. -/
def EtKey.ofBytes (b : Vector UInt8 32) : EtKey := ⟨part b 0 16 (by omega), part b 16 16 (by omega)⟩

/-- `ENC_ET((KB, KU), T, M) = UH(KU, T) ⊕ ENC_BC(KB, M ⊕ UH(KU, T))`. -/
def encEt (k : EtKey) (T : ByteArray) (M : Block) : Block :=
  let u := uh k.ku T
  xorBlock u (encBc k.kb (xorBlock M u))

/-- `DEC_ET((KB, KU), T, M) = UH(KU, T) ⊕ DEC_BC(KB, M ⊕ UH(KU, T))`. -/
def decEt (k : EtKey) (T : ByteArray) (M : Block) : Block :=
  let u := uh k.ku T
  xorBlock u (decBc k.kb (xorBlock M u))

/-- A `PRF` key `(K, B)`: the counter-mode key and the universal hash key. -/
structure PrfKey where
  k : Block
  b : Block

/-- `K | B`. -/
def PrfKey.ofBytes (b : Vector UInt8 32) : PrfKey := ⟨part b 0 16 (by omega), part b 16 16 (by omega)⟩

/-- `MASK(x)`: `x` with the low six bits of its final octet cleared. -/
def mask (x : Block) : Block := x.set 15 (x[15] &&& 0xc0)

/-- The initial counter block of `PRF(…, T, t)`: `MASK(UH(B, T)) + t·C`, the sum of 128-bit
big-endian values modulo `2^128`. -/
def prfStart (s : PrfKey) (T : Block) (t : Nat) : Block :=
  Gcm.ofInt ((Gcm.int (mask (uh s.b (toBytes T))) + t * counterOffset) % 2 ^ 128)

/-- `PRF((K, B), T, t) = CTR_{n_t}(K, MASK(UH(B, T)) + t·C)`, for `t` 0 or 1. -/
def prf (s : PrfKey) (T : Block) (t : Nat) : ByteArray :=
  ctr s.k (prfStart s T t) (if t = 0 then payloadLen else seedLen)

/-! ## Level 3 -/

/-- A UIV+ key `(J, S)`. -/
structure UivKey where
  j : EtKey
  s : PrfKey

/-- `J | S`. -/
def UivKey.ofBytes (b : Vector UInt8 64) : UivKey :=
  ⟨EtKey.ofBytes (part b 0 32 (by omega)), PrfKey.ofBytes (part b 32 32 (by omega))⟩

/-- A tweak `H = T' | AD`: the previous tag and the one-octet associated data. -/
def tweak (tag : Block) (ad : UInt8) : ByteArray := toBytes tag |>.push ad

/-- `ENC_UIV((J, S), H, (X_L, X_R)) = (Y_L, Y_R)`. -/
def encUiv (k : UivKey) (H : ByteArray) (x : Block × ByteArray) : Block × ByteArray :=
  let yl := encEt k.j (H ++ x.2) x.1
  (yl, xorBytes x.2 (prf k.s yl 0))

/-- `DEC_UIV((J, S), H, (Y_L, Y_R)) = (X_L, X_R)`. -/
def decUiv (k : UivKey) (H : ByteArray) (y : Block × ByteArray) : Block × ByteArray :=
  let xr := xorBytes y.2 (prf k.s y.1 0)
  (decEt k.j (H ++ xr) y.1, xr)

/-- `UPDATE_UIV((J, S), N)`: `J' | S' | N' = PRF(S, N, 1)`, the next key `(J', S')` and nonce
`N'`. -/
def updateUiv (k : UivKey) (N : Block) : UivKey × Block :=
  let o := prf k.s N 1
  (UivKey.ofBytes (take o 0 64), take o 64 16)

/-! ## Level 4 -/

/-- A hop's state in one direction: `K`, `N` and `T'`. -/
structure Hop where
  k : UivKey
  n : Block
  t' : Block

/-- A cell body: the tag `T` and the rest `C`. -/
abbrev Cell := Block × ByteArray

/-- A direction's state from its `K | N`, with `T'` zero. -/
def Hop.ofSeed (seed : Vector UInt8 80) : Hop :=
  ⟨UivKey.ofBytes (part seed 0 64 (by omega)), part seed 64 16 (by omega), Vector.replicate 16 0⟩

/-- The circuit key material: the forward state, the backward state and `KH`. -/
def ofMaterial (m : Vector UInt8 180) : Hop × Hop × Vector UInt8 20 :=
  (Hop.ofSeed (part m 0 80 (by omega)), Hop.ofSeed (part m 80 80 (by omega)),
    part m 160 20 (by omega))

/-- `ENC_OP_DEST`: the client's layer for the hop a message `M` is for. `T := N`,
`H := T' | AD`, `T' := T`, `(T, C) := DEC_UIV(K, H, (T, M))`, `(K, N) := UPDATE_UIV(K, N)`.
The result is the next state and the cell, whose tag the SENDME of this cell names. -/
def encOpDest (h : Hop) (ad : UInt8) (M : ByteArray) : Hop × Cell :=
  let c := decUiv h.k (tweak h.t' ad) (h.n, M)
  let (k, n) := updateUiv h.k h.n
  (⟨k, n, h.n⟩, c)

/-- `ENC_OP_MID`: the client's layer for a hop before the destination. `H := T' | AD`,
`T' := T`, `(T, C) := DEC_UIV(K, H, (T, C))`. -/
def encOpMid (h : Hop) (ad : UInt8) (c : Cell) : Hop × Cell :=
  ({ h with t' := c.1 }, decUiv h.k (tweak h.t' ad) c)

/-- `ENC_OP` to hop `d + 1` of `hops`, the client's forward states from the first hop: the
destination's layer, then each hop before it from the nearest to the first. A `d` past the
hops leaves them and the message unchanged. -/
def encOp (hops : List Hop) (d : Nat) (ad : UInt8) (M : ByteArray) : List Hop × Cell :=
  match hops[d]? with
  | none => (hops, (Vector.replicate 16 0, M))
  | some dest =>
    let (dest', c) := encOpDest dest ad M
    let (mids, c) := (hops.take d).foldr
      (fun h (acc : List Hop × Cell) =>
        let (h', c') := encOpMid h ad acc.2
        (h' :: acc.1, c')) ([], c)
    (mids ++ dest' :: hops.drop (d + 1), c)

/-- What a hop makes of a cell: for it, with its tag and body, or passed on. -/
inductive Seen where
  | mine (tag : Block) (body : ByteArray)
  | passed (c : Cell)

/-- `DEC_OR`: a relay's forward layer. `H := T' | AD`, `(T, C) := ENC_UIV(K, H, (T, C))`; when
`T = N` the cell is for this relay and `(K, N) := UPDATE_UIV(K, N)`; `T' := T` either way. A
recognized cell's tag is the one it arrived with. -/
def decOr (h : Hop) (ad : UInt8) (c : Cell) : Hop × Seen :=
  let c' := encUiv h.k (tweak h.t' ad) c
  if c'.1 = h.n then
    let (k, n) := updateUiv h.k h.n
    (⟨k, n, c'.1⟩, .mine c.1 c'.2)
  else ({ h with t' := c'.1 }, .passed c')

/-- `ENC_OR`: a relay originates a backward message `M`. `H := T' | AD`,
`(T, C) := ENC_UIV(K, H, (N, M))`, `(K, N) := UPDATE_UIV(K, T)`, `T' := T`. -/
def encOr (h : Hop) (ad : UInt8) (M : ByteArray) : Hop × Cell :=
  let c := encUiv h.k (tweak h.t' ad) (h.n, M)
  let (k, n) := updateUiv h.k c.1
  (⟨k, n, c.1⟩, c)

/-- `PROC_OR`: a relay adds its layer to a backward cell. `H := T' | AD`,
`(T, C) := ENC_UIV(K, H, (T, C))`, `T' := T`. -/
def procOr (h : Hop) (ad : UInt8) (c : Cell) : Hop × Cell :=
  let c' := encUiv h.k (tweak h.t' ad) c
  ({ h with t' := c'.1 }, c')

/-- `DEC_OP_INNER` for one hop: `H := T' | AD`, `(T₁, C) := DEC_UIV(K, H, (T, C))`; when
`T₁ = N` the cell is from this hop, `(K, N) := UPDATE_UIV(K, T)` and `T' := T`; otherwise
`T' := T` and the cell `(T₁, C)` goes to the next hop. A recognized cell's tag is the one it
arrived with. -/
def decOpHop (h : Hop) (ad : UInt8) (c : Cell) : Hop × Seen :=
  let c' := decUiv h.k (tweak h.t' ad) c
  if c'.1 = h.n then
    let (k, n) := updateUiv h.k c.1
    (⟨k, n, c.1⟩, .mine c.1 c'.2)
  else ({ h with t' := c.1 }, .passed c')

/-- `DEC_OP`: the client peels the backward states of `hops` from the first. The result is the
states, and the index of the hop the cell is from with its tag and body, or `none` for a
corrupted cell, which every hop has peeled. -/
def decOp (hops : List Hop) (ad : UInt8) (c : Cell) : List Hop × Option (Nat × Block × ByteArray) :=
  let rec go (i : Nat) (done : List Hop) : List Hop → Cell → List Hop × Option (Nat × Block × ByteArray)
    | [], _ => (done.reverse, none)
    | h :: rest, c =>
      match decOpHop h ad c with
      | (h', .mine tag body) => (done.reverse ++ h' :: rest, some (i, tag, body))
      | (h', .passed c') => go (i + 1) (h' :: done) rest c'
  go 0 [] hops c

end AnonRpcTor.Spec.Cgo
