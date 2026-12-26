/-
The CREATE_FAST handshake and KDF-TOR, client side, written from tor-spec "CREATE_FAST/
CREATED_FAST cells" (`create-created-cells.md#create_fast`, section 5.1.3) and "KDF-TOR"
(`setting-circuit-keys.md#kdf-tor`, section 5.2.1).

- KDF-TOR: `K = H(K0 | [00]) | H(K0 | [01]) | H(K0 | [02]) | ...`, with `H` SHA-1 (FIPS 180-4),
  cut to the octets wanted.
- The client sends `X`, 20 random octets. The relay answers `Y | KH`, 20 octets each. With
  `K0 = X | Y`, `KH` is the first 20 octets of KDF-TOR(K0) and the key material the octets after.
  The client accepts only when `KH` matches.

The client in `handshake.rs` caps the key material at `KEY_MATERIAL_MAX` (128) octets, a
limit of its own API, and reads `Y | KH` from the first 40 octets of the reply.
-/
import Sha1.Spec
import AnonRpcTor.Spec.Hex

namespace AnonRpcTor.Spec.Fast

/-- An octet string. -/
abbrev Octets := List UInt8

/-- SHA-1 (FIPS 180-4 section 6.1) of an octet string. -/
def H (m : Octets) : Octets := (Sha1.Spec.Bytes.sha1 ⟨m.toArray⟩).data.toList

/-- `H(K0 | [i])` for `i` in `0 .. blocks`, joined. -/
def kdfBlocks (K0 : Octets) (blocks : Nat) : Octets :=
  ((List.range blocks).map fun i => H (K0 ++ [UInt8.ofNat i])).flatten

/-- KDF-TOR (section 5.2.1): the first `n` octets of `H(K0|[00]) | H(K0|[01]) | ...`. tor-spec
counts with one octet, so at most `255 * 20` octets are defined. -/
def kdfTor (K0 : Octets) (n : Nat) : Octets := (kdfBlocks K0 ((n + 19) / 20)).take n

/-- How the client's `finish` refuses a reply. -/
inductive Refusal where
  /-- The reply is shorter than `Y | KH`. -/
  | malformed
  /-- `KH` is wrong. -/
  | refused
  /-- More key material than the client's API gives. -/
  | tooLong
  deriving DecidableEq, Repr

/-- The key material limit of the client's API. -/
def KEY_MATERIAL_MAX : Nat := 128

/-- The client's finish: its `X`, the reply and `n` octets of key material wanted. -/
def clientFinish (X reply : Octets) (n : Nat) : Except Refusal Octets :=
  if reply.length < 40 then .error .malformed
  else if n > KEY_MATERIAL_MAX then .error .tooLong
  else
    let Y := reply.take 20
    let KH := (reply.drop 20).take 20
    let K := kdfTor (X ++ Y) (20 + n)
    if K.take 20 = KH then .ok (K.drop 20) else .error .refused

/-- A finish result as a comparable value. -/
def view : Except Refusal Octets → Option Refusal × Octets
  | .ok k => (none, k)
  | .error e => (some e, [])

/-- The CREATE_FAST vectors of `tests/vectors/handshake.txt` (from Arti 0.49 tor-proto
`crypto/handshake/fast.rs`). -/
def vec1X := ofHex "080E247DF7C252FCD2DC10F459703480C223E3A6"
def vec1Server := ofHex "BA95C0D092335428BF80093BBED0B7A26C49E1E8696FBF9C8D6BE26504219C000D26AFE370FCEF04"
def vec1Keys := ofHex "AFA89B4FC8CF882335A582C52478B5FCB1E08DAF707E2C2D23B8C27D30BD461F3DF98A3AF82221CB658AD0AA8680B99067E4F7DBC546970EA9A56B26433C71DA867BDD09C14A1308BC327D6A448D71D2382B3AB6AF0BB4E19649A8DFF607DB9C57A04AC3"
def vec2X := ofHex "5F786C724C2F5978474A04FA63772057AD896A03"
def vec2Server := ofHex "6210B037001405742FE78B6F5B34E6DB3C9F2F7E24239498613E0ED872E110A00774A3FCB37A7507"
def vec2Keys := ofHex "D41B65D83FB4B34A322B658BE4D706EDCD8B62813757E719118C394E1F22E1C8EA8959BAB30E856A914C3054946F547397094DE031F5BCA384C65C8880BF7AAB9CE7BEE33971F9DE8C22A23366F46BF8B5E5112321E216B0E02C62EEA3ABB72A0E062592"

#guard view (clientFinish vec1X vec1Server vec1Keys.length) == (none, vec1Keys)
#guard view (clientFinish vec2X vec2Server vec2Keys.length) == (none, vec2Keys)
#guard view (clientFinish vec1X vec2Server vec1Keys.length) == (some .refused, [])

end AnonRpcTor.Spec.Fast
