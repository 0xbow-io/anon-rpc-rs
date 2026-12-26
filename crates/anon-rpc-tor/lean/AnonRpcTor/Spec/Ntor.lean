/-
The ntor circuit handshake, client side, written from tor-spec "The ntor handshake"
(`create-created-cells.md#ntor`, tor-spec section 5.1.4) and "KDF-RFC5869"
(`setting-circuit-keys.md#kdf-rfc5869`, section 5.2.2).

- `PROTOID` is `"ntor-curve25519-sha256-1"`; `t_mac`, `t_key` and `t_verify` are PROTOID with
  `":mac"`, `":key_extract"` and `":verify"` appended, and `m_expand` with `":key_expand"`.
- `H(x, t)` is HMAC-SHA256 with key `t` and message `x`.
- The client sends `ID | B | X`, where `X = EXP(G, x)` is the X25519 public key of its secret `x`.
- The server answers `Y | AUTH`. The client computes
  `secret_input = EXP(Y,x) | EXP(B,x) | ID | B | X | Y | PROTOID`,
  `KEY_SEED = H(secret_input, t_key)`, `verify = H(secret_input, t_verify)` and
  `auth_input = verify | ID | B | Y | X | PROTOID | "Server"`, and accepts only when
  `AUTH = H(auth_input, t_mac)` and neither `EXP` result is the point at infinity, which for
  X25519 is the all-zero output (RFC 7748 section 6.1).
- The key material is `HKDF-Expand(KEY_SEED, m_expand, n)` (RFC 5869 section 2.3): tor-spec
  takes `KEY_SEED = HKDF-Extract(t_key, secret_input)` as the PRK.

The client in `handshake.rs` caps the key material at `KEY_MATERIAL_MAX` (128) octets, a
limit of its own API, and reads `Y | AUTH` from the first 64 octets of the reply.
-/
import Sha2.Spec.Hkdf
import Ecc.Spec.Montgomery
import AnonRpcTor.Spec.Hex

namespace AnonRpcTor.Spec.Ntor

open AnonRpcTor.Spec

/-- An octet string. -/
abbrev Octets := List UInt8

/-- An octet string as the SHA-2 specification's `ByteArray`. -/
def toBA (l : Octets) : ByteArray := ⟨l.toArray⟩

/-- `H(x, t)`: HMAC-SHA256 (RFC 2104, FIPS 198-1) with key `t` and message `x`. -/
def H (x t : Octets) : Octets := (Sha2.Spec.hmac Sha2.Spec.HashFunction.sha256 (toBA t) (toBA x)).data.toList

/-- `EXP(P, k)`: X25519 (RFC 7748 section 5) of scalar `k` and point `P`. -/
def EXP (P k : Octets) : Octets := Ecc.Spec.X25519.x25519 k P

/-- `PROTOID = "ntor-curve25519-sha256-1"`. -/
def PROTOID : Octets := "ntor-curve25519-sha256-1".toUTF8.toList

def t_mac : Octets := PROTOID ++ ":mac".toUTF8.toList
def t_key : Octets := PROTOID ++ ":key_extract".toUTF8.toList
def t_verify : Octets := PROTOID ++ ":verify".toUTF8.toList
def m_expand : Octets := PROTOID ++ ":key_expand".toUTF8.toList

/-- `"Server"`. -/
def SERVER : Octets := "Server".toUTF8.toList

/-- `secret_input = EXP(Y,x) | EXP(B,x) | ID | B | X | Y | PROTOID`. -/
def secretInput (x ID B X Y : Octets) : Octets := EXP Y x ++ EXP B x ++ ID ++ B ++ X ++ Y ++ PROTOID

/-- `auth_input = verify | ID | B | Y | X | PROTOID | "Server"`. -/
def authInput (verify ID B X Y : Octets) : Octets := verify ++ ID ++ B ++ Y ++ X ++ PROTOID ++ SERVER

/-- RFC 7748 section 6.1: a shared secret of all zeros means the peer's point had small order. -/
def contributory (s : Octets) : Prop := ∃ b ∈ s, b ≠ 0

instance (s : Octets) : Decidable (contributory s) := by unfold contributory; infer_instance

/-- How the client's `finish` refuses a reply. -/
inductive Refusal where
  /-- The reply is shorter than `Y | AUTH`. -/
  | malformed
  /-- `AUTH` is wrong or an `EXP` result is all zeros. -/
  | refused
  /-- More key material than the client's API gives. -/
  | tooLong
  deriving DecidableEq, Repr

/-- The key material limit of the client's API. -/
def KEY_MATERIAL_MAX : Nat := 128

/-- The client's finish: the client's secret `x`, the relay's `ID` and `B`, the client's `X`,
the reply, and `n` octets of key material wanted. -/
def clientFinish (x ID B X reply : Octets) (n : Nat) : Except Refusal Octets :=
  if reply.length < 64 then .error .malformed
  else
    let Y := reply.take 32
    let AUTH := (reply.drop 32).take 32
    let si := secretInput x ID B X Y
    let keySeed := H si t_key
    let verify := H si t_verify
    if AUTH = H (authInput verify ID B X Y) t_mac ∧ contributory (EXP Y x) ∧ contributory (EXP B x)
    then
      if n ≤ KEY_MATERIAL_MAX then
        match Sha2.Spec.Hkdf.expand Sha2.Spec.HashFunction.sha256 (toBA keySeed) (toBA m_expand) n with
        | some okm => .ok okm.data.toList
        | none => .error .tooLong
      else .error .tooLong
    else .error .refused

/-- The onionskin the client sends: `ID | B | X` with `X = EXP(G, x)`. -/
def onionskin (x ID B : Octets) : Octets := ID ++ B ++ Ecc.Spec.X25519.x25519Base x

/-- tor's ntor test vector (`tests/vectors/handshake.txt`, from Arti 0.49 tor-proto
`crypto/handshake/ntor.rs` `testvec`). -/
def vecX := ofHex "706f6461792069207075742e2e2e2e2e2e2e2e4a454c4c59206f6e2074686973"
def vecID := ofHex "69546f6c64596f7541626f75745374616972732e"
def vecB := ofHex "ccbc8541904d18af08753eae967874749e6149f873de937f57f8fd903a21c471"
def vecClient := ofHex "69546f6c64596f7541626f75745374616972732eccbc8541904d18af08753eae967874749e6149f873de937f57f8fd903a21c471e65dfdbef8b2635837fe2cebc086a8096eae3213e6830dc407516083d412b078"
def vecServer := ofHex "390480a14362761d6aec1fea840f6e9e928fb2adb7b25c670be1045e35133a371cbdf68b89923e1f85e8e18ee6e805ea333fe4849c790ffd2670bd80fec95cc8"
def vecKeys := ofHex "0c62dee7f48893370d0ef896758d35729867beef1a5121df80e00f79ed349af39b51cae125719182f19d932a667dae1afbf2e336e6910e7822223e763afad0a13342157969dc6b79"

#guard onionskin vecX vecID vecB == vecClient
/-- A finish result as a comparable value. -/
def view : Except Refusal Octets → Option Refusal × Octets
  | .ok k => (none, k)
  | .error e => (some e, [])

#guard view (clientFinish vecX vecID vecB (Ecc.Spec.X25519.x25519Base vecX) vecServer 72) ==
  (none, vecKeys)
#guard view (clientFinish vecX vecID vecB (Ecc.Spec.X25519.x25519Base vecX)
  (vecServer.set 40 (vecServer.getD 40 0 ^^^ 1)) 72) == (some .refused, [])

end AnonRpcTor.Spec.Ntor
