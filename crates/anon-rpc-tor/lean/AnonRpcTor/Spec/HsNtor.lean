/-
The onion service handshake, client side, written from rend-spec-v3 "The introduction protocol"
and "NTOR-WITH-EXTRA-DATA" (`rend-spec/introduction-protocol.md#NTOR-WITH-EXTRA-DATA`, rend-spec-v3
section 3.3).

- `PROTOID` is `"tor-hs-ntor-curve25519-sha3-256-1"`, and `t_hsenc`, `t_hsverify`, `t_hsmac` and
  `m_hsexpand` append `":hs_key_extract"`, `":hs_verify"`, `":hs_mac"` and `":hs_key_expand"`.
- `MAC(key, message) = SHA3_256(htonll(len(key)) | key | message)`, `htonll` the 8-octet
  big-endian length.
- The client's encryption keys: `intro_secret_hs_input = EXP(B,x) | AUTH_KEY | X | B | PROTOID`,
  `info = m_hsexpand | N_hs_subcred` and
  `hs_keys = SHAKE256(intro_secret_hs_input | t_hsenc | info, S_KEY_LEN + MAC_LEN)`: `ENC_KEY`
  the first 32 octets, `MAC_KEY` the next 32.
- `x, X = KEYGEN()`: `X = EXP(9, x)`, X25519 of the base point (RFC 7748 section 6.1).
- The INTRODUCE1 encrypted section is `CLIENT_PK | ENCRYPTED_DATA | MAC`, with `CLIENT_PK = X`,
  `ENCRYPTED_DATA` the plaintext encrypted with the stream cipher under `ENC_KEY` (AES-256 in
  counter mode from an all-zero IV, a parameter here as in `Spec.HsLayer`) and
  `MAC = MAC(MAC_KEY, header | X | ENCRYPTED_DATA)`, `header` the message from `LEGACY_KEY_ID`
  through the extensions.
- The INTRODUCE1 body "SHOULD be padded up to 490 bytes, but MUST NOT be more than 490 bytes":
  the plaintext's padded length for a header is 490 less the header and the 64 octets of `X` and
  `MAC`, and none when that is negative.
- The service answers `Y | AUTH`. With `rend_secret_hs_input = EXP(Y,x) | EXP(B,x) | AUTH_KEY |
  B | X | Y | PROTOID`, `NTOR_KEY_SEED = MAC(rend_secret_hs_input, t_hsenc)`,
  `verify = MAC(rend_secret_hs_input, t_hsverify)` and
  `auth_input = verify | AUTH_KEY | B | Y | X | PROTOID | "Server"`, the client accepts only when
  `AUTH = MAC(auth_input, t_hsmac)` and neither `EXP` result is all zeros (RFC 7748 section 6.1).
- The key material is `SHAKE256(NTOR_KEY_SEED | m_hsexpand)`, read as a stream.

The client in `onion/ntor.rs` reads `Y | AUTH` from the first 64 octets of the reply.
-/
import Keccak.Spec.Bytes
import Ecc.Spec.Montgomery
import AnonRpcTor.Spec.Hex
import AnonRpcTor.Spec.Octets
import AnonRpcTor.Spec.Crypt

namespace AnonRpcTor.Spec.HsNtor

open AnonRpcTor.Spec

/-- An octet string. -/
abbrev Octets := List UInt8

def ba (l : Octets) : ByteArray := ⟨l.toArray⟩

/-- SHA3-256 (FIPS 202) of an octet string. -/
def sha3 (m : Octets) : Octets := (Keccak.Spec.Bytes.sha3_256 (ba m)).data.toList

/-- The first `n` octets of SHAKE256 (FIPS 202) of an octet string. -/
def shake (m : Octets) (n : Nat) : Octets := (Keccak.Spec.Bytes.shake256 (ba m) n).data.toList

/-- `htonll(n)`: eight octets, big-endian. -/
def htonll (n : Nat) : Octets := (beBytes 8 n).map UInt8.ofNat

/-- `MAC(key, message) = SHA3_256(htonll(len(key)) | key | message)`. -/
def MAC (key message : Octets) : Octets := sha3 (htonll key.length ++ key ++ message)

/-- `EXP(P, k)`: X25519 (RFC 7748 section 5). -/
def EXP (P k : Octets) : Octets := Ecc.Spec.X25519.x25519 k P

def PROTOID : Octets := ofHex "746f722d68732d6e746f722d637572766532353531392d736861332d3235362d31"
def t_hsenc : Octets := PROTOID ++ ofHex "3a68735f6b65795f65787472616374"
def t_hsverify : Octets := PROTOID ++ ofHex "3a68735f766572696679"
def t_hsmac : Octets := PROTOID ++ ofHex "3a68735f6d6163"
def m_hsexpand : Octets := PROTOID ++ ofHex "3a68735f6b65795f657870616e64"
/-- `"Server"`. -/
def SERVER : Octets := ofHex "536572766572"

/-- RFC 7748 section 6.1: a shared secret of all zeros means the peer's point had small order. -/
def contributory (s : Octets) : Prop := ∃ b ∈ s, b ≠ 0

instance (s : Octets) : Decidable (contributory s) := by unfold contributory; infer_instance

/-- `(ENC_KEY, MAC_KEY)` for the client's secret `x`, `X`, `AUTH_KEY`, `B` and `N_hs_subcred`. -/
def introKeys (x X authKey B subcred : Octets) : Octets × Octets :=
  let k := shake (EXP B x ++ authKey ++ X ++ B ++ PROTOID ++ t_hsenc ++ m_hsexpand ++ subcred) 64
  (k.take 32, k.drop 32)

/-- `X` for the client's secret `x`: `EXP(9, x)`. -/
def keygen (x : Octets) : Octets := Ecc.Spec.X25519.x25519Base x

/-- The stream cipher's encryption of `data` under `key` from the start of the keystream `ks key`,
octet `i` added to octet `i` of the data. -/
def streamXor (ks : List Nat → Nat → Nat) (key data : Octets) : Octets :=
  (Tor1.xorFrom (ks (key.map UInt8.toNat)) 0 (data.map UInt8.toNat)).map UInt8.ofNat

/-- The INTRODUCE1 encrypted section `X | ENCRYPTED_DATA | MAC` for the client's `x`, `X`,
`AUTH_KEY`, `B`, `N_hs_subcred`, the message's header and the plaintext, under the stream
cipher `ks`. -/
def encryptedSection (ks : List Nat → Nat → Nat) (x X authKey B subcred header plaintext : Octets) :
    Octets :=
  let keys := introKeys x X authKey B subcred
  let C := streamXor ks keys.1 plaintext
  X ++ C ++ MAC keys.2 (header ++ X ++ C)

/-- The most an INTRODUCE1 body may hold. -/
def introduce1Max : Nat := 490

/-- The padded plaintext length for a header of `headerLen` octets: what brings the body to
`introduce1Max`, past `X` and `MAC`. -/
def paddedLen (headerLen : Nat) : Nat := introduce1Max - (headerLen + 32 + 32)

theorem streamXor_length (ks : List Nat → Nat → Nat) (key data : Octets) :
    (streamXor ks key data).length = data.length := by
  unfold streamXor
  suffices h : ∀ (f : Nat → Nat) p (l : List Nat), (Tor1.xorFrom f p l).length = l.length by
    simp [h]
  intro f p l
  induction l generalizing p with
  | nil => rfl
  | cons x l ih => simp [Tor1.xorFrom, ih]

/-- `rend_secret_hs_input`. -/
def rendSecret (x X authKey B Y : Octets) : Octets :=
  EXP Y x ++ EXP B x ++ authKey ++ B ++ X ++ Y ++ PROTOID

/-- `NTOR_KEY_SEED` of the reply's `Y`. -/
def keySeed (x X authKey B Y : Octets) : Octets := MAC (rendSecret x X authKey B Y) t_hsenc

/-- The reply is accepted: `AUTH` is right and neither shared secret is all zeros. -/
def accept (x X authKey B reply : Octets) : Prop :=
  let Y := reply.take 32
  let verify := MAC (rendSecret x X authKey B Y) t_hsverify
  (reply.drop 32).take 32 = MAC (verify ++ authKey ++ B ++ Y ++ X ++ PROTOID ++ SERVER) t_hsmac ∧
    contributory (EXP Y x) ∧ contributory (EXP B x)

instance (x X authKey B reply : Octets) : Decidable (accept x X authKey B reply) := by
  unfold accept; infer_instance

/-- How the client's `finish` refuses a reply. -/
inductive Refusal where
  | malformed
  | refused
  deriving DecidableEq, Repr

/-- The client's finish: `none` and a refusal, or the input whose SHAKE256 stream is the key
material. -/
def clientFinish (x X authKey B reply : Octets) : Except Refusal Octets :=
  if reply.length < 64 then .error .malformed
  else if accept x X authKey B reply then .ok (keySeed x X authKey B (reply.take 32) ++ m_hsexpand)
  else .error .refused

/-- tor's hs-ntor vector (`tests/vectors/onion.txt`). -/
def vAuth := ofHex "34e171e4358e501bff21ed907e96ac6bfef697c779d040bbaf49acc30fc5d21f"
def vSub := ofHex "0085d26a9deba252263bf0231aeac59b17ca11bad8a218238ad6487cbad68b57"
def vB := ofHex "8e5127a40e83aabf6493e41f142b6ee3604b85a3961cd7e38d247239aff71979"
def vx := ofHex "60b4d6bf5234dcf87a4e9d7487bdf3f4a69b6729835e825ca29089cfdda1e341"
def vReply := ofHex "8fbe0db4d4a9c7ff46701e3e0ee7fd05cd28be4f302460addeec9e93354ee7004a92e8437b8424d5e5ec279245d5c72b25a0327acf6daf902079fcb643d8b208"
def vSeed := ofHex "4d0c72fe8aff35559d95ecc18eb5a36883402b28cdfd48c8a530a5a3d7d578db"

/-- A finish result as a comparable value. -/
def view : Except Refusal Octets → Option Refusal × Octets
  | .ok k => (none, k)
  | .error e => (some e, [])

#guard view (clientFinish vx (Ecc.Spec.X25519.x25519Base vx) vAuth vB vReply) ==
  (none, vSeed ++ m_hsexpand)
#guard view (clientFinish vx (Ecc.Spec.X25519.x25519Base vx) vAuth vB
  (vReply.set 40 (vReply.getD 40 0 ^^^ 1))) == (some .refused, [])

-- The `hs_mac` vectors of `tests/vectors/onion.txt`.
#guard MAC (ofHex "77686f") (ofHex "6b6e6f77733f") ==
  ofHex "5e7da329630fdaa3eab7498bb1dc625bbb9ca968f10392b6af92d51d5db17473"
#guard MAC (ofHex "676f6e65") (ofHex "6279") ==
  ofHex "90071aabb06d3f7c777db41542f4790c7dd9e2e7b2b842f54c9c42bbdb37e9a0"

end AnonRpcTor.Spec.HsNtor
