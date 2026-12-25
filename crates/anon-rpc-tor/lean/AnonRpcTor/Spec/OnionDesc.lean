/-
The onion service descriptor's encrypted layers, from rend-spec-v3 "Hidden service descriptors:
encryption format [HS-DESC-ENCRYPTION-KEYS]" (section 2.5.3 of the v3 descriptor format).

Each of the superencrypted and encrypted layers is `SALT | ENCRYPTED | MAC`, `SALT` 16 octets and
`MAC` 32. The keys come from

    secret_input = SECRET_DATA | N_hs_subcred | INT_8(revision_counter)
    keys = SHAKE-256(secret_input | salt | STRING_CONSTANT, S_KEY_LEN + S_IV_LEN + MAC_KEY_LEN)
    SECRET_KEY = first S_KEY_LEN bytes of keys
    SECRET_IV  = next S_IV_LEN bytes of keys
    MAC_KEY    = last MAC_KEY_LEN bytes of keys

with S_KEY_LEN 32, S_IV_LEN 16 and MAC_KEY_LEN 32. The first layer's `SECRET_DATA` is the blinded
key. The MAC is

    D_MAC = SHA3-256(INT_8(len(MAC_KEY)) | MAC_KEY | INT_8(len(SALT)) | SALT | ENCRYPTED)

A client checks the MAC first. It deciphers `ENCRYPTED` with AES-256-CTR under `SECRET_KEY` and
`SECRET_IV` only when the MAC matches. The keystream is a parameter here, as `Spec.Tor1` keeps it:
`ks key iv p` is keystream octet `p`. SHAKE-256 and SHA3-256 are FIPS 202's
(`Keccak.Spec.Bytes`). rend-spec gives no vector for this layer, so the `#guard`s below seal a
layer as the section's encryption side does. Each then opens it, and once with its MAC flipped.
-/
import AnonRpcTor.Spec.OnionAddress
import AnonRpcTor.Spec.Crypt
import AnonRpcTor.Spec.Cert
import Ecc.Spec.Ed25519
import Sha2.Spec.Bytes
import Aead.Spec.Ctr

namespace AnonRpcTor.Spec.OnionDesc

open AnonRpcTor.Spec AnonRpcTor.Spec.Tor1

/-- FIPS 202's SHAKE-256 on octets, `n` octets out. -/
def shake256 (m : List Nat) (n : Nat) : List Nat :=
  (Keccak.Spec.Bytes.shake256 ⟨(m.map UInt8.ofNat).toArray⟩ n).data.toList.map (·.toNat)

/-- `secret_input | salt | STRING_CONSTANT`. -/
def kdfInput (secret subcred : List Nat) (revision : Nat) (salt constant : List Nat) : List Nat :=
  secret ++ subcred ++ beBytes 8 revision ++ salt ++ constant

/-- `keys`: the 80 octets of key, IV and MAC key. -/
def keys (secret subcred : List Nat) (revision : Nat) (salt constant : List Nat) : List Nat :=
  shake256 (kdfInput secret subcred revision salt constant) 80

def secretKey (k : List Nat) : List Nat := k.take 32
def secretIv (k : List Nat) : List Nat := (k.drop 32).take 16
def macKey (k : List Nat) : List Nat := (k.drop 48).take 32

/-- `D_MAC`. -/
def mac (macKey salt encrypted : List Nat) : List Nat :=
  OnionAddress.sha3_256 (beBytes 8 32 ++ macKey ++ beBytes 8 16 ++ salt ++ encrypted)

/-- A client opening a layer: none when it is shorter than `SALT` and `MAC` or the MAC differs,
the deciphered `ENCRYPTED` otherwise. -/
def decrypt (ks : List Nat → List Nat → Nat → Nat) (secret subcred : List Nat) (revision : Nat)
    (constant data : List Nat) : Option (List Nat) :=
  if data.length < 48 then none
  else
    let salt := data.take 16
    let encrypted := (data.drop 16).take (data.length - 48)
    let k := keys secret subcred revision salt constant
    if mac (macKey k) salt encrypted = data.drop (data.length - 32) then
      some (xorFrom (ks (secretKey k) (secretIv k)) 0 encrypted)
    else none

/-- AES-256 in counter mode (SP 800-38A section 6.5 over FIPS 197), the layer's cipher: keystream
octet `p` under a 32-octet key from the 16-octet initial counter block `iv`. Section 2.5.3 starts
the counter at `SECRET_IV`. -/
def aesKey (k : List Nat) (h : k.length = 32) : Vector UInt8 (4 * Aead.Spec.Aes.aes256.Nk) :=
  ⟨(k.map UInt8.ofNat).toArray, by simp [h, Aead.Spec.Aes.aes256]⟩

def aesIv (iv : List Nat) (h : iv.length = 16) : Vector UInt8 16 :=
  ⟨(iv.map UInt8.ofNat).toArray, by simp [h]⟩

def aesKs (k iv : List Nat) (p : Nat) : Nat :=
  if h : k.length = 32 ∧ iv.length = 16 then
    (Aead.Spec.Ctr.keystream (Aead.Spec.Gcm.aesCiph Aead.Spec.Aes.aes256 (aesKey k h.1))
      (aesIv iv h.2) p).toNat
  else 0

/-- The service sealing a layer, as section 2.5.3's encryption side does. -/
def encrypt (ks : List Nat → List Nat → Nat → Nat) (secret subcred : List Nat) (revision : Nat)
    (constant salt plaintext : List Nat) : List Nat :=
  let k := keys secret subcred revision salt constant
  let encrypted := xorFrom (ks (secretKey k) (secretIv k)) 0 plaintext
  salt ++ encrypted ++ mac (macKey k) salt encrypted

-- A toy keystream: the layer's checks don't depend on which keystream it is.
private def toyKs (key iv : List Nat) (p : Nat) : Nat := (key.getD (p % 32) 0 + iv.getD (p % 16) 0 + p) % 256
private def blinded : List Nat := (List.range 32).map (· * 7 % 256)
private def subcred : List Nat := (List.range 32).map (· * 13 % 256)
private def salt : List Nat := (List.range 16).map (· + 100)
private def plain : List Nat := OnionAddress.ascii "desc-auth-type x25519\n"
private def sealed : List Nat :=
  encrypt toyKs blinded subcred 42 (OnionAddress.ascii "hsdir-superencrypted-data") salt plain

#guard sealed.length = 16 + plain.length + 32
#guard decrypt toyKs blinded subcred 42 (OnionAddress.ascii "hsdir-superencrypted-data") sealed =
  some plain
-- A flipped MAC octet, another revision or another constant is refused.
#guard decrypt toyKs blinded subcred 42 (OnionAddress.ascii "hsdir-superencrypted-data")
  (sealed.set (sealed.length - 1) ((sealed.getD (sealed.length - 1) 0 + 1) % 256)) = none
#guard decrypt toyKs blinded subcred 43 (OnionAddress.ascii "hsdir-superencrypted-data") sealed = none
#guard decrypt toyKs blinded subcred 42 (OnionAddress.ascii "hsdir-encrypted-data") sealed = none
#guard decrypt toyKs blinded subcred 42 (OnionAddress.ascii "x") (sealed.take 47) = none

/-! ## The outer layer's signatures

rend-spec-v3's outer document (section 2.4, "descriptor-signing-key-cert" and "signature") is
checked twice. The descriptor signing key's Ed25519 signature covers the prefix
`"Tor onion service descriptor sig v3"` followed by the document up to and including
`"signature "`. The blinded key signs the descriptor-signing-key-cert, a cert-spec section 2.1
certificate (`Spec.Cert.parseEd`). Ed25519 is RFC 8032 section 5.1.7 with the strict checks of the
ed25519 package's specification (`Ecc.Spec.Ed25519.verifyStellar`) over FIPS 180-4's SHA-512. -/

/-- The signature prefix. -/
def SIG_PREFIX : List Nat := OnionAddress.ascii "Tor onion service descriptor sig v3"

/-- FIPS 180-4's SHA-512 on octets. -/
def sha512 (m : List UInt8) : List UInt8 := (Sha2.Spec.Bytes.sha512 ⟨m.toArray⟩).data.toList

/-- Ed25519 verification of `sig` on `m` under `pk`. -/
def edVerify (pk m sig : List Nat) : Bool :=
  Ecc.Spec.Ed25519.verifyStellar sha512 (pk.map UInt8.ofNat) (m.map UInt8.ofNat)
    (sig.map UInt8.ofNat)

/-- The descriptor-signing-key-cert parses and the blinded key signed it. -/
def certOk (blinded cert : List Nat) : Bool :=
  match Cert.parseEd cert with
  | .ok c => edVerify blinded c.signed c.signature
  | .error _ => false

/-- The outer document is accepted when both signatures verify. -/
def outerOk (signingKey blinded cert signed signature : List Nat) : Bool :=
  edVerify signingKey (SIG_PREFIX ++ signed) signature && certOk blinded cert

#guard SIG_PREFIX.length = 35

-- RFC 8032 section 7.1, TEST 1: the empty message.
private def hexs (s : String) : List Nat :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → List Nat
    | a :: b :: r => (16 * d a + d b) :: go r
    | _ => []
  go s.toList
private def pk1 : List Nat := hexs "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
private def sig1 : List Nat := hexs ("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555" ++
  "fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b")
#guard pk1.length = 32 && sig1.length = 64
#guard edVerify pk1 [] sig1
#guard !edVerify pk1 [0] sig1
#guard !edVerify pk1 [] (sig1.set 0 (sig1.getD 0 0 ^^^ 1))

-- SP 800-38A appendix F.5.5, CTR-AES256.Encrypt, block #1.
#guard xorFrom (aesKs (hexs "603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4")
    (hexs "f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff")) 0 (hexs "6bc1bee22e409f96e93d7e117393172a") =
  hexs "601ec313775789a5b7a7f504bbf3d228"

end AnonRpcTor.Spec.OnionDesc
