/-
The onion-service layer's relay cell crypto, from rend-spec-v3 over any keystream and any hash.

- "Key expansion" (`rendezvous-protocol.md`, the rendezvous protocol's key expansion):
  `K = KDF(NTOR_KEY_SEED | m_hsexpand, SHA3_256_LEN * 2 + S_KEY_LEN * 2)`; the first
  `SHA3_256_LEN` octets are the forward digest seed `Df`, the next `SHA3_256_LEN` the backward
  digest seed `Db`, the next `S_KEY_LEN` the forward key `Kf` and the last `S_KEY_LEN` the
  backward key `Kb`. The client authenticates the cells it sends with `Df` and encrypts them with
  `Kf`, and decrypts the cells it receives with `Kb` and checks them with `Db`.
- "Encryption handshake: hs-ntor" (`introduction-protocol.md`, `#NTOR-WITH-EXTRA-DATA`): the
  keys are used as tor-spec's relay cell crypto uses a hop's keys, "except that instead of using
  AES-128 and SHA1 for this hop, we use AES-256 and SHA3-256". So a cell is sealed and
  recognized as `Spec.Crypt` says (`sealBody`, `recognize`: the `Recognized` and `Digest` fields,
  the running digest over the body with the `Digest` field zeroed, the first four octets of the
  digest in the field) with the running digest's hash SHA3-256, and encrypted with the stream
  cipher AES-256 in counter mode with an all-zero IV.

The crate derives `MATERIAL_LEN = 148` octets: the four values above and, after them, the
`BINDING_LEN` octets the circuit binds with, which the layer returns untouched. A cell's SENDME
tag is the first `SENDME_TAG_LEN` octets of the digest that sealed or recognized it, as for a
tor1 hop, whose 20-octet SHA-1 digest is the whole tag.

The hash and the keystream are parameters, as in `Spec.Crypt`: `Proofs.HsLayer` instantiates
them with SHA-3's SHA3-256 and AES-256-CTR.
-/
import AnonRpcTor.Spec.Crypt

namespace AnonRpcTor.Spec.HsLayer

open AnonRpcTor.Spec.Tor1

/-- `SHA3_256_LEN`. -/
def sha3Len : Nat := 32

/-- `S_KEY_LEN` for AES-256. -/
def sKeyLen : Nat := 32

/-- `BINDING_LEN`. -/
def bindingLen : Nat := 20

/-- `SENDME_TAG_LEN`. -/
def tagLen : Nat := 20

/-- The layer and the binding from the key material `Df | Db | Kf | Kb | binding`, under the
hash `hash` and the keystream `keystream k` of each key `k`. -/
def layerOf (hash : List Nat → List Nat) (keystream : List Nat → Nat → Nat) (m : List Nat) :
    Layer × List Nat :=
  let df := m.take sha3Len
  let db := (m.drop sha3Len).take sha3Len
  let kf := (m.drop (2 * sha3Len)).take sKeyLen
  let kb := (m.drop (2 * sha3Len + sKeyLen)).take sKeyLen
  ({ forward := { stream := { key := keystream kf, pos := 0 }, running := { hash, msg := df } },
     backward := { stream := { key := keystream kb, pos := 0 }, running := { hash, msg := db } } },
   (m.drop (2 * sha3Len + 2 * sKeyLen)).take bindingLen)

/-- Originating a cell at the layer: seal it with the forward running digest, then encrypt it
with the forward stream. The SENDME tag, the encrypted body and the new layer. -/
def originate (L : Layer) (b : List Nat) : List Nat × List Nat × Layer :=
  let (d, sealed, r) := sealBody L.forward.running b
  let (out, s) := L.forward.stream.apply sealed
  (d.take tagLen, out, { L with forward := { stream := s, running := r } })

/-- Receiving a cell at the layer: decrypt it with the backward stream, then check recognition
with the backward running digest. The SENDME tag when the layer recognizes the cell, the
decrypted body and the new layer. -/
def decrypt (L : Layer) (b : List Nat) : Option (List Nat) × List Nat × Layer :=
  let (b1, s) := L.backward.stream.apply b
  let (o, r) := recognize L.backward.running b1
  (o.map (·.take tagLen), b1, { L with backward := { stream := s, running := r } })

/-- Origination from one end and reception at the other, whose backward state is the sender's
forward state: the receiver recognizes the cell, recovers the body the sender sealed and the
sender's tag, and ends in the sender's state. -/
theorem decrypt_originate (L L' : Layer) (b : List Nat) (hw : L.forward.running.Wide)
    (hb : 9 ≤ b.length) (hs : L'.backward = L.forward) :
    decrypt L' (originate L b).2.1 =
      (some (originate L b).1, (sealBody L.forward.running b).2.1,
        { L' with backward := (originate L b).2.2.forward }) := by
  have hr := recognize_sealBody L.forward.running b hw hb
  simp only [originate, decrypt, hs, apply_apply, hr, Option.map_some]

end AnonRpcTor.Spec.HsLayer
