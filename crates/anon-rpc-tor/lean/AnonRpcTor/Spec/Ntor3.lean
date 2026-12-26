/-
The ntor v3 handshake, client side, written from tor-spec "The ntor-v3 handshake"
(`tor-spec/create-created-cells.md#ntor-v3`, tor-spec section 5.1.4.3; torspec proposal 332).

- `PROTOID` is `"ntor3-curve25519-sha3_256-1"`; `t_msgkdf`, `t_msgmac`, `t_key_seed`, `t_verify`,
  `t_final` and `t_auth` append `":kdf_phase1"`, `":msg_mac"`, `":key_seed"`, `":verify"`,
  `":kdf_final"` and `":auth_final"`.
- `ENCAP(s) = htonll(len(s)) | s`, `H(s, t) = SHA3_256(ENCAP(t) | s)`,
  `MAC(k, msg, t) = H(ENCAP(k) | msg, t)` and `KDF(s, t) = SHAKE_256(ENCAP(t) | s)`.
- The client sends `ID | B | X | ENCRYPTED_MSG | MAC`, where
  `phase1 = KDF(Bx | ID | X | B | PROTOID | ENCAP(VER), t_msgkdf)` gives `ENC_K1` (32 octets)
  and `MAC_K1` (32), and `MAC = MAC(MAC_K1, ID | B | X | ENCRYPTED_MSG, t_msgmac)`.
- The relay answers `Y | AUTH | ENCRYPTED_MSG`. With
  `secret_input = Yx | Bx | ID | B | X | Y | PROTOID | ENCAP(VER)`,
  `NTOR_KEY_SEED = H(secret_input, t_key_seed)`, `verify = H(secret_input, t_verify)` and
  `auth_input = verify | ID | B | Y | X | MAC | ENCAP(ENCRYPTED_MSG) | PROTOID | "Server"`, the
  client accepts only when `AUTH = H(auth_input, t_auth)`.
- `KDF(NTOR_KEY_SEED, t_final)` is read as `ENC_K2` (32 octets) and then the circuit's key
  material.
-/
import AnonRpcTor.Spec.HsNtor

namespace AnonRpcTor.Spec.Ntor3

open AnonRpcTor.Spec
open AnonRpcTor.Spec.HsNtor (sha3 shake htonll EXP SERVER)

/-- An octet string. -/
abbrev Octets := List UInt8

def ENCAP (s : Octets) : Octets := htonll s.length ++ s
def H (s t : Octets) : Octets := sha3 (ENCAP t ++ s)
def MAC (k msg t : Octets) : Octets := H (ENCAP k ++ msg) t
def KDF (s t : Octets) (n : Nat) : Octets := shake (ENCAP t ++ s) n

def PROTOID : Octets := ofHex "6e746f72332d637572766532353531392d736861335f3235362d31"
def t_msgkdf : Octets := PROTOID ++ ofHex "3a6b64665f706861736531"
def t_msgmac : Octets := PROTOID ++ ofHex "3a6d73675f6d6163"
def t_key_seed : Octets := PROTOID ++ ofHex "3a6b65795f73656564"
def t_verify : Octets := PROTOID ++ ofHex "3a766572696679"
def t_final : Octets := PROTOID ++ ofHex "3a6b64665f66696e616c"
def t_auth : Octets := PROTOID ++ ofHex "3a617574685f66696e616c"

/-- `secret_input = Yx | Bx | ID | B | X | Y | PROTOID | ENCAP(VER)`. -/
def secretInput (Yx Bx ID B X Y VER : Octets) : Octets :=
  Yx ++ Bx ++ ID ++ B ++ X ++ Y ++ PROTOID ++ ENCAP VER

/-- `auth_input = verify | ID | B | Y | X | MAC | ENCAP(ENCRYPTED_MSG) | PROTOID | "Server"`. -/
def authInput (verify ID B Y X mac enc : Octets) : Octets :=
  verify ++ ID ++ B ++ Y ++ X ++ mac ++ ENCAP enc ++ PROTOID ++ SERVER

/-- The phase-one keys: `ENC_K1` and `MAC_K1`. -/
def phase1 (Bx ID X B VER : Octets) : Octets × Octets :=
  let k := KDF (Bx ++ ID ++ X ++ B ++ PROTOID ++ ENCAP VER) t_msgkdf 64
  (k.take 32, k.drop 32)

/-! Proposal 332's vector (`tests/vectors/handshake.txt`). -/
def vx : Octets := ofHex "b825a3719147bcbe5fb1d0b0fcb9c09e51948048e2e3283d2ab7b45b5ef38b49"
def vID : Octets := ofHex "9fad2af287ef942632833d21f946c6260c33fae6172b60006e86e4a6911753a2"
def vb : Octets := ofHex "4051daa5921cfa2a1c27b08451324919538e79e788a81b38cbed097a5dff454a"
def vVER : Octets := ofHex "78797a7a79"
def vClient : Octets := ofHex "9fad2af287ef942632833d21f946c6260c33fae6172b60006e86e4a6911753a2f8307a2bc1870b00b828bb74dbb8fd88e632a6375ab3bcd1ae706aaa8b6cdd1d252fe9ae91264c91d4ecb8501f79d0387e34ad8ca0f7c995184f7d11d5da4f463bebd9151fd3b47c180abc9e044d53565f04d82bbb3bebed3d06cea65db8be9c72b68cd461942088502f67"
def vServer : Octets := ofHex "4bf4814326fdab45ad5184f5518bd7fae25dc59374062698201a50a22954246d2fc5f8773ca824542bc6cf6f57c7c29bbf4e5476461ab130c5b18ab0a91276651202c3e1e87c0d32054c"
def vKeys : Octets := ofHex "9c19b631fd94ed86a817e01f6c80b0743a43f5faebd39cfaa8b00fa8bcc65c3bfeaa403d91acbd68a821bf6ee8504602b094a254392a07737d5662768c7a9fb1b2814bb34780eaee6e867c773e28c212ead563e98a1cd5d5b4576f5ee61c59bde025ff2851bb19b721421694f263818e3531e43a9e4e3e2c661e2ad547d8984caa28ebecd3e4525452299be26b9185a20a90ce1eac20a91f2832d731b54502b09749b5a2a2949292f8cfcbeffb790c7790ed935a9d251e7e336148ea83b063a5618fcff674a44581585fd22077ca0e52c59a24347a38d1a1ceebddbf238541f226b8f88d0fb9c07a1bcd2ea764bbbb5dacdaf5312a14c0b9e4f06309b0333b4a"

def vB : Octets := Ecc.Spec.X25519.x25519Base vb
def vX : Octets := (vClient.drop 64).take 32
def vY : Octets := vServer.take 32
def vAuth : Octets := (vServer.drop 32).take 32
def vMac : Octets := vClient.drop (vClient.length - 32)
def vBx : Octets := EXP vB vx
def vYx : Octets := EXP vY vx
def vSecret : Octets := secretInput vYx vBx vID vB vX vY vVER

#guard vClient.take 32 == vID
#guard (vClient.drop 32).take 32 == vB
#guard vX == Ecc.Spec.X25519.x25519Base vx
#guard MAC (phase1 vBx vID vX vB vVER).2 ((vClient.take (vClient.length - 32))) t_msgmac == vMac
#guard H (authInput (H vSecret t_verify) vID vB vY vX vMac (vServer.drop 64)) t_auth == vAuth
#guard (KDF (H vSecret t_key_seed) t_final (32 + vKeys.length)).drop 32 == vKeys

end AnonRpcTor.Spec.Ntor3
