import Ecc.CurvesVectors.Harness
import Lean.Data.Json

/-!
# EVM vectors: recovery, `ecrecover`, addresses and recoverable signing

* `alloy-primitives` 1.7.3 `src/signature/sig.rs`: `can_recover_tx_sender_not_normalized` (a
  high-s signature on a prehash) and `recover_web3_signature` (web3.js's documented example, an
  EIP-191 personal message).
* `k256` 0.13.4 `src/ecdsa.rs`: `RECOVERY_TEST_VECTORS` (SHA-256 digests, recovery identifiers 0
  and 1) and `ethereum_end_to_end_example` (RFC 6979 with HMAC-SHA-256 on a Keccak-256 digest).
* `vectors/evm/evm-transactions.json`: the SDK's own legacy and EIP-1559 transactions signed by
  `alloy-signer-local` (copied from `fixtures/vectors/primitives/evm-transactions.json`).
* `ecrecover`'s failure cases from revm 43.0.3 `ec_recover_run`.
-/

namespace CurvesVectors

open Ecc.Spec

/-! ## RLP (Yellow Paper Appendix B), enough to read a signed transaction's fields -/

/-- One RLP item at the front of `b`: its payload (a string's octets or a list's encoded items)
and the octets after it. -/
def rlpItem? (b : Bytes) : Option (Bytes × Bytes) :=
  match b with
  | [] => none
  | t :: rest =>
    let t := t.toNat
    let take (len : Nat) (r : Bytes) : Option (Bytes × Bytes) :=
      if r.length < len then none else some (r.take len, r.drop len)
    let long (lenLen : Nat) : Option (Bytes × Bytes) :=
      if rest.length < lenLen then none
      else take (octetsToInteger (rest.take lenLen)) (rest.drop lenLen)
    if t < 0x80 then some ([UInt8.ofNat t], rest)
    else if t ≤ 0xb7 then take (t - 0x80) rest
    else if t ≤ 0xbf then long (t - 0xb7)
    else if t ≤ 0xf7 then take (t - 0xc0) rest
    else long (t - 0xf7)

/-- The items of a list's payload. Each item takes at least one octet, so the payload's length
bounds the count. -/
def rlpItems? (payload : Bytes) : Option (List Bytes) := Id.run do
  let mut rest := payload
  let mut items : Array Bytes := #[]
  for _ in [0:payload.length] do
    if rest.isEmpty then break
    match rlpItem? rest with
    | none => return none
    | some (item, r) => items := items.push item; rest := r
  return if rest.isEmpty then some items.toList else none

/-- The last three fields of a signed transaction (`v` or `yParity`, `r`, `s`) as integers:
the legacy form is an RLP list, the EIP-1559 form is `0x02` and an RLP list (EIP-2718). -/
def txSignature? (raw : Bytes) : Option (Nat × Nat × Nat) := do
  let body := if raw.headD 0 = 0x02 then raw.drop 1 else raw
  let (payload, after) ← rlpItem? body
  guard after.isEmpty
  let items ← rlpItems? payload
  match items.reverse with
  | s :: r :: v :: _ => pure (octetsToInteger v, octetsToInteger r, octetsToInteger s)
  | _ => none

/-- `0x`-prefixed hex. -/
def hex0x (s : String) : Bytes := hex (s.drop 2).toString

/-- The 32-octet word of `x`. -/
def word (x : Nat) : Bytes := integerToOctets x 32

/-- The address of a private key. -/
def addressOf (d : Nat) : Option Bytes := Evm.address (Secp256k1.curve.publicKey d)

/-- `evm-transactions.json`, three checks per transaction: the key's address, the signer
recovered from the signing hash (EIP-155's `v = 2 chainId + 35 + parity` for the legacy form,
`yParity` for EIP-1559), and the signature from `Evm.signRecoverable` with `hmac`
(HMAC-SHA-256). -/
def evmTransactions (hmac : Bytes → Bytes → Bytes) (text : String) : M Unit := do
  match Lean.Json.parse text with
  | .error e => check false s!"JSON: {e}"
  | .ok j =>
    for t in (j.getObjValD "vectors").getArr?.toOption.getD #[] do
      let str (k : String) : String := (t.getObjValAs? String k).toOption.getD "?"
      let name := str "name"
      let d := octetsToInteger (hex0x (str "secret"))
      let H := hex0x (str "signingHash")
      let addr := hex0x (str "address")
      check (addressOf d == some addr) s!"{name}: address of the key"
      match txSignature? (hex0x (str "raw")) with
      | none => check false s!"{name}: raw transaction"; check false s!"{name}: raw transaction"
      | some (v, r, s) =>
        let legacy := (t.getObjValD "fee").getObjValD "kind" == "legacy"
        let chainId := (str "chainId").toNat!
        let parity := if legacy then v - (2 * chainId + 35) else v
        check (Evm.recoverTransactionSigner H ⟨r, s⟩ parity == some addr) s!"{name}: recovered signer"
        check (Evm.signRecoverable hmac 32 d H == some (⟨r, s⟩, parity)) s!"{name}: RFC 6979 signature"

/-- The alloy, k256 and revm cases; `sha256` and `hmac` are SHA-256 and HMAC-SHA-256. 15 checks. -/
def evmRecovery (sha256 : Bytes → Bytes) (hmac : Bytes → Bytes → Bytes) : M Unit := do
  -- alloy-primitives `can_recover_tx_sender_not_normalized`: v = 0x1b, a high s.
  let h₁ := hex "5eb4f5a33c621f32a8622d5f943b6b102994dfe4e5aebbefe69bb1b2aa0fc93e"
  let r₁ := hexNat? "48b55bfa915ac795c431978d8a6a992b628d557da5ff759b307d495a36649353" |>.getD 0
  let s₁ := hexNat? "efffd310ac743f371de3b9f7f9cb56c0b28ad43601b4ab949f53faa07bd2c804" |>.getD 0
  let a₁ := hex "0f65fe9276bc9a24ae7083ae28e2660ef72df99e"
  check (Evm.ecrecover (h₁ ++ word 27 ++ word r₁ ++ word s₁) == List.replicate 12 0 ++ a₁)
    "alloy not-normalized: ecrecover"
  check (!Evm.isLowS ⟨r₁, s₁⟩ ∧ Evm.recoverTransactionSigner h₁ ⟨r₁, s₁⟩ 0 == none)
    "alloy not-normalized: EIP-2 rejects the high s"
  let (low, v) := Evm.normalizeS ⟨r₁, s₁⟩ 0
  check (Evm.recoverTransactionSigner h₁ low v == some a₁) "alloy not-normalized: low-s form recovers"
  -- alloy-primitives `recover_web3_signature`: EIP-191 "Some data", v = 0x1c.
  let h₂ := Evm.keccak256 (ascii "\x19Ethereum Signed Message:\n9Some data")
  let r₂ := hexNat? "b91467e570a6466aa9e9876cbcd013baba02900b8979d43fe208a4a4f339f5fd" |>.getD 0
  let s₂ := hexNat? "6007e74cd82e037b800186422fc2da167c747ef045e5d18a5f5d4300f8e1a029" |>.getD 0
  let a₂ := hex "2c7536e3605d9c16a7a3d7b1898e529396a65c23"
  check (Evm.ecrecover (h₂ ++ word 28 ++ word r₂ ++ word s₂) == List.replicate 12 0 ++ a₂)
    "web3 personal message: ecrecover"
  -- k256 RECOVERY_TEST_VECTORS: SHA-256("example message"), compressed SEC 1 keys.
  let m := sha256 (ascii "example message")
  let recovery := [
    ("021a7a569e91dbf60581509c7fc946d1003b60c7dee85299538db6353538d59574",
     "ce53abb3721bafc561408ce8ff99c909f7f0b18a2f788649d6470162ab1aa032",
     "3971edc523a6d6453f3fb6128d318d9db1a5ff3386feb1047d9816e780039d52", 0),
    ("036d6caac248af96f6afa7f904f550253a0f3ef3f5aa2fe6838a95b216691468e2",
     "46c05b6368a44b8810d79859441d819b8e7cdc8bfd371e35c53196f4bcacdb51",
     "35c7facce2a97b95eacba8a586d87b7958aaf8368ab29cee481f76e871dbd9cb", 1)]
  for (pk, r, s, v) in recovery do
    let Q := Evm.recoverPublicKey m ⟨(hexNat? r).getD 0, (hexNat? s).getD 0⟩ v
    check ((Q.map (Secp256k1.curve.encodePoint true)) == some (hex pk)) s!"k256 recovery id {v}"
  -- k256 `ethereum_end_to_end_example`.
  let d := (hexNat? "4c0883a69102937d6231471b5dbb6204fe5129617082792ae468d01a3f362318").getD 0
  let H := Evm.keccak256 (hex "e9808504e3b29200831e848094f0109fc8df283027b6285cc889f5aa624eac1f55843b9aca0080018080")
  let sig : Ecdsa.Signature := ⟨(hexNat? "c9cf86333bcb065d140032ecaab5d9281bde80f21b9687b3e94161de42d51895").getD 0,
    (hexNat? "727a108a0b8d101465414033c3f705a9c7b826e596766046ee1183dbc8aeaa68").getD 0⟩
  check (Evm.signRecoverable hmac 32 d H == some (sig, 0)) "k256 Ethereum example: signature and recovery id"
  check (Evm.recoverPublicKey H sig 0 == some (Secp256k1.curve.publicKey d)) "k256 Ethereum example: recovery"
  check (Ecdsa.verifyDigest Secp256k1.curve (Secp256k1.curve.publicKey d) H sig) "k256 Ethereum example: verifies"
  -- revm `ec_recover_run`: v must be the word 27 or 28, and r, s in [1, n − 1].
  let good := h₂ ++ word 28 ++ word r₂ ++ word s₂
  check (Evm.ecrecover (h₂ ++ word 29 ++ word r₂ ++ word s₂) == []) "ecrecover: v = 29"
  check (Evm.ecrecover (h₂ ++ word (28 + 2 ^ 8) ++ word r₂ ++ word s₂) == []) "ecrecover: v word not 28"
  check (Evm.ecrecover (h₂ ++ word 28 ++ word 0 ++ word s₂) == []) "ecrecover: r = 0"
  check (Evm.ecrecover (h₂ ++ word 28 ++ word r₂ ++ word Secp256k1.n) == []) "ecrecover: s = n"
  check (Evm.ecrecover [] == []) "ecrecover: empty input"
  check (Evm.ecrecover (good ++ [0xff, 0xff]) == List.replicate 12 0 ++ a₂) "ecrecover: input past 128 octets is ignored"

end CurvesVectors
