import Ecc.Spec.Rfc6979
import Ecc.Spec.Secp256k1
import Keccak.Spec.Keccak256

/-!
# secp256k1 ECDSA as the EVM uses it

* EIP-2's low-s rule: a transaction signature with `s > n/2` is invalid (`n` secp256k1's order,
  `n/2` rounded down), so each signature has one valid form.
* Public-key recovery, SEC 1 v2.0 §4.1.6, with the recovery identifier the EVM carries: the
  parity of `R`'s y-coordinate, for `R`'s x-coordinate equal to `r` (SEC 1's `j = 0`).
* The `ecrecover` precompile at address `0x01` (Ethereum Yellow Paper Appendix E,
  `ECREC`), whose input is `h ∥ v ∥ r ∥ s` in 32-octet words and whose output is the signer's
  address left-padded to 32 octets, or nothing.
* The address of a public key: the last 20 octets of Keccak-256 of `x ∥ y` (Yellow Paper §7 and
  Appendix F, `A(p_r)`).
* Signing as Ethereum signers do: RFC 6979 with HMAC-SHA-256 on the 32-octet Keccak digest, then
  the low-s form with its recovery identifier.
-/

namespace Ecc.Spec.Evm

open Secp256k1
open Ecdsa (Signature bitsToInt invMod)

/-- secp256k1's curve. -/
abbrev C : Curve := Secp256k1.curve

/-- EIP-2's `secp256k1n / 2`, rounded down. -/
def halfN : Nat := n / 2

/-- EIP-2: a signature is in the low-s form when `s ≤ secp256k1n / 2`. -/
def isLowS (sig : Signature) : Bool := sig.s ≤ halfN

/-- The low-s form of `(r, s)` with recovery identifier `v`: `(r, n − s)` and `v xor 1` when
`s > n/2`. Negating `s` negates the recovered `R`, which flips its y-parity. -/
def normalizeS (sig : Signature) (v : Nat) : Signature × Nat :=
  if sig.s > halfN then (⟨sig.r, n - sig.s⟩, v ^^^ 1) else (sig, v)

/-- SEC 1 v2.0 §4.1.6 Public Key Recovery Operation for one candidate `R`, given the hash `H`
(32 octets), `(r, s)` and `yParity` (the EVM's recovery identifier):
* the inputs `r` and `s` must lie in `[1, n − 1]` (libsecp256k1's and k256's parsing; SEC 1
  §4.1.6 takes a signature `(r, s)` from §4.1.3, which has them there);
* 1.1–1.3. `x = r + jn` with `j = 0` (the EVM's identifier has no `j`), and `R` from `x` and the
  parity by §2.3.4 action 2.4.1; no square root means no key;
* 1.4. `nR = O` (always true for a cofactor of 1);
* 1.5. `e` from `H` (§4.1.3 step 5);
* 1.6.1. `Q = r⁻¹(sR − eG)`; the identity is not a public key (§3.2.1), so it is `none`. -/
def recoverPublicKey (H : Bytes) (sig : Signature) (yParity : Nat) : Option (Point C.F) :=
  if sig.r = 0 ∨ sig.r ≥ n ∨ sig.s = 0 ∨ sig.s ≥ n ∨ yParity > 1 then none
  else
    match C.decompress? (Fp.ofNat sig.r) yParity with
    | none => none
    | some R =>
      if C.smul n R ≠ .infinity then none
      else
        let e := bitsToInt n H
        let rInv := invMod n sig.r
        let sR := C.smul (rInv * sig.s % n) R
        let eG := C.smul (rInv * e % n) C.g
        match C.add sR (C.neg eG) with
        | .infinity => none
        | Q => some Q

/-- Keccak-256 on this package's octet strings. -/
def keccak256 (M : Bytes) : Bytes := (Keccak.Spec.Bytes.keccak256 ⟨M.toArray⟩).data.toList

/-- The address of a public key `Q = (x, y)`: Keccak-256 of the 64 octets `x ∥ y` (the
uncompressed SEC 1 encoding without its `04`), last 20 octets. `none` for the identity, which has
no address. -/
def address : Point C.F → Option Bytes
  | .infinity => none
  | .affine x y => some ((keccak256 (Fp.toOctets x ++ Fp.toOctets y)).drop 12)

/-- The `ecrecover` precompile (Yellow Paper Appendix E `ECREC`, as revm 43's `ec_recover_run`
applies it): the input is padded on the right with zeros to 128 octets (longer input is cut
there); `h` is octets 0–31, `v` octets 32–63, `r` 64–95, `s` 96–127. `v` must be the 32-octet
integer 27 or 28, giving the y-parity `v − 27`. On success the output is 12 zero octets and the
signer's address; on any failure it is empty. High `s` is accepted: EIP-2 restricts
transactions, not the precompile. -/
def ecrecover (input : Bytes) : Bytes :=
  let input := (input ++ List.replicate 128 0).take 128
  let h := input.take 32
  let v := octetsToInteger ((input.drop 32).take 32)
  let r := octetsToInteger ((input.drop 64).take 32)
  let s := octetsToInteger (input.drop 96)
  if v ≠ 27 ∧ v ≠ 28 then []
  else
    match recoverPublicKey h ⟨r, s⟩ (v - 27) with
    | none => []
    | some Q =>
      match address Q with
      | none => []
      | some a => List.replicate 12 0 ++ a

/-- The recovery identifier of a fresh signature: the parity of `R = [k]G`'s y-coordinate, and
`2` more when `x_R ≥ n` (SEC 1 §4.1.6's `j = 1`, probability about `2^−127`; the EVM cannot carry
it, and `recoverPublicKey` rejects it). -/
def recoveryId (k : Nat) : Nat :=
  match C.smul k C.g with
  | .infinity => 0
  | .affine x y => y.val % 2 + (if x.val ≥ n then 2 else 0)

/-- Ethereum's recoverable signing of a 32-octet digest `H` (a Keccak-256 hash): RFC 6979 with
`hmac` (HMAC-SHA-256 in every Ethereum signer, with `hlen = 32`) on `H`, FIPS 186-5 §6.4.1, then
the EIP-2 low-s form and its recovery identifier. A candidate `k` that gives `r = 0` or `s = 0`
continues RFC 6979's loop (§3.4), as `Ecdsa.signDeterministic` does. -/
def signRecoverable (hmac : Bytes → Bytes → Bytes) (hlen d : Nat) (H : Bytes) :
    Option (Signature × Nat) :=
  if d = 0 ∨ d ≥ n then none
  else
    Rfc6979.generate hmac hlen n d H fun k =>
      (Ecdsa.signDigestWith C d k H).map fun sig => normalizeS sig (recoveryId k)

/-- EIP-2 transaction-signature validity on a digest: low `s`, and the recovered key exists. -/
def recoverTransactionSigner (H : Bytes) (sig : Signature) (yParity : Nat) : Option Bytes :=
  if !isLowS sig then none
  else (recoverPublicKey H sig yParity).bind address

end Ecc.Spec.Evm
