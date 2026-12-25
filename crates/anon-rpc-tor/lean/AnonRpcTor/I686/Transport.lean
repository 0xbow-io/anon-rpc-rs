/-
`carry_over_tor_i686`: a theorem of the host's proofs, carried to the i686 extraction by
`TlsTarget.carryOver`.

The two extractions are the same definitions under the namespaces `anon_rpc_tor` and
`anon_rpc_tor.i686`, but for ecc-field's DIT guard, which i686 compiles as `no_dit` (`noDit`). Each
primitive is its crate's i686 extraction, and stands for the host's by its package's own theorems
for the target:

- sha1, sha2-hmac, keccak-kmac and x509-verify prove their functions equal to the host's, so their
  theorems are cast along those equations; sha2-hmac's SHA-256 instance is lawful by its own theorem
  for i686.
- rsa-verify, ecc-25519, ed25519 and x25519 carry their proofs over, so their target's theorems are
  found under the names their transports give them. ecc-25519's field is the 32-bit one (`radix25`),
  and so is the extraction's own `ecc_25519::field::FieldElement`.
- aes-gcm proves its block ciphers, counter mode and POLYVAL of the i686 build under the host's
  names (`AesGcm.CtrI686`, `AesGcm.Cgo.I686`). Those take no premise about the CPU, so the host's
  premise `cpuHasAes = true` carries over to `cpuHasAes = true` of `AnonRpcTor.I686.Lib.cpuHasAes`,
  which is `true`; `AnonRpcTor.I686.Lib` restates the host theorems whose premises the i686 ones
  drop.
-/
import TlsClient.Carry.Transport
import AnonRpcTor.I686.Funs
import Ecc25519.I686.Transport
import X25519.I686.Transport
import Ed25519.I686.Transport
import RsaVerify.Transport

open Lean Elab Command TlsTarget

namespace AnonRpcTor.I686.Transport

/-- Whether a module has a target's code or proofs, or is a transport. -/
def isTargetSpecific (m : Name) : Bool :=
  m.components.any fun c =>
    ["Android", "X86", "Wasm32", "Simd128", "Armv7", "I686",
      "Carry"].any (c.toString.startsWith ·)

/-- `n` with the namespace `h` in front replaced by `t`, if `n` is in `h`. -/
def swap (h t n : Name) : Option Name :=
  if h.isPrefixOf n && !t.isPrefixOf n then some (n.replacePrefix h t) else none

/-- The host theorems of aes-gcm whose premises the i686 ones drop, restated in
`AnonRpcTor.I686.Lib` with the host's premises. -/
def premised : List Name :=
  [`AesGcm.CtrHost.new128_spec, `AesGcm.CtrHost.new256_spec, `AesGcm.Cgo.Host.dec_new_spec,
    `AesGcm.Cgo.Host.polyval_new_spec]

/-- The items of aes-gcm that the extraction binds to the i686 build's (`check.sh`'s
`I686_EXTERNAL_TYPES` and `I686_EXTERNAL_FUNS` among aes-gcm's): the block ciphers,
counter mode and POLYVAL. The rest of aes-gcm that the host's proofs name, the AES rounds among
it, is the standard's model, not code tor calls. -/
def bound : List Name :=
  [`block.Aes128Enc, `block.Aes128Dec, `ctr.Ctr, `polyval.Uhf, `block.Aes128Dec.decrypt,
    `block.Aes128Dec.new, `block.Aes128Enc.encrypt, `block.Aes128Enc.new, `ctr.Ctr.apply,
    `ctr.Ctr.restart, `ctr.Ctr11.new, `ctr.Ctr15.new, `polyval.Uhf.hash_one,
    `polyval.Uhf.hash_padded, `polyval.Uhf.new]

/-- aes-gcm's theorems about the bound items, which it proves of the i686 build under the same
names (`AesGcm.CtrI686`, `AesGcm.Cgo.I686`). -/
def theorems : List Name :=
  [`CtrHost.CtrState, `CtrHost.apply_spec, `CtrHost.restart_spec, `Cgo.Host.EncKeyed,
    `Cgo.Host.enc_new_spec, `Cgo.Host.encrypt_spec, `Cgo.Host.DecKeyed, `Cgo.Host.decrypt_spec,
    `Cgo.Host.PolyvalKeyed, `Cgo.Host.hash_padded_spec, `Cgo.Host.hash_spec,
    `Cgo.Host.hash_one_spec]

/-- aes-gcm's i686 counterpart of a host constant of that crate, if it has one. -/
def aesGcm (n : Name) : Option Name :=
  if n == `aes_gcm.cpuHasAes then some `AnonRpcTor.I686.Lib.cpuHasAes
  else if premised.contains n then
    some (`AnonRpcTor.I686.Lib ++ n.replacePrefix `AesGcm .anonymous)
  else if bound.any (`aes_gcm ++ · == n) then some (n.replacePrefix `aes_gcm `aes_gcm.i686)
  else if theorems.any (`AesGcm ++ · == n) then
    some ((n.replacePrefix `AesGcm.CtrHost `AesGcm.CtrI686).replacePrefix `AesGcm.Cgo.Host
      `AesGcm.Cgo.I686)
  else none

/-- The other packages' constants that the target has its own of, by the package's module. -/
def targetOf (home n : Name) : Option Name :=
  let by_ (pkg : Name) (f : Name → Name) : Option Name :=
    if pkg.isPrefixOf home && !isTargetSpecific home then
      let m := f n
      if m == n then none else some m
    else none
  -- sha2-hmac's SHA-256 instance for i686 is lawful by its own theorem.
  if n == `Sha2Hmac.C256.lawful256 then some `sha2_hmac.i686.lawful_sha256
  else aesGcm n <|>
  (by_ `Sha1 fun n => (swap `sha1 `sha1.i686 n).getD n) <|>
  (by_ `Sha2Hmac fun n => (swap `sha2_hmac `sha2_hmac.i686 n).getD n) <|>
  (by_ `KeccakKmac fun n => (swap `keccak_kmac `keccak_kmac.i686 n).getD n) <|>
  (by_ `RsaVerify (RsaVerify.Transport.config `i686 `I686).counterpart) <|>
  (by_ `X509Verify fun n => (swap `x509_verify `x509_verify.i686 n).getD n) <|>
  (by_ `Ed25519 Ed25519.I686.Transport.config.counterpart) <|>
  (by_ `X25519 X25519.I686.Transport.config.counterpart) <|>
  (by_ `Ecc25519 Ecc25519.I686.Transport.config.counterpart)

/-- The extractions and the hand-written externals have counterparts by hand, so nothing is
carried over from them. -/
def config : Config where
  isHost m := (`AnonRpcTor).isPrefixOf m && !isTargetSpecific m
  isByHand m := [`AnonRpcTor.Types, `AnonRpcTor.Funs, `AnonRpcTor.TypesExternal,
    `AnonRpcTor.FunsExternal].contains m || (`AnonRpcTor.External).isPrefixOf m
  counterpart _ n :=
    if (`anon_rpc_tor).isPrefixOf n then noDit (n.replacePrefix `anon_rpc_tor `anon_rpc_tor.i686)
    else if (`AnonRpcTor).isPrefixOf n then n.replacePrefix `AnonRpcTor `AnonRpcTor.I686
    else n
  targetOf := targetOf
  elsewhere := [`ecc_25519.i686, `x25519.i686, `ed25519.i686, `rsa_verify.i686]
  isTarget := (`AnonRpcTor.I686).isPrefixOf
  namespaceOf m := if (`AnonRpcTor).isPrefixOf m then .anonymous else `anon_rpc_tor.i686

elab "carry_over_tor_i686 " theorems:ident+ : command =>
  liftTermElabM (carryOver config theorems)

end AnonRpcTor.I686.Transport
