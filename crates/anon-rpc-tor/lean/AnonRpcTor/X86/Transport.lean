/-
`carry_over_tor_x86`: a theorem of the host's proofs, carried to the x86_64 extraction by
`TlsTarget.carryOver`.

The two extractions are the same definitions under the namespaces `anon_rpc_tor` and
`anon_rpc_tor.x86`, but for ecc-field's DIT guard, which x86_64 compiles as `no_dit` (`noDit`).
Each primitive is its crate's x86_64 extraction, and stands for the host's by its package's own
theorems for the target:

- sha1, sha2-hmac, keccak-kmac, rsa-verify and x509-verify prove their functions equal to the
  host's, so their theorems are cast along those equations; sha2-hmac's SHA-256 instance is lawful
  by its own theorem for x86_64.
- ecc-25519, ed25519 and x25519 carry their proofs over, so their target's theorems are found
  under the names their transports give them.
- aes-gcm proves its block ciphers, counter mode and POLYVAL of the x86_64 build under the host's
  names (`AesGcm.CtrX86`, `AesGcm.Cgo.X86`). Those take no premise about the CPU, so the host's
  premise `cpuHasAes = true` carries over to `cpuHasAes = true` of `AnonRpcTor.X86.Lib.cpuHasAes`,
  which is `true`; `AnonRpcTor.X86.Lib` restates the host theorems whose premises the x86_64 ones
  drop.
-/
import TlsClient.Carry.Transport
import AnonRpcTor.X86.Funs
import Ecc25519.X86.Transport
import X25519.X86.Transport
import Ed25519.X86.Transport

open Lean Elab Command TlsTarget

namespace AnonRpcTor.X86.Transport

/-- Whether a module has a target's code or proofs, or is a transport. -/
def isTargetSpecific (m : Name) : Bool :=
  m.components.any fun c =>
    ["Android", "X86", "Wasm32", "Simd128", "Armv7", "I686", "Carry"].any (c.toString.startsWith ·)

/-- `n` with the namespace `h` in front replaced by `t`, if `n` is in `h`. -/
def swap (h t n : Name) : Option Name :=
  if h.isPrefixOf n && !t.isPrefixOf n then some (n.replacePrefix h t) else none

/-- The host theorems of aes-gcm whose premises the x86_64 ones drop, restated in
`AnonRpcTor.X86.Lib` with the host's premises. -/
def premised : List Name :=
  [`AesGcm.CtrHost.new128_spec, `AesGcm.CtrHost.new256_spec, `AesGcm.Cgo.Host.dec_new_spec,
    `AesGcm.Cgo.Host.polyval_new_spec]

/-- The items of aes-gcm that the extraction binds to the x86_64 build's (`check.sh`'s
`X86_EXTERNAL_TYPES` and `X86_EXTERNAL_FUNS` among aes-gcm's): the block ciphers,
counter mode and POLYVAL. The rest of aes-gcm that the host's proofs name, the AES rounds among
it, is the standard's model, not code tor calls. -/
def bound : List Name :=
  [`block.Aes128Enc, `block.Aes128Dec, `ctr.Ctr, `polyval.Uhf, `block.Aes128Dec.decrypt,
    `block.Aes128Dec.new, `block.Aes128Enc.encrypt, `block.Aes128Enc.new, `ctr.Ctr.apply,
    `ctr.Ctr.restart, `ctr.Ctr11.new, `ctr.Ctr15.new, `polyval.Uhf.hash_one,
    `polyval.Uhf.hash_padded, `polyval.Uhf.new]

/-- aes-gcm's theorems about the bound items, which it proves of the x86_64 build under the same
names (`AesGcm.CtrX86`, `AesGcm.Cgo.X86`). -/
def theorems : List Name :=
  [`CtrHost.CtrState, `CtrHost.apply_spec, `CtrHost.restart_spec, `Cgo.Host.EncKeyed,
    `Cgo.Host.enc_new_spec, `Cgo.Host.encrypt_spec, `Cgo.Host.DecKeyed, `Cgo.Host.decrypt_spec,
    `Cgo.Host.PolyvalKeyed, `Cgo.Host.hash_padded_spec, `Cgo.Host.hash_spec,
    `Cgo.Host.hash_one_spec]

/-- aes-gcm's x86_64 counterpart of a host constant of that crate, if it has one. -/
def aesGcm (n : Name) : Option Name :=
  if n == `aes_gcm.cpuHasAes then some `AnonRpcTor.X86.Lib.cpuHasAes
  else if premised.contains n then
    some (`AnonRpcTor.X86.Lib ++ n.replacePrefix `AesGcm .anonymous)
  else if bound.any (`aes_gcm ++ · == n) then some (n.replacePrefix `aes_gcm `aes_gcm.x86)
  else if theorems.any (`AesGcm ++ · == n) then
    some ((n.replacePrefix `AesGcm.CtrHost `AesGcm.CtrX86).replacePrefix `AesGcm.Cgo.Host
      `AesGcm.Cgo.X86)
  else none

/-- The other packages' constants that the target has its own of, by the package's module. -/
def targetOf (home n : Name) : Option Name :=
  let by_ (pkg : Name) (f : Name → Name) : Option Name :=
    if pkg.isPrefixOf home && !isTargetSpecific home then
      let m := f n
      if m == n then none else some m
    else none
  -- sha2-hmac's SHA-256 instance for x86_64 is lawful by its own theorem.
  if n == `Sha2Hmac.C256.lawful256 then some `sha2_hmac.x86.lawful_sha256
  else aesGcm n <|>
  (by_ `Sha1 fun n => (swap `sha1 `sha1.x86 n).getD n) <|>
  (by_ `Sha2Hmac fun n => (swap `sha2_hmac `sha2_hmac.x86 n).getD n) <|>
  (by_ `KeccakKmac fun n => (swap `keccak_kmac `keccak_kmac.x86 n).getD n) <|>
  (by_ `RsaVerify fun n => (swap `rsa_verify `rsa_verify.x86 n).getD n) <|>
  (by_ `X509Verify fun n => (swap `x509_verify `x509_verify.x86 n).getD n) <|>
  (by_ `Ed25519 Ed25519.X86.Transport.config.counterpart) <|>
  (by_ `X25519 X25519.X86.Transport.config.counterpart) <|>
  (by_ `Ecc25519 Ecc25519.X86.Transport.config.counterpart)

/-- The extractions and the hand-written externals have counterparts by hand, so nothing is
carried over from them. -/
def config : Config where
  isHost m := (`AnonRpcTor).isPrefixOf m && !isTargetSpecific m
  isByHand m := [`AnonRpcTor.Types, `AnonRpcTor.Funs, `AnonRpcTor.TypesExternal,
    `AnonRpcTor.FunsExternal].contains m || (`AnonRpcTor.External).isPrefixOf m
  counterpart _ n :=
    if (`anon_rpc_tor).isPrefixOf n then noDit (n.replacePrefix `anon_rpc_tor `anon_rpc_tor.x86)
    else if (`AnonRpcTor).isPrefixOf n then n.replacePrefix `AnonRpcTor `AnonRpcTor.X86
    else n
  targetOf := targetOf
  elsewhere := [`ecc_25519.x86, `x25519.x86, `ed25519.x86]
  isTarget := (`AnonRpcTor.X86).isPrefixOf
  namespaceOf m := if (`AnonRpcTor).isPrefixOf m then .anonymous else `anon_rpc_tor.x86

elab "carry_over_tor_x86 " theorems:ident+ : command =>
  liftTermElabM (carryOver config theorems)

end AnonRpcTor.X86.Transport
