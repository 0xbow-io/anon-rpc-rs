/-
`carry_over_tor_android`: a theorem of the host's proofs, carried to the Android aarch64 extraction
by `TlsTarget.carryOver`.

The two extractions are the same definitions under the namespaces `anon_rpc_tor` and
`anon_rpc_tor.android`: the crate has no `#[cfg]`, and Android's aarch64 build differs from the
host's only in aes-gcm, whose block ciphers and counter mode choose their engine at run time there.
So aes-gcm's names stand for that crate's Android extraction, and its host theorems for the
Android theorems of the same name (`AesGcm.CtrAndroid`, `AesGcm.Cgo.Android`), which the kernel
checks state the same of the Android code. Those need no CPU premise, so the host's premise
`cpuHasAes = true` carries over to `cpuHasAes = true` of `AnonRpcTor.Android.Lib.cpuHasAes`,
which is `true`; `AnonRpcTor.Android.Lib` restates the host theorems that take the premise.
-/
import TlsClient.Carry.Transport
import AnonRpcTor.Android.Funs

open Lean Elab Command TlsTarget

namespace AnonRpcTor.Android.Transport

/-- Whether a module has a target's code or proofs, or is a transport. -/
def isTargetSpecific (m : Name) : Bool :=
  m.components.any fun c =>
    ["Android", "X86", "Wasm32", "Armv7", "I686", "Carry"].any (c.toString.startsWith ·)

/-- The host theorems of aes-gcm that take `cpuHasAes = true`, restated for Android in
`AnonRpcTor.Android.Lib` with that premise over `Lib.cpuHasAes`. -/
def premised : List Name :=
  [`AesGcm.CtrHost.new128_spec, `AesGcm.CtrHost.new256_spec, `AesGcm.Cgo.Host.dec_new_spec]

/-- The items of aes-gcm that the extraction binds to the Android build's (`check.sh`'s
`Android_EXTERNAL_TYPES` and `Android_EXTERNAL_FUNS` among aes-gcm's): the block ciphers and
counter mode. The rest of aes-gcm that the host's proofs name, POLYVAL and the AES rounds among it,
is the host's code on Android too. -/
def bound : List Name :=
  [`block.Aes128Enc, `block.Aes128Dec, `ctr.Ctr, `block.Aes128Dec.decrypt, `block.Aes128Dec.new,
    `block.Aes128Enc.encrypt, `block.Aes128Enc.new, `ctr.Ctr.apply, `ctr.Ctr.restart,
    `ctr.Ctr11.new, `ctr.Ctr15.new]

/-- aes-gcm's theorems about the bound items, which it proves of the Android build under the same
names (`AesGcm.CtrAndroid`, `AesGcm.Cgo.Android`). -/
def theorems : List Name :=
  [`CtrHost.CtrState, `CtrHost.apply_spec, `CtrHost.restart_spec, `Cgo.Host.EncKeyed,
    `Cgo.Host.enc_new_spec, `Cgo.Host.encrypt_spec, `Cgo.Host.DecKeyed, `Cgo.Host.decrypt_spec]

/-- aes-gcm's Android counterpart of a host constant of that crate, if it has one. -/
def aesGcm (n : Name) : Option Name :=
  if n == `aes_gcm.cpuHasAes then some `AnonRpcTor.Android.Lib.cpuHasAes
  else if premised.contains n then some (`AnonRpcTor.Android.Lib ++ n.replacePrefix `AesGcm .anonymous)
  else if bound.any (`aes_gcm ++ · == n) then some (n.replacePrefix `aes_gcm `aes_gcm.android)
  else if theorems.any (`AesGcm ++ · == n) then
    some ((n.replacePrefix `AesGcm.CtrHost `AesGcm.CtrAndroid).replacePrefix `AesGcm.Cgo.Host
      `AesGcm.Cgo.Android)
  else none

/-- The extractions and the hand-written externals have counterparts by hand, so nothing is
carried over from them. -/
def config : Config where
  isHost m := (`AnonRpcTor).isPrefixOf m && !isTargetSpecific m
  isByHand m := [`AnonRpcTor.Types, `AnonRpcTor.Funs, `AnonRpcTor.TypesExternal,
    `AnonRpcTor.FunsExternal].contains m || (`AnonRpcTor.External).isPrefixOf m
  counterpart _ n :=
    if (`anon_rpc_tor).isPrefixOf n then n.replacePrefix `anon_rpc_tor `anon_rpc_tor.android
    else if (`AnonRpcTor).isPrefixOf n then n.replacePrefix `AnonRpcTor `AnonRpcTor.Android
    else n
  targetOf _ := aesGcm
  isTarget := (`AnonRpcTor.Android).isPrefixOf
  namespaceOf m := if (`AnonRpcTor).isPrefixOf m then .anonymous else `anon_rpc_tor.android

elab "carry_over_tor_android " theorems:ident+ : command =>
  liftTermElabM (carryOver config theorems)

end AnonRpcTor.Android.Transport
