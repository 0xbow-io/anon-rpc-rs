/-
The axiom audit. `#audit_axioms` walks every declaration of every `AesGcm` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import AesGcm.Funs
import AesGcm.Proofs.GhashPortable
import AesGcm.Proofs.Gf128Reduce
import AesGcm.Proofs.ClmulSoft
import AesGcm.Proofs.BitslicedEncrypt
import AesGcm.Proofs.AesKey
import AesGcm.Proofs.Armv8Encrypt
import AesGcm.Proofs.Armv8Key
import AesGcm.Proofs.Armv8Ctr
import AesGcm.Proofs.Armv8CtrRun
import AesGcm.Proofs.PmullHash
import AesGcm.Proofs.GcmCtrLoop
import AesGcm.Proofs.Dispatch
import AesGcm.Proofs.GcmTag
import AesGcm.Proofs.GcmAead
import AesGcm.Proofs.Gf128Twist
import AesGcm.Proofs.PmullFused
import AesGcm.Proofs.Armv8Gcm
import AesGcm.Proofs.GcmFused
import AesGcm.Proofs.X86Aes
import AesGcm.Proofs.X86Ghash
import AesGcm.Proofs.X86Gcm
import AesGcm.Proofs.Wasm32Gcm
import AesGcm.Proofs.Armv7Gcm
import AesGcm.Proofs.I686Gcm
import AesGcm.Proofs.CtrHost
import AesGcm.Proofs.CtrEncrypt
import AesGcm.Proofs.CtrX86
import AesGcm.Proofs.CtrWasm32
import AesGcm.Proofs.CtrArmv7
import AesGcm.Proofs.CtrI686
import AesGcm.Proofs.CgoHost
import AesGcm.Proofs.CgoDecHost
import AesGcm.Proofs.CgoX86
import AesGcm.Proofs.CgoDecX86
import AesGcm.Proofs.CgoWasm32
import AesGcm.Proofs.CgoDecWasm32
import AesGcm.Proofs.CgoArmv7
import AesGcm.Proofs.CgoDecArmv7
import AesGcm.Proofs.CgoI686
import AesGcm.Proofs.CgoDecI686
import AesGcm.Proofs.CtrAndroid
import AesGcm.Proofs.CgoAndroid
import AesGcm.Proofs.SivBlock
import AesGcm.Proofs.SivCtr
import AesGcm.Proofs.SivArmv8
import AesGcm.Proofs.SivHash
import AesGcm.Proofs.SivX86
import AesGcm.Proofs.SivWasm32
import AesGcm.Proofs.SivArmv7
import AesGcm.Proofs.SivI686
import AesGcm.Proofs.SivAndroid

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`AesGcm).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no AesGcm declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms AesGcm.GhashPortable.portable_hash_spec
#print axioms AesGcm.Gf128.reduce_mul
#print axioms AesGcm.ClmulSoft.clmul_pmull_spec
#print axioms AesGcm.Bitsliced.encrypt_spec
#print axioms AesGcm.AesKey.key_expansion_spec
#print axioms AesGcm.AesKey.new_portable_spec
#print axioms AesGcm.AesKey.encrypt4_portable_spec
#print axioms AesGcm.AesKey.encrypt1_portable_spec
#print axioms AesGcm.Armv8.encrypt4_spec
#print axioms AesGcm.Armv8.expand128_spec
#print axioms AesGcm.Armv8.expand256_spec
#print axioms AesGcm.Armv8.gctr_spec
#print axioms AesGcm.Armv8.ctr_run_spec
#print axioms AesGcm.Pmull.powers_spec
#print axioms AesGcm.Pmull.hash_spec
#print axioms AesGcm.GcmCtrLoop.ctr_spec
#print axioms AesGcm.Dispatch.gctr_spec
#print axioms AesGcm.Dispatch.hash_spec
#print axioms AesGcm.GcmTag.tag_spec
#print axioms AesGcm.GcmAead.new_spec
#print axioms AesGcm.GcmAead.new_portable_spec
#print axioms AesGcm.GcmAead.aes128_seal_spec
#print axioms AesGcm.GcmAead.aes128_open_spec
#print axioms AesGcm.GcmAead.aes256_seal_spec
#print axioms AesGcm.GcmAead.aes256_open_spec
#print axioms AesGcm.GcmAead.aes128_seal
#print axioms AesGcm.GcmAead.aes128_open
#print axioms AesGcm.GcmAead.aes256_seal
#print axioms AesGcm.GcmAead.aes256_open
#print axioms AesGcm.X86.encrypt4_spec
#print axioms AesGcm.X86.aes_new_spec
#print axioms AesGcm.X86.pclmul128_toNat
#print axioms AesGcm.X86.clmul_pclmul_spec
#print axioms AesGcm.X86.hash_spec
#print axioms AesGcm.X86.gctr_spec
#print axioms AesGcm.X86.tag_spec
#print axioms AesGcm.X86.seal_spec
#print axioms AesGcm.X86.open_spec
#print axioms AesGcm.X86.aes128_seal
#print axioms AesGcm.X86.aes128_open
#print axioms AesGcm.X86.aes256_seal
#print axioms AesGcm.X86.aes256_open
#print axioms AesGcm.GcmAead.aes128_seal_vec
#print axioms AesGcm.GcmAead.aes128_open_vec
#print axioms AesGcm.GcmAead.aes128_is_accelerated
#print axioms AesGcm.GcmAead.aes256_seal_vec
#print axioms AesGcm.GcmAead.aes256_open_vec
#print axioms AesGcm.GcmAead.aes256_is_accelerated
#print axioms AesGcm.X86.aes128_seal_vec
#print axioms AesGcm.X86.aes128_open_vec
#print axioms AesGcm.X86.aes128_is_accelerated
#print axioms AesGcm.X86.aes256_seal_vec
#print axioms AesGcm.X86.aes256_open_vec
#print axioms AesGcm.X86.aes256_is_accelerated
#print axioms AesGcm.Wasm32Gcm.aes128_seal
#print axioms AesGcm.Wasm32Gcm.aes128_open
#print axioms AesGcm.Wasm32Gcm.aes256_seal
#print axioms AesGcm.Wasm32Gcm.aes256_open
#print axioms AesGcm.Wasm32Gcm.aes128_seal_vec
#print axioms AesGcm.Wasm32Gcm.aes128_open_vec
#print axioms AesGcm.Wasm32Gcm.aes128_is_accelerated
#print axioms AesGcm.Wasm32Gcm.aes256_seal_vec
#print axioms AesGcm.Wasm32Gcm.aes256_open_vec
#print axioms AesGcm.Wasm32Gcm.aes256_is_accelerated
#print axioms AesGcm.Armv7Gcm.aes128_seal
#print axioms AesGcm.Armv7Gcm.aes128_open
#print axioms AesGcm.Armv7Gcm.aes256_seal
#print axioms AesGcm.Armv7Gcm.aes256_open
#print axioms AesGcm.Armv7Gcm.aes128_seal_vec
#print axioms AesGcm.Armv7Gcm.aes128_open_vec
#print axioms AesGcm.Armv7Gcm.aes128_is_accelerated
#print axioms AesGcm.Armv7Gcm.aes256_seal_vec
#print axioms AesGcm.Armv7Gcm.aes256_open_vec
#print axioms AesGcm.Armv7Gcm.aes256_is_accelerated
#print axioms AesGcm.I686Gcm.aes128_seal
#print axioms AesGcm.I686Gcm.aes128_open
#print axioms AesGcm.I686Gcm.aes256_seal
#print axioms AesGcm.I686Gcm.aes256_open
#print axioms AesGcm.I686Gcm.aes128_seal_vec
#print axioms AesGcm.I686Gcm.aes128_open_vec
#print axioms AesGcm.I686Gcm.aes128_is_accelerated
#print axioms AesGcm.I686Gcm.aes256_seal_vec
#print axioms AesGcm.I686Gcm.aes256_open_vec
#print axioms AesGcm.I686Gcm.aes256_is_accelerated
#print axioms AesGcm.CtrXor.xor_spec
#print axioms AesGcm.CtrArmv8.apply_armv8_spec
#print axioms AesGcm.CtrHost.new128_spec
#print axioms AesGcm.CtrHost.new256_spec
#print axioms AesGcm.CtrHost.apply_spec
#print axioms AesGcm.CtrHost.restart_spec
#print axioms AesGcm.CtrMode.encrypt_of_xorAt
#print axioms AesGcm.CtrX86.batch_apply_spec
#print axioms AesGcm.CtrX86.new128_spec
#print axioms AesGcm.CtrX86.new256_spec
#print axioms AesGcm.CtrX86.apply_spec
#print axioms AesGcm.CtrX86.restart_spec
#print axioms AesGcm.CtrWasm32.new128_spec
#print axioms AesGcm.CtrWasm32.new256_spec
#print axioms AesGcm.CtrWasm32.apply_spec
#print axioms AesGcm.CtrWasm32.restart_spec
#print axioms AesGcm.CtrArmv7.new128_spec
#print axioms AesGcm.CtrArmv7.new256_spec
#print axioms AesGcm.CtrArmv7.apply_spec
#print axioms AesGcm.CtrArmv7.restart_spec
#print axioms AesGcm.CtrI686.new128_spec
#print axioms AesGcm.CtrI686.new256_spec
#print axioms AesGcm.CtrI686.apply_spec
#print axioms AesGcm.CtrI686.restart_spec
#print axioms AesGcm.Cgo.Host.enc_new_spec
#print axioms AesGcm.Cgo.Host.encrypt_spec
#print axioms AesGcm.Cgo.Host.dec_new_spec
#print axioms AesGcm.Cgo.Host.decrypt_spec
#print axioms AesGcm.Cgo.Host.polyval_new_spec
#print axioms AesGcm.Cgo.Host.hash_padded_spec
#print axioms AesGcm.Cgo.Host.hash_one_spec
#print axioms AesGcm.Cgo.Host.hash_spec
#print axioms AesGcm.Cgo.X86.enc_new_spec
#print axioms AesGcm.Cgo.X86.encrypt_spec
#print axioms AesGcm.Cgo.X86.dec_new_spec
#print axioms AesGcm.Cgo.X86.decrypt_spec
#print axioms AesGcm.Cgo.X86.polyval_new_spec
#print axioms AesGcm.Cgo.X86.hash_padded_spec
#print axioms AesGcm.Cgo.X86.hash_one_spec
#print axioms AesGcm.Cgo.X86.hash_spec
#print axioms AesGcm.Cgo.Wasm32.enc_new_spec
#print axioms AesGcm.Cgo.Wasm32.encrypt_spec
#print axioms AesGcm.Cgo.Wasm32.dec_new_spec
#print axioms AesGcm.Cgo.Wasm32.decrypt_spec
#print axioms AesGcm.Cgo.Wasm32.polyval_new_spec
#print axioms AesGcm.Cgo.Wasm32.hash_padded_spec
#print axioms AesGcm.Cgo.Wasm32.hash_one_spec
#print axioms AesGcm.Cgo.Wasm32.hash_spec
#print axioms AesGcm.Cgo.Armv7.enc_new_spec
#print axioms AesGcm.Cgo.Armv7.encrypt_spec
#print axioms AesGcm.Cgo.Armv7.dec_new_spec
#print axioms AesGcm.Cgo.Armv7.decrypt_spec
#print axioms AesGcm.Cgo.Armv7.polyval_new_spec
#print axioms AesGcm.Cgo.Armv7.hash_padded_spec
#print axioms AesGcm.Cgo.Armv7.hash_one_spec
#print axioms AesGcm.Cgo.Armv7.hash_spec
#print axioms AesGcm.Cgo.I686.enc_new_spec
#print axioms AesGcm.Cgo.I686.encrypt_spec
#print axioms AesGcm.Cgo.I686.dec_new_spec
#print axioms AesGcm.Cgo.I686.decrypt_spec
#print axioms AesGcm.Cgo.I686.polyval_new_spec
#print axioms AesGcm.Cgo.I686.hash_padded_spec
#print axioms AesGcm.Cgo.I686.hash_one_spec
#print axioms AesGcm.Cgo.I686.hash_spec
#print axioms AesGcm.PolyvalSpec.polyval_eq_ghash
#print axioms AesGcm.PolyvalPmull.powers_spec
#print axioms AesGcm.PolyvalPmull.hash_spec
#print axioms AesGcm.CtrAndroid.new128_spec
#print axioms AesGcm.CtrAndroid.new256_spec
#print axioms AesGcm.CtrAndroid.apply_spec
#print axioms AesGcm.CtrAndroid.restart_spec
#print axioms AesGcm.Cgo.Android.enc_new_spec
#print axioms AesGcm.Cgo.Android.encrypt_spec
#print axioms AesGcm.Cgo.Android.dec_new_spec
#print axioms AesGcm.Cgo.Android.decrypt_spec
#print axioms AesGcm.SivBlock.new_spec
#print axioms AesGcm.SivBlock.encrypt4_spec
#print axioms AesGcm.SivBlock.encrypt_spec
#print axioms AesGcm.SivCtr.counterBlock_eq
#print axioms AesGcm.SivCtr.siv_ctr_with_spec
#print axioms AesGcm.SivArmv8.siv_ctr_armv8_spec
#print axioms AesGcm.SivArmv8.siv_ctr_spec
#print axioms AesGcm.SivHash.ghash_segments_spec
#print axioms AesGcm.SivHash.hash_segments_pmull_spec
#print axioms AesGcm.SivHash.hash_segments_spec
#print axioms AesGcm.SivX86.new_spec
#print axioms AesGcm.SivX86.encrypt_spec
#print axioms AesGcm.SivX86.siv_ctr_spec
#print axioms AesGcm.SivX86.hash_segments_spec
#print axioms AesGcm.SivWasm32.new_spec
#print axioms AesGcm.SivWasm32.encrypt_spec
#print axioms AesGcm.SivWasm32.siv_ctr_spec
#print axioms AesGcm.SivWasm32.hash_segments_spec
#print axioms AesGcm.SivArmv7.new_spec
#print axioms AesGcm.SivArmv7.encrypt_spec
#print axioms AesGcm.SivArmv7.siv_ctr_spec
#print axioms AesGcm.SivArmv7.hash_segments_spec
#print axioms AesGcm.SivI686.new_spec
#print axioms AesGcm.SivI686.encrypt_spec
#print axioms AesGcm.SivI686.siv_ctr_spec
#print axioms AesGcm.SivI686.hash_segments_spec
#print axioms AesGcm.SivAndroid.new_spec
#print axioms AesGcm.SivAndroid.encrypt_spec
#print axioms AesGcm.SivAndroid.siv_ctr_spec
