/-
The axiom audit. `#audit_axioms` walks every declaration of every `MlKemCrate` module, the
generated `Types` and `Funs` included, collects the axioms each depends on transitively, and fails
the compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import MlKemCrate.Proofs.PolyOps
import MlKemCrate.Proofs.Ntt
import MlKemCrate.Proofs.Encode
import MlKemCrate.Proofs.Sample
import MlKemCrate.Proofs.RoundTrip
import MlKemCrate.Proofs.KPkeDecrypt
import MlKemCrate.Proofs.KeyCheck
import MlKemCrate.Proofs.Kem
import MlKemCrate.Proofs.FromSeed
import MlKemCrate.Proofs.KeyBytes
import MlKemCrate.Proofs.MlKemApi
import MlKemCrate.Proofs.Wasm32
import MlKemCrate.Proofs.Armv7
import MlKemCrate.Proofs.I686
import MlKemCrate.Proofs.X86
import MlKemCrate.Proofs.External

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`MlKemCrate).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no MlKemCrate declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

open MlKemCrate

#print axioms mont_reduce_spec
#print axioms fqmul_spec
#print axioms barrett_reduce_spec
#print axioms to_unsigned_spec
#print axioms bitrev7_spec
#print axioms ZETAS_ok
#print axioms INV_ZETAS_ok
#print axioms reduce_spec
#print axioms to_mont_spec
#print axioms add_assign_spec
#print axioms sub_from_spec
#print axioms basemul_acc_spec
#print axioms ntt_spec
#print axioms invntt_tomont_spec
#print axioms Encode.compress_value_spec
#print axioms Encode.compress10_value_spec
#print axioms Encode.compress4_value_spec
#print axioms Encode.encode12_at_spec
#print axioms Encode.decode12_at_spec
#print axioms Encode.is_reduced12_spec
#print axioms Encode.compress1_spec
#print axioms Encode.compress4_spec
#print axioms Encode.compress5_spec
#print axioms Encode.compress10_spec
#print axioms Encode.compress11_spec
#print axioms Encode.compress10_secret_spec
#print axioms Encode.compress5_secret_spec
#print axioms Encode.compress4_secret_spec
#print axioms Encode.decompress1_spec
#print axioms Encode.decompress4_spec
#print axioms Encode.decompress5_spec
#print axioms Encode.decompress10_spec
#print axioms Encode.decompress10_fused_spec
#print axioms Encode.decompress10_split_spec
#print axioms Encode.decompress11_spec
#print axioms sponge_shake128
#print axioms sponge_shake256
#print axioms sha3_256_finalize_spec
#print axioms sha3_512_finalize_spec
#print axioms cbd2_spec
#print axioms prf_cbd2_spec
#print axioms prf_cbd2_x2_spec
#print axioms noise_vectors_spec
#print axioms Sample.rejection_fill_spec
#print axioms sample_ntt_spec
#print axioms sample_ntt_ok
#print axioms sample_ntt_x2_spec
#print axioms sample_ntt_x2_ok
#print axioms compress_decompress_1
#print axioms compress_decompress_4
#print axioms compress_decompress_5
#print axioms compress_decompress_10
#print axioms compress_decompress_11
#print axioms NTTInv_scale
#print axioms decrypt_spec
#print axioms expand_a_t_spec
#print axioms expand_spec
#print axioms check_spec
#print axioms encrypt_spec
#print axioms word_difference_spec
#print axioms encapsulate_derand_spec
#print axioms decapsulate_spec
#print axioms from_seed_spec
#print axioms from_bytes_spec
#print axioms to_bytes_spec
#print axioms shared_secret_new_spec
#print axioms mlkem768_ek_from_bytes_spec
#print axioms mlkem768_encapsulate_derand_spec
#print axioms mlkem768_dk_from_seed_spec
#print axioms mlkem768_dk_from_bytes_spec
#print axioms mlkem768_to_bytes_spec
#print axioms mlkem768_decapsulate_spec
#print axioms mlkem1024_ek_from_bytes_spec
#print axioms mlkem1024_encapsulate_derand_spec
#print axioms mlkem1024_dk_from_seed_spec
#print axioms mlkem1024_dk_from_bytes_spec
#print axioms mlkem1024_to_bytes_spec
#print axioms mlkem1024_decapsulate_spec

#print axioms MlKemCrate.decompress10_split_eq_fused
#print axioms ml_kem.wasm32.mlkem.encode.decompress10.host_eq
#print axioms ml_kem.wasm32.mlkem.opaque.host_eq
#print axioms ml_kem.wasm32.mlkem768.EncapsulationKey.from_bytes.host_eq
#print axioms ml_kem.wasm32.mlkem768.EncapsulationKey.encapsulate_derand.host_eq
#print axioms ml_kem.wasm32.mlkem768.DecapsulationKey.from_seed.host_eq
#print axioms ml_kem.wasm32.mlkem768.DecapsulationKey.from_bytes.host_eq
#print axioms ml_kem.wasm32.mlkem768.DecapsulationKey.to_bytes.host_eq
#print axioms ml_kem.wasm32.mlkem768.DecapsulationKey.decapsulate.host_eq
#print axioms ml_kem.wasm32.mlkem768.DecapsulationKey.encapsulation_key.host_eq
#print axioms ml_kem.wasm32.mlkem1024.EncapsulationKey.from_bytes.host_eq
#print axioms ml_kem.wasm32.mlkem1024.EncapsulationKey.encapsulate_derand.host_eq
#print axioms ml_kem.wasm32.mlkem1024.DecapsulationKey.from_seed.host_eq
#print axioms ml_kem.wasm32.mlkem1024.DecapsulationKey.from_bytes.host_eq
#print axioms ml_kem.wasm32.mlkem1024.DecapsulationKey.to_bytes.host_eq
#print axioms ml_kem.wasm32.mlkem1024.DecapsulationKey.decapsulate.host_eq
#print axioms ml_kem.wasm32.mlkem1024.DecapsulationKey.encapsulation_key.host_eq
#print axioms ml_kem.wasm32.mlkem768_ek_from_bytes_spec
#print axioms ml_kem.wasm32.mlkem768_encapsulate_derand_spec
#print axioms ml_kem.wasm32.mlkem768_dk_from_seed_spec
#print axioms ml_kem.wasm32.mlkem768_dk_from_bytes_spec
#print axioms ml_kem.wasm32.mlkem768_to_bytes_spec
#print axioms ml_kem.wasm32.mlkem768_decapsulate_spec
#print axioms ml_kem.wasm32.mlkem1024_ek_from_bytes_spec
#print axioms ml_kem.wasm32.mlkem1024_encapsulate_derand_spec
#print axioms ml_kem.wasm32.mlkem1024_dk_from_seed_spec
#print axioms ml_kem.wasm32.mlkem1024_dk_from_bytes_spec
#print axioms ml_kem.wasm32.mlkem1024_to_bytes_spec
#print axioms ml_kem.wasm32.mlkem1024_decapsulate_spec
#print axioms MlKemCrate.External.ct_assign_default_eq
#print axioms MlKemCrate.External.array_ct_select_eq
#print axioms MlKemCrate.External.blanket_wipe_eq
#print axioms MlKemCrate.External.array_wipe_eq
#print axioms ml_kem.armv7.mlkem.encode.decompress10.host_eq
#print axioms ml_kem.armv7.mlkem.opaque.host_eq
#print axioms ml_kem.armv7.mlkem768.EncapsulationKey.from_bytes.host_eq
#print axioms ml_kem.armv7.mlkem768.EncapsulationKey.encapsulate_derand.host_eq
#print axioms ml_kem.armv7.mlkem768.DecapsulationKey.from_seed.host_eq
#print axioms ml_kem.armv7.mlkem768.DecapsulationKey.from_bytes.host_eq
#print axioms ml_kem.armv7.mlkem768.DecapsulationKey.to_bytes.host_eq
#print axioms ml_kem.armv7.mlkem768.DecapsulationKey.decapsulate.host_eq
#print axioms ml_kem.armv7.mlkem768.DecapsulationKey.encapsulation_key.host_eq
#print axioms ml_kem.armv7.mlkem1024.EncapsulationKey.from_bytes.host_eq
#print axioms ml_kem.armv7.mlkem1024.EncapsulationKey.encapsulate_derand.host_eq
#print axioms ml_kem.armv7.mlkem1024.DecapsulationKey.from_seed.host_eq
#print axioms ml_kem.armv7.mlkem1024.DecapsulationKey.from_bytes.host_eq
#print axioms ml_kem.armv7.mlkem1024.DecapsulationKey.to_bytes.host_eq
#print axioms ml_kem.armv7.mlkem1024.DecapsulationKey.decapsulate.host_eq
#print axioms ml_kem.armv7.mlkem1024.DecapsulationKey.encapsulation_key.host_eq
#print axioms ml_kem.armv7.mlkem768_ek_from_bytes_spec
#print axioms ml_kem.armv7.mlkem768_encapsulate_derand_spec
#print axioms ml_kem.armv7.mlkem768_dk_from_seed_spec
#print axioms ml_kem.armv7.mlkem768_dk_from_bytes_spec
#print axioms ml_kem.armv7.mlkem768_to_bytes_spec
#print axioms ml_kem.armv7.mlkem768_decapsulate_spec
#print axioms ml_kem.armv7.mlkem1024_ek_from_bytes_spec
#print axioms ml_kem.armv7.mlkem1024_encapsulate_derand_spec
#print axioms ml_kem.armv7.mlkem1024_dk_from_seed_spec
#print axioms ml_kem.armv7.mlkem1024_dk_from_bytes_spec
#print axioms ml_kem.armv7.mlkem1024_to_bytes_spec
#print axioms ml_kem.armv7.mlkem1024_decapsulate_spec
#print axioms ml_kem.i686.mlkem.encode.decompress10.host_eq
#print axioms ml_kem.i686.mlkem.opaque.host_eq
#print axioms ml_kem.i686.mlkem768.EncapsulationKey.from_bytes.host_eq
#print axioms ml_kem.i686.mlkem768.EncapsulationKey.encapsulate_derand.host_eq
#print axioms ml_kem.i686.mlkem768.DecapsulationKey.from_seed.host_eq
#print axioms ml_kem.i686.mlkem768.DecapsulationKey.from_bytes.host_eq
#print axioms ml_kem.i686.mlkem768.DecapsulationKey.to_bytes.host_eq
#print axioms ml_kem.i686.mlkem768.DecapsulationKey.decapsulate.host_eq
#print axioms ml_kem.i686.mlkem768.DecapsulationKey.encapsulation_key.host_eq
#print axioms ml_kem.i686.mlkem1024.EncapsulationKey.from_bytes.host_eq
#print axioms ml_kem.i686.mlkem1024.EncapsulationKey.encapsulate_derand.host_eq
#print axioms ml_kem.i686.mlkem1024.DecapsulationKey.from_seed.host_eq
#print axioms ml_kem.i686.mlkem1024.DecapsulationKey.from_bytes.host_eq
#print axioms ml_kem.i686.mlkem1024.DecapsulationKey.to_bytes.host_eq
#print axioms ml_kem.i686.mlkem1024.DecapsulationKey.decapsulate.host_eq
#print axioms ml_kem.i686.mlkem1024.DecapsulationKey.encapsulation_key.host_eq
#print axioms ml_kem.i686.mlkem768_ek_from_bytes_spec
#print axioms ml_kem.i686.mlkem768_encapsulate_derand_spec
#print axioms ml_kem.i686.mlkem768_dk_from_seed_spec
#print axioms ml_kem.i686.mlkem768_dk_from_bytes_spec
#print axioms ml_kem.i686.mlkem768_to_bytes_spec
#print axioms ml_kem.i686.mlkem768_decapsulate_spec
#print axioms ml_kem.i686.mlkem1024_ek_from_bytes_spec
#print axioms ml_kem.i686.mlkem1024_encapsulate_derand_spec
#print axioms ml_kem.i686.mlkem1024_dk_from_seed_spec
#print axioms ml_kem.i686.mlkem1024_dk_from_bytes_spec
#print axioms ml_kem.i686.mlkem1024_to_bytes_spec
#print axioms ml_kem.i686.mlkem1024_decapsulate_spec
#print axioms ml_kem.x86.mlkem.encode.decompress10.host_eq
#print axioms ml_kem.x86.mlkem.opaque.host_eq
#print axioms ml_kem.x86.mlkem768.EncapsulationKey.from_bytes.host_eq
#print axioms ml_kem.x86.mlkem768.EncapsulationKey.encapsulate_derand.host_eq
#print axioms ml_kem.x86.mlkem768.DecapsulationKey.from_seed.host_eq
#print axioms ml_kem.x86.mlkem768.DecapsulationKey.from_bytes.host_eq
#print axioms ml_kem.x86.mlkem768.DecapsulationKey.to_bytes.host_eq
#print axioms ml_kem.x86.mlkem768.DecapsulationKey.decapsulate.host_eq
#print axioms ml_kem.x86.mlkem768.DecapsulationKey.encapsulation_key.host_eq
#print axioms ml_kem.x86.mlkem1024.EncapsulationKey.from_bytes.host_eq
#print axioms ml_kem.x86.mlkem1024.EncapsulationKey.encapsulate_derand.host_eq
#print axioms ml_kem.x86.mlkem1024.DecapsulationKey.from_seed.host_eq
#print axioms ml_kem.x86.mlkem1024.DecapsulationKey.from_bytes.host_eq
#print axioms ml_kem.x86.mlkem1024.DecapsulationKey.to_bytes.host_eq
#print axioms ml_kem.x86.mlkem1024.DecapsulationKey.decapsulate.host_eq
#print axioms ml_kem.x86.mlkem1024.DecapsulationKey.encapsulation_key.host_eq
#print axioms ml_kem.x86.mlkem768_ek_from_bytes_spec
#print axioms ml_kem.x86.mlkem768_encapsulate_derand_spec
#print axioms ml_kem.x86.mlkem768_dk_from_seed_spec
#print axioms ml_kem.x86.mlkem768_dk_from_bytes_spec
#print axioms ml_kem.x86.mlkem768_to_bytes_spec
#print axioms ml_kem.x86.mlkem768_decapsulate_spec
#print axioms ml_kem.x86.mlkem1024_ek_from_bytes_spec
#print axioms ml_kem.x86.mlkem1024_encapsulate_derand_spec
#print axioms ml_kem.x86.mlkem1024_dk_from_seed_spec
#print axioms ml_kem.x86.mlkem1024_dk_from_bytes_spec
#print axioms ml_kem.x86.mlkem1024_to_bytes_spec
#print axioms ml_kem.x86.mlkem1024_decapsulate_spec
