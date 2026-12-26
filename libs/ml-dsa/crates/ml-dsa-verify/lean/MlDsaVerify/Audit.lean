/-
The axiom audit. `#audit_axioms` walks every declaration of every `MlDsaVerify` module, the
generated `Types` and `Funs` included, collects the axioms each depends on transitively, and fails
the compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below
are the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom
is a visible change.
-/
import MlDsaVerify.Proofs.Arith
import MlDsaVerify.Proofs.Rounding
import MlDsaVerify.Proofs.Ntt
import MlDsaVerify.Proofs.Encode
import MlDsaVerify.Proofs.Pack
import MlDsaVerify.Proofs.Hint
import MlDsaVerify.Proofs.Sample
import MlDsaVerify.Proofs.Ball
import MlDsaVerify.Proofs.Oid
import MlDsaVerify.Proofs.PreHash
import MlDsaVerify.Proofs.Decode
import MlDsaVerify.Proofs.Expand
import MlDsaVerify.Proofs.Response
import MlDsaVerify.Proofs.Commit
import MlDsaVerify.Proofs.Correct
import MlDsaVerify.Proofs.Wasm32
import MlDsaVerify.Proofs.Armv7
import MlDsaVerify.Proofs.I686
import MlDsaVerify.Proofs.X86

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`MlDsaVerify).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no MlDsaVerify declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms
#print axioms MlDsaVerify.montgomery_reduce_spec
#print axioms MlDsaVerify.mont_mul_spec
#print axioms MlDsaVerify.reduce32_spec
#print axioms MlDsaVerify.reduce32_max
#print axioms MlDsaVerify.caddq_spec
#print axioms MlDsaVerify.reduce_poly_spec
#print axioms MlDsaVerify.caddq_poly_spec
#print axioms MlDsaVerify.decompose_spec
#print axioms MlDsaVerify.high_bits_spec
#print axioms MlDsaVerify.use_hint_one_spec
#print axioms MlDsaVerify.use_hint_row_spec
#print axioms MlDsaVerify.zetas_table
#print axioms MlDsaVerify.ntt_spec
#print axioms MlDsaVerify.invntt_tomont_spec
#print axioms MlDsaVerify.pointwise_acc_spec
#print axioms MlDsaVerify.pointwise_sub_spec
#print axioms MlDsaVerify.matches_44
#print axioms MlDsaVerify.matches_65
#print axioms MlDsaVerify.matches_87
#print axioms MlDsaVerify.simpleBitUnpack_get
#print axioms MlDsaVerify.bitUnpack_get
#print axioms MlDsaVerify.unpack_bits_spec
#print axioms MlDsaVerify.unpack_t1_spec
#print axioms MlDsaVerify.unpack_z_spec
#print axioms MlDsaVerify.simpleBitPack_get
#print axioms MlDsaVerify.pack_bits_spec
#print axioms MlDsaVerify.pack_bits_simpleBitPack
#print axioms MlDsaVerify.hintBitUnpack_spec
#print axioms MlDsaVerify.hintVal_get
#print axioms MlDsaVerify.hint_is_valid_spec
#print axioms MlDsaVerify.hint_row_spec
#print axioms MlDsaVerify.hint_row_pairwise
#print axioms MlDsaVerify.hint_row_hintVal
#print axioms MlDsaVerify.shake128_xof
#print axioms MlDsaVerify.shake256_xof
#print axioms MlDsaVerify.shake128_start
#print axioms MlDsaVerify.squeeze_block_spec
#print axioms MlDsaVerify.x2_absorb_spec
#print axioms MlDsaVerify.x2_squeeze_spec
#print axioms MlDsaVerify.x4_absorb_spec
#print axioms MlDsaVerify.x4_squeeze_spec
#print axioms MlDsaVerify.rejNTTPoly_spec
#print axioms MlDsaVerify.rej_ntt_poly_correct
#print axioms MlDsaVerify.rej_ntt_poly_x2_correct
#print axioms MlDsaVerify.rej_ntt_poly_x4_correct
#print axioms MlDsaVerify.shake256_start
#print axioms MlDsaVerify.squeeze_block136_spec
#print axioms MlDsaVerify.sampleInBall_spec
#print axioms MlDsaVerify.next_spec
#print axioms MlDsaVerify.signs_spec
#print axioms MlDsaVerify.index_at_most_spec
#print axioms MlDsaVerify.sample_in_ball_correct
#print axioms MlDsaVerify.oid_spec
#print axioms MlDsaVerify.from_oid_spec
#print axioms MlDsaVerify.prehash_oid_spec
#print axioms MlDsaVerify.prehash_digest_spec
#print axioms MlDsaVerify.decode_spec
#print axioms MlDsaVerify.expandA_ok
#print axioms MlDsaVerify.expandA_err
#print axioms MlDsaVerify.matrixVector_get
#print axioms MlDsaVerify.accumulate_az_spec
#print axioms MlDsaVerify.decode_z_ntt_spec
#print axioms MlDsaVerify.nttInv_scale
#print axioms MlDsaVerify.useHint_range
#print axioms MlDsaVerify.verify_mu_loop_spec
#print axioms MlDsaVerify.verify_mu_spec
#print axioms MlDsaVerify.verify_outcome
#print axioms MlDsaVerify.verify_prehash_outcome
#print axioms MlDsaVerify.verify_unbounded
#print axioms MlDsaVerify.hashVerify_unbounded
#print axioms MlDsaVerify.verify_correct
#print axioms MlDsaVerify.verify_prehash_correct
#print axioms ml_dsa_verify.wasm32.verify.VerifyingKey.decode.host_eq
#print axioms ml_dsa_verify.wasm32.verify.VerifyingKey.verify.host_eq
#print axioms ml_dsa_verify.wasm32.decode_spec
#print axioms ml_dsa_verify.wasm32.verify_outcome
#print axioms ml_dsa_verify.wasm32.verify_correct
#print axioms ml_dsa_verify.armv7.verify.VerifyingKey.decode.host_eq
#print axioms ml_dsa_verify.armv7.verify.VerifyingKey.verify.host_eq
#print axioms ml_dsa_verify.armv7.decode_spec
#print axioms ml_dsa_verify.armv7.verify_outcome
#print axioms ml_dsa_verify.armv7.verify_correct
#print axioms ml_dsa_verify.i686.verify.VerifyingKey.decode.host_eq
#print axioms ml_dsa_verify.i686.verify.VerifyingKey.verify.host_eq
#print axioms ml_dsa_verify.i686.decode_spec
#print axioms ml_dsa_verify.i686.verify_outcome
#print axioms ml_dsa_verify.i686.verify_correct
#print axioms ml_dsa_verify.x86.verify.VerifyingKey.decode.host_eq
#print axioms ml_dsa_verify.x86.verify.VerifyingKey.verify.host_eq
#print axioms ml_dsa_verify.x86.decode_spec
#print axioms ml_dsa_verify.x86.verify_outcome
#print axioms ml_dsa_verify.x86.verify_correct
