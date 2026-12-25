/-
The axiom audit. `#audit_axioms` walks every declaration of every `Chacha20Poly1305` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import Chacha20Poly1305.Funs
import Chacha20Poly1305.Proofs.Limbs64
import Chacha20Poly1305.Proofs.Limbs26Tag
import Chacha20Poly1305.Proofs.Limbs26
import Chacha20Poly1305.Proofs.Poly1305
import Chacha20Poly1305.Proofs.ChaCha20
import Chacha20Poly1305.Proofs.Keystream
import Chacha20Poly1305.Proofs.Encrypt
import Chacha20Poly1305.Proofs.Neon
import Chacha20Poly1305.Proofs.Aead
import Chacha20Poly1305.Proofs.X86
import Chacha20Poly1305.Proofs.Wasm32
import Chacha20Poly1305.Proofs.Wasm32Mac
import Chacha20Poly1305.Proofs.X86Aead
import Chacha20Poly1305.Proofs.Wasm32Aead
import Chacha20Poly1305.Proofs.Armv7
import Chacha20Poly1305.Proofs.Armv7Mac
import Chacha20Poly1305.Proofs.Armv7Aead
import Chacha20Poly1305.Proofs.I686
import Chacha20Poly1305.Proofs.I686Mac
import Chacha20Poly1305.Proofs.I686Aead

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`Chacha20Poly1305).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no Chacha20Poly1305 declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms Chacha20Poly1305.Limbs64.block_spec
#print axioms Chacha20Poly1305.Limbs26.new_spec
#print axioms Chacha20Poly1305.Limbs26.block_spec
#print axioms Chacha20Poly1305.Limbs26.tag_spec
#print axioms Chacha20Poly1305.Poly1305.mac_spec
#print axioms Chacha20Poly1305.ChaCha20.block_state_spec
#print axioms Chacha20Poly1305.Keystream.xor_keystream_portable_spec
#print axioms Chacha20Poly1305.Encrypt.encrypt_bytes
#print axioms Chacha20Poly1305.Encrypt.hchacha20_spec
#print axioms Chacha20Poly1305.Neon.neon_rounds_spec
#print axioms Chacha20Poly1305.Neon.xor_keystream_spec
#print axioms Chacha20Poly1305.Neon.first_half_block_spec
#print axioms Chacha20Poly1305.Neon.apply_keystream_spec
#print axioms Chacha20Poly1305.Aead.absorb_padded_spec
#print axioms Chacha20Poly1305.Aead.tag_spec
#print axioms Chacha20Poly1305.Aead.seal_spec
#print axioms Chacha20Poly1305.Aead.open_spec
#print axioms Chacha20Poly1305.Aead.chacha_seal_spec
#print axioms Chacha20Poly1305.Aead.chacha_open_spec
#print axioms Chacha20Poly1305.Aead.xchacha_seal_spec
#print axioms Chacha20Poly1305.Aead.xchacha_open_spec
#print axioms Chacha20Poly1305.Aead.chacha_seal_vec_spec
#print axioms Chacha20Poly1305.Aead.chacha_open_vec_spec
#print axioms Chacha20Poly1305.Aead.xchacha_seal_vec_spec
#print axioms Chacha20Poly1305.Aead.xchacha_open_vec_spec
#print axioms Chacha20Poly1305.X86.xor_keystream_spec
#print axioms Chacha20Poly1305.X86.first_half_block_spec
#print axioms Chacha20Poly1305.Wasm32.simd_rounds_spec
#print axioms Chacha20Poly1305.Wasm32.xor_keystream_spec
#print axioms Chacha20Poly1305.Wasm32.first_half_block_spec
#print axioms Chacha20Poly1305.Wasm32Mac.mac_spec
#print axioms Chacha20Poly1305.Wasm32Mac.tag_spec
#print axioms Chacha20Poly1305.X86Aead.apply_keystream_spec
#print axioms Chacha20Poly1305.X86Aead.chacha_seal_spec
#print axioms Chacha20Poly1305.X86Aead.chacha_open_spec
#print axioms Chacha20Poly1305.X86Aead.chacha_seal_vec_spec
#print axioms Chacha20Poly1305.X86Aead.chacha_open_vec_spec
#print axioms Chacha20Poly1305.X86Aead.xchacha_seal_spec
#print axioms Chacha20Poly1305.X86Aead.xchacha_open_spec
#print axioms Chacha20Poly1305.X86Aead.xchacha_seal_vec_spec
#print axioms Chacha20Poly1305.X86Aead.xchacha_open_vec_spec
#print axioms Chacha20Poly1305.Wasm32Aead.apply_keystream_spec
#print axioms Chacha20Poly1305.Wasm32Aead.chacha_seal_spec
#print axioms Chacha20Poly1305.Wasm32Aead.chacha_open_spec
#print axioms Chacha20Poly1305.Wasm32Aead.chacha_seal_vec_spec
#print axioms Chacha20Poly1305.Wasm32Aead.chacha_open_vec_spec
#print axioms Chacha20Poly1305.Wasm32Aead.xchacha_seal_spec
#print axioms Chacha20Poly1305.Wasm32Aead.xchacha_open_spec
#print axioms Chacha20Poly1305.Wasm32Aead.xchacha_seal_vec_spec
#print axioms Chacha20Poly1305.Wasm32Aead.xchacha_open_vec_spec
#print axioms Chacha20Poly1305.Armv7.xor_keystream_spec
#print axioms Chacha20Poly1305.Armv7.first_half_block_spec
#print axioms Chacha20Poly1305.Armv7Mac.mac_spec
#print axioms Chacha20Poly1305.Armv7Mac.tag_spec
#print axioms Chacha20Poly1305.Armv7Aead.apply_keystream_spec
#print axioms Chacha20Poly1305.Armv7Aead.chacha_seal_spec
#print axioms Chacha20Poly1305.Armv7Aead.chacha_open_spec
#print axioms Chacha20Poly1305.Armv7Aead.chacha_seal_vec_spec
#print axioms Chacha20Poly1305.Armv7Aead.chacha_open_vec_spec
#print axioms Chacha20Poly1305.Armv7Aead.xchacha_seal_spec
#print axioms Chacha20Poly1305.Armv7Aead.xchacha_open_spec
#print axioms Chacha20Poly1305.Armv7Aead.xchacha_seal_vec_spec
#print axioms Chacha20Poly1305.Armv7Aead.xchacha_open_vec_spec
#print axioms Chacha20Poly1305.I686.xor_keystream_spec
#print axioms Chacha20Poly1305.I686.first_half_block_spec
#print axioms Chacha20Poly1305.I686Mac.mac_spec
#print axioms Chacha20Poly1305.I686Mac.tag_spec
#print axioms Chacha20Poly1305.I686Aead.apply_keystream_spec
#print axioms Chacha20Poly1305.I686Aead.chacha_seal_spec
#print axioms Chacha20Poly1305.I686Aead.chacha_open_spec
#print axioms Chacha20Poly1305.I686Aead.chacha_seal_vec_spec
#print axioms Chacha20Poly1305.I686Aead.chacha_open_vec_spec
#print axioms Chacha20Poly1305.I686Aead.xchacha_seal_spec
#print axioms Chacha20Poly1305.I686Aead.xchacha_open_spec
#print axioms Chacha20Poly1305.I686Aead.xchacha_seal_vec_spec
#print axioms Chacha20Poly1305.I686Aead.xchacha_open_vec_spec
