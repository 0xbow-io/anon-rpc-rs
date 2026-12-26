/-
The axiom audit. `#audit_axioms` walks every declaration of every `TlsClientFloor` module, the
generated `Types` and `Funs` included, collects the axioms each depends on transitively, and fails
the compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import TlsClientFloor.Proofs.Shipped
import TlsClientFloor.Proofs.Public
import TlsClientFloor.Proofs.Dual12
import TlsClientFloor.Proofs.Link
import TlsClientFloor.Proofs.Sent
import TlsClientFloor.Wasm32.Proofs.Carried
import TlsClientFloor.X86.Proofs.Carried
import TlsClientFloor.Armv7.Proofs.Carried
import TlsClientFloor.I686.Proofs.Carried

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`TlsClientFloor).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no TlsClientFloor declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms TlsClientFloor.hash_law
#print axioms TlsClientFloor.hmac_law
#print axioms TlsClientFloor.key_law
#print axioms TlsClientFloor.ecdh_law
#print axioms TlsClientFloor.kem_law
#print axioms TlsClientFloor.gen_law
#print axioms TlsClientFloor.VerifyP.sound
#print axioms TlsClientFloor.laws
#print axioms TlsClientFloor.started
#print axioms TlsClientFloor.store_law
#print axioms TlsClientFloor.connected
#print axioms TlsClientFloor.used_runs
#print axioms TlsClientFloor.shipped
#print axioms TlsClientFloor.held_used
#print axioms TlsClientFloor.shipped_public
#print axioms TlsClientFloor.clone_law
#print axioms TlsClientFloor.prf_law
#print axioms TlsClientFloor.key_law12
#print axioms TlsClientFloor.laws12
#print axioms TlsClientFloor.started_err
#print axioms TlsClientFloor.begun_err
#print axioms TlsClientFloor.begun_ok
#print axioms TlsClientFloor.chain12
#print axioms TlsClientFloor.view_unconnected
#print axioms TlsClientFloor.shipped_dual
#print axioms TlsClientFloor.link_laws
#print axioms TlsClientFloor.link_laws12
#print axioms TlsClientFloor.link_begun
#print axioms TlsClientFloor.link_unconnected
#print axioms TlsClientFloor.shipped_link_with
#print axioms TlsClientFloor.shipped_link
#print axioms TlsClientFloor.shipped_dual_sent
#print axioms TlsClientFloor.Wasm32.shipped
#print axioms TlsClientFloor.Wasm32.shipped_public
#print axioms TlsClientFloor.Wasm32.shipped_dual
#print axioms TlsClientFloor.Wasm32.started_err
#print axioms TlsClientFloor.Wasm32.begun_err
#print axioms TlsClientFloor.Wasm32.begun_ok
#print axioms TlsClientFloor.Wasm32.shipped_link
#print axioms TlsClientFloor.Wasm32.shipped_dual_sent
#print axioms TlsClientFloor.X86.shipped
#print axioms TlsClientFloor.X86.shipped_public
#print axioms TlsClientFloor.X86.shipped_dual
#print axioms TlsClientFloor.X86.started_err
#print axioms TlsClientFloor.X86.begun_err
#print axioms TlsClientFloor.X86.begun_ok
#print axioms TlsClientFloor.X86.shipped_link
#print axioms TlsClientFloor.X86.shipped_dual_sent
#print axioms TlsClientFloor.Armv7.shipped
#print axioms TlsClientFloor.Armv7.shipped_public
#print axioms TlsClientFloor.Armv7.shipped_dual
#print axioms TlsClientFloor.Armv7.started_err
#print axioms TlsClientFloor.Armv7.begun_err
#print axioms TlsClientFloor.Armv7.begun_ok
#print axioms TlsClientFloor.Armv7.shipped_link
#print axioms TlsClientFloor.Armv7.shipped_dual_sent
#print axioms TlsClientFloor.I686.shipped
#print axioms TlsClientFloor.I686.shipped_public
#print axioms TlsClientFloor.I686.shipped_dual
#print axioms TlsClientFloor.I686.started_err
#print axioms TlsClientFloor.I686.begun_err
#print axioms TlsClientFloor.I686.begun_ok
#print axioms TlsClientFloor.I686.shipped_link
#print axioms TlsClientFloor.I686.shipped_dual_sent
