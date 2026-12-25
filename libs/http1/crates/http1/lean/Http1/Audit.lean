/-
The axiom audit. `#audit_axioms` walks every declaration of every `Http1` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import Http1.Proofs.Chunked
import Http1.Proofs.Head
import Http1.Proofs.Framing
import Http1.Proofs.Request
import Http1.Proofs.Reader
import Http1.Proofs.Wasm32Request

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`Http1).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no Http1 declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms http1.decode_spec
#print axioms http1.new_spec
#print axioms http1.HeadProof.parse_head_spec
#print axioms http1.HeadProof.parse_head_grammar
#print axioms http1.HeadProof.readHead_iff
#print axioms http1.HeadProof.parseHead_some
#print axioms http1.HeadProof.head_unique
#print axioms http1.HeadProof.parseHead_none
#print axioms http1.HeadProof.parseHead_headers_max
#print axioms http1.HeadProof.parseHead_reads
#print axioms http1.HeadProof.parseHead_head_bytes_max
#print axioms http1.HeadProof.parseHead_error_final
#print axioms http1.HeadProof.parseHead_error_no_head
#print axioms http1.frame.framing_spec
#print axioms http1.req.write_chunk_spec
#print axioms http1.req.write_chunk_reads_back
#print axioms http1.req.written_body_decodes
#print axioms http1.req.write_request_head_spec
#print axioms Http1.Request.requestHead_ok
#print axioms Http1.Request.clean_tchar
#print axioms Http1.Request.clean_target
#print axioms Http1.Request.clean_value
#print axioms Http1.Request.feed_body
#print axioms http1.reader.body_read_spec
#print axioms http1.reader.awaiting_read_spec
#print axioms http1.reader.awaiting_head_read_spec
#print axioms http1.wasm32.write_chunk_spec
#print axioms http1.wasm32.write_chunk_reads_back
#print axioms http1.wasm32.written_body_decodes
#print axioms http1.write_chunk_appends_chunk
