import Tls.Vectors.Common
import Tls.Spec.Tls12

/-!
# Evaluating the TLS 1.2 key schedules

Each `tls12` line is one rustls handshake. Its four checks recompute, from the line's own inputs,
the master secret rustls logged, the write keys and IVs it handed out, and the verify_data each
side's Finished record carried.
-/

namespace Tls.Vectors

open Tls.Spec

def hashNamed : String → Except String Sha2.Spec.HashFunction
  | "sha256" => pure .sha256
  | "sha384" => pure .sha384
  | h => throw s!"unknown hash '{h}'"

def evalTls12Line (l : Line) : Eval Unit := do
  if l.action ≠ "tls12" then throw s!"line {l.number}: unknown action '{l.action}'"
  let f := l.fields
  let H ← liftE (hashNamed (← liftE (f.str "hash")))
  let pms ← liftE (f.hex "pms")
  let messages ← liftE (f.hex "messages")
  let clientFinished ← liftE (f.hex "client_finished")
  let master ← liftE (f.hex "master")
  let keyBlock ← liftE (f.hex "key_block")
  let clientRandom ← liftE (f.hex "client_random")
  let serverRandom ← liftE (f.hex "server_random")
  let sessionHash := H.hash messages
  let n := s!"line {l.number}"
  checkBytes s!"{n} extended master secret" master
    (Tls12.extendedMasterSecret H pms sessionHash)
  checkBytes s!"{n} key block" keyBlock
    (Tls12.keyBlock H master serverRandom clientRandom keyBlock.size)
  checkBytes s!"{n} client verify_data" (← liftE (f.hex "client_verify"))
    (Tls12.verifyData H master "client finished" sessionHash)
  checkBytes s!"{n} server verify_data" (← liftE (f.hex "server_verify"))
    (Tls12.verifyData H master "server finished" (H.hash (messages ++ clientFinished)))

def evalTls12 (lines : List Line) : Eval Unit :=
  lines.forM evalTls12Line

end Tls.Vectors
