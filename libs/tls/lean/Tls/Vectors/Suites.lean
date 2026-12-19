import Tls.Vectors.Session

/-!
# Evaluating a trace file
-/

namespace Tls.Vectors

open Tls.Spec

/-- Checks every step of a trace and the whole connection; returns the tickets its
NewSessionTicket messages carry with the PSK each yields, for the traces that resume from it. -/
def evalTrace (lines : List Line) (psks : List (ByteArray × ByteArray)) :
    Eval (List (ByteArray × ByteArray)) := do
  let r ← runOf lines psks
  for s in lines do
    if s.action = "keypair" then checkKeypair r s
    else if s.action = "construct" then checkConstruct r s
    else if s.action = "record" then checkRecord r s
    else if s.action = "extract" then checkExtract r s
    else if s.action = "derive" then checkDerive r s
    else if s.action = "keys" then checkKeys r s
    else if s.action = "finished" then checkFinishedStep r s
    else if s.action = "binder" then checkBinder r s
    else if s.action = "resumption" then checkResumption r s
    else if s.action = "secret" then checkSecret r s
    else if s.action = "exporter" then checkExporter r s
    else if s.action = "traffic" then checkTraffic r s
    else if s.action = "rejection" then checkRejection r s
    else throw s!"line {s.number}: unknown action '{s.action}'"
  checkProtection r lines
  checkFinishedMessages r
  checkSelectedBinder r
  checkCertificateVerify r
  checkClientView r lines
  tickets r

end Tls.Vectors
