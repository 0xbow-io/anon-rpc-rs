import XwingMlkem.Spec.XWing
import XwingMlkem.Spec.Hybrid.MlKem1024P384
import XwingMlkem.Vectors.Harness

/-!
# X-Wing and hybrid KEM vectors

`draft-connolly-cfrg-xwing-kem-11` Appendix C (`tests/data/xwing_draft11.txt`) and
`draft-irtf-cfrg-concrete-hybrid-kems-04` Appendix B (`tests/data/hybrid_kems04_*.txt`). Each
Appendix B vector is one key derivation from `seed` and one encapsulation with `randomness`; the
suites also decapsulate the ciphertext. The draft says MLKEM768-X25519 is X-Wing, so its vectors
run through both the CG instance and the X-Wing spec.
-/

namespace XwingMlkem.Vectors

open XwingMlkem.Spec XwingMlkem.Spec.Hybrid

def xwingSuite (data : System.FilePath) : IO Bool := do
  let mut s : Suite := { name := "X-Wing draft-11 Appendix C" }
  for r in ← records (data / "xwing_draft11.txt") do
    let sk := hex r[0]!
    let ok := hex r[1]! == sk &&
      XWing.GenerateKeyPairDerand sk == some (sk, hex r[2]!) &&
      XWing.EncapsulateDerand (hex r[2]!) (hex r[3]!) == some (hex r[5]!, hex r[4]!) &&
      XWing.Decapsulate (hex r[4]!) sk == some (hex r[5]!)
    s := s.check ok s!"seed {r[0]!}"
  s.report 3

/-- One Appendix B vector through a CG instance: the derived key pair, the expanded PQ and T
decapsulation keys, the derandomized encapsulation, and decapsulation. -/
def cgCase (H : GroupHybrid) (r : Array String) : Bool :=
  let seed := hex r[0]!
  let randomness := hex r[1]!
  let ek := hex r[2]!
  let ct := hex r[6]!
  let ss := hex r[7]!
  GroupHybrid.CG.DeriveKeyPair H seed == some (hex r[3]!, ek) &&
    (match H.expandDecapsKeyG seed with
      | some e => e.dk_PQ == hex r[4]! && e.dk_T == hex r[5]!
      | none => false) &&
    GroupHybrid.CG.EncapsDerand H ek randomness == some (ss, ct) &&
    GroupHybrid.CG.Decaps H (hex r[3]!) ct == some ss

def hybridX25519Suite (data : System.FilePath) : IO Bool := do
  let mut s : Suite := { name := "concrete-hybrid-kems-04 B.2 MLKEM768-X25519 (CG)" }
  let rs ← records (data / "hybrid_kems04_mlkem768_x25519.txt")
  for r in rs do
    s := s.check (cgCase MLKEM768_X25519 r) s!"seed {r[0]!}"
  let ok1 ← s.report 10
  s := { name := "concrete-hybrid-kems-04 B.2 MLKEM768-X25519 (X-Wing spec)" }
  for r in rs do
    let sk := hex r[0]!
    let ok := XWing.GenerateKeyPairDerand sk == some (hex r[3]!, hex r[2]!) &&
      XWing.EncapsulateDerand (hex r[2]!) (hex r[1]!) == some (hex r[7]!, hex r[6]!) &&
      XWing.Decapsulate (hex r[6]!) sk == some (hex r[7]!)
    s := s.check ok s!"seed {r[0]!}"
  let ok2 ← s.report 10
  return ok1 && ok2

def hybridP384Suite (data : System.FilePath) : IO Bool := do
  let mut s : Suite := { name := "concrete-hybrid-kems-04 B.3 MLKEM1024-P384 (CG)" }
  for r in ← records (data / "hybrid_kems04_mlkem1024_p384.txt") do
    let lengths := (hex r[2]!).length == 1665 && (hex r[6]!).length == 1665
    s := s.check (lengths && cgCase MLKEM1024_P384 r) s!"seed {r[0]!}"
  s.report 10

end XwingMlkem.Vectors
