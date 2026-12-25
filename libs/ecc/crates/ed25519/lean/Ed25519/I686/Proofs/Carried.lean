/-
The 64-bit proofs of Ed25519 carried over to i686 (`Ed25519.I686.Transport`), over
ecc-25519's i686 theorems and the backend and SHA-512 facts in this folder. `CarryOver`
states what the ones a caller reads prove.
-/
import Ed25519.I686.Proofs.Backend
import Ed25519.I686.Proofs.Sha512
import Ecc25519.I686.Proofs.Carried
import Ed25519.Proofs.Ed25519SignOk
import Ed25519.Proofs.Ed25519Secret

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
carry_over_ed25519_i686
  ed25519.hash_spec ed25519.prune_spec ed25519.from_seed_spec ed25519.from_seed_key
  ed25519.split_spec ed25519.verify_strict_spec ed25519.verify_spec ed25519.sign_unchecked_spec
  ed25519.sign_unhardened_spec ed25519.sign_hardened_spec ed25519.verifies_true_spec
  ed25519.sign_ok_spec ed25519.verify_strict_secret_spec
