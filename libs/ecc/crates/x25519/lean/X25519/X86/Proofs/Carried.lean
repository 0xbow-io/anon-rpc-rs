/-
The host proofs of X25519 carried over to x86_64 (`X25519.X86.Transport`), over
ecc-25519's x86_64 theorems and the backend fact in this folder. `CarryOver` states what the
ones a caller reads prove.
-/
import X25519.X86.Proofs.Backend
import Ecc25519.X86.Proofs.Carried
import X25519.Proofs.X25519Batch
import X25519.Proofs.X25519Group
import X25519.Proofs.X25519Contributory
import X25519.Proofs.UnclampedGroup

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
carry_over_x25519_x86
  x25519.x25519_spec x25519.x25519_base_spec x25519.x25519_base_rfc_spec x25519.run_chunk_spec
  x25519.x25519_batch_in_place_spec x25519.x25519_batch_spec x25519.x25519_batch_array_spec
  x25519.is_contributory_spec
  x25519.scalar_modulus_eq x25519.scalar_mul_spec x25519.scalar_wipe_spec
  x25519.x25519_integer_spec x25519.x25519_unclamped_spec x25519.x25519_base_unclamped_spec
  x25519.cofactor_integer_spec x25519.clamped_chain_new_spec x25519.clamped_chain_blind_spec
  x25519.clamped_chain_x25519_spec x25519.clamped_chain_drop_spec x25519.x25519_integer_group
  x25519.x25519_unclamped_group x25519.x25519_base_unclamped_group x25519.clamped_chain_group
  x25519.clamped_chain_matches_chain x25519.clamped_chain_new_chain x25519.clamped_chain_blind_chain
