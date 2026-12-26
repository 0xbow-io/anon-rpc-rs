/-
The ML-KEM core's number-theoretic transforms (`src/mlkem/poly.rs`) against FIPS 203 §4.3, in parts:

- `NttSpec.lean`: `NTT` and `NTTInv` as seven layers each, coefficient by coefficient
  (`NTT_layers`, `NTTInv_layers`).
- `NttFwd.lean`: `ntt_layer` is one forward layer and `ntt` is `NTT`, outputs in `(-8q, 8q)`
  (`ntt_spec`).
- `NttInv.lean`: `invntt_layer` is one inverse layer and `invntt_tomont` is `NTTInv` times `2^16`,
  outputs in `(-q, q)` (`invntt_tomont_spec`).
-/
import MlKemCrate.Proofs.NttFwd
import MlKemCrate.Proofs.NttInv

namespace MlKemCrate
end MlKemCrate
