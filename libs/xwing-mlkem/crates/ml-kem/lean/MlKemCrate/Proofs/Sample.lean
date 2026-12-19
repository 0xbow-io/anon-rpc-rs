/-
The ML-KEM core's sampling (`src/mlkem/sample.rs`) against FIPS 203 §4.2.2, in parts:

- `Keccak.lean`: keccak-kmac's sponge at each rate and domain byte the crate uses is FIPS 202's
  SHAKE128, SHAKE256, SHA3-256 or SHA3-512, from that crate's proofs.
- `SampleHash.lean`: an XOF's shorter output is a prefix of its longer one.
- `SampleCbd.lean`: `cbd2` is `SamplePolyCBD_2` of the first 128 bytes it reads (`cbd2_spec`).
- `SamplePrf.lean`: `prf_cbd2`, `prf_cbd2_x2` and `noise_vectors` are `SamplePolyCBD_2(PRF_2)`
  for the nonces they use.
- `SampleNtt.lean` and `SampleNttX2.lean`: `rejection_fill`, `sample_ntt` and `sample_ntt_x2`
  against `SampleNTT`, split on whether 280 passes of Algorithm 7's loop fill the polynomial.
-/
import MlKemCrate.Proofs.SamplePrf
import MlKemCrate.Proofs.SampleNttX2

namespace MlKemCrate
end MlKemCrate
