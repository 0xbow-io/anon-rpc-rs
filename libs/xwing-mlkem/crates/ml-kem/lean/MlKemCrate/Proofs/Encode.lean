/-
Proofs that the byte encodings and compression of the ML-KEM core, `src/mlkem/encode.rs`, meet
FIPS 203 `ByteEncode`, `ByteDecode`, `Compress` and `Decompress`. The statements relate output
bytes through `specBytes` and polynomials through `polyOf`, the views `Common` defines, and carry
the input ranges the Rust states. The proofs are split by subject:

- `EncodeSpec`: bit-level forms of the specification's encoders and decoders.
- `EncodeScalar`: the scalar compression and decompression formulas.
- `EncodeWords`: `put`, `get` and their wide forms, and the packing invariants.
- `Encode12`: `encode12_at`, `decode12_at` and `is_reduced12`.
- `EncodeCompress`, `EncodeDecompress`: the public compressors and decompressors.
- `EncodeSqueeze`, `EncodeSecret`: `word16`, `squeeze` and the secret-input compressors.
-/
import MlKemCrate.Proofs.EncodeSpec
import MlKemCrate.Proofs.EncodeScalar
import MlKemCrate.Proofs.EncodeWords
import MlKemCrate.Proofs.Encode12
import MlKemCrate.Proofs.EncodeCompress
import MlKemCrate.Proofs.EncodeDecompress
import MlKemCrate.Proofs.EncodeSqueeze
import MlKemCrate.Proofs.EncodeSecret
