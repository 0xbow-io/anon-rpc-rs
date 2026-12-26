/-
Compress_d undoes Decompress_d for every d the crate compresses with (FIPS 203 §4.2.1 states it
for d < 12), checked over every d-bit value. With the theorems that the code's compress and
decompress equal the specification's (`Encode*.lean`), this is the round trip of the code.
-/
import XwingMlkem.Spec.MlKem.Encode

open XwingMlkem.Spec.MlKem

namespace MlKemCrate

theorem compress_decompress_1 : ∀ y : Fin (2 ^ 1), Compress 1 (Decompress 1 y) = y := by decide
theorem compress_decompress_4 : ∀ y : Fin (2 ^ 4), Compress 4 (Decompress 4 y) = y := by decide
theorem compress_decompress_5 : ∀ y : Fin (2 ^ 5), Compress 5 (Decompress 5 y) = y := by decide
set_option maxRecDepth 20000 in
theorem compress_decompress_10 : ∀ y : Fin (2 ^ 10), Compress 10 (Decompress 10 y) = y := by
  decide
set_option maxRecDepth 20000 in
theorem compress_decompress_11 : ∀ y : Fin (2 ^ 11), Compress 11 (Decompress 11 y) = y := by
  decide

end MlKemCrate
