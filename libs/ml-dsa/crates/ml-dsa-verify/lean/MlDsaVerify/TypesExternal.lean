/-
The keccak-kmac types the extraction reaches come from that crate's own extraction
(`KeccakKmac.Types`, in libs/keccak/lean/kmac), where its proofs are stated.
-/
module
public import Aeneas
public import KeccakKmac.Types
-- Only for its instance names. Aeneas's `discriminant` attribute names `KeyError`'s instance
-- `instDiscriminantKeyErrorIsize` in the root namespace in every crate, and Lean picks a fresh
-- name when one exists, so this import keeps ml-dsa-verify's distinct from rsa-verify's and lets a
-- package import both extractions.
public import RsaVerify.Types
@[expose] public section
