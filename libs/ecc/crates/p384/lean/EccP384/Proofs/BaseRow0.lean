import EccP384.Proofs.BaseEntry

namespace EccP384.BaseTable

/-- Row 0 of the comb table is the specification's multiples `(j + 1) 2^(56 * 0) G`. -/
theorem row0 : ∀ j < entries, EntryOk 0 j := by
  decide +kernel

end EccP384.BaseTable
