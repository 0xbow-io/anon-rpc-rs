import EccP384.Proofs.BaseEntry

namespace EccP384.BaseTable

/-- Row 1 of the comb table is the specification's multiples `(j + 1) 2^(56 * 1) G`. -/
theorem row1 : ∀ j < entries, EntryOk 1 j := by
  decide +kernel

end EccP384.BaseTable
