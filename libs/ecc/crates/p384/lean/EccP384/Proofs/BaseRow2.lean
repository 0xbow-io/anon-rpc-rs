import EccP384.Proofs.BaseEntry

namespace EccP384.BaseTable

/-- Row 2 of the comb table is the specification's multiples `(j + 1) 2^(56 * 2) G`. -/
theorem row2 : ∀ j < entries, EntryOk 2 j := by
  decide +kernel

end EccP384.BaseTable
