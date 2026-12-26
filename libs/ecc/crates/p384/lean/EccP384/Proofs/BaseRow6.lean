import EccP384.Proofs.BaseEntry

namespace EccP384.BaseTable

/-- Row 6 of the comb table is the specification's multiples `(j + 1) 2^(56 * 6) G`. -/
theorem row6 : ∀ j < entries, EntryOk 6 j := by
  decide +kernel

end EccP384.BaseTable
