import EccP384.Proofs.BaseEntry

namespace EccP384.BaseTable

/-- Row 5 of the comb table is the specification's multiples `(j + 1) 2^(56 * 5) G`. -/
theorem row5 : ∀ j < entries, EntryOk 5 j := by
  decide +kernel

end EccP384.BaseTable
