import EccP384.Proofs.BaseEntry

namespace EccP384.BaseTable

/-- Row 3 of the comb table is the specification's multiples `(j + 1) 2^(56 * 3) G`. -/
theorem row3 : ∀ j < entries, EntryOk 3 j := by
  decide +kernel

end EccP384.BaseTable
