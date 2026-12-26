import EccP384.Proofs.BaseEntry

namespace EccP384.BaseTable

/-- Row 4 of the comb table is the specification's multiples `(j + 1) 2^(56 * 4) G`. -/
theorem row4 : ∀ j < entries, EntryOk 4 j := by
  decide +kernel

end EccP384.BaseTable
