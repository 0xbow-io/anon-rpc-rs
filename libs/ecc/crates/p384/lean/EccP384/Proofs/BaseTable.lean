import EccP384.Proofs.BaseRow0
import EccP384.Proofs.BaseRow1
import EccP384.Proofs.BaseRow2
import EccP384.Proofs.BaseRow3
import EccP384.Proofs.BaseRow4
import EccP384.Proofs.BaseRow5
import EccP384.Proofs.BaseRow6

/-!
# The comb table, every entry

The table hypothesis, discharged: every entry of `src/base_table/data.rs` (as
`EccP384.BaseTable.basePoints`) is the specification's `(j + 1) 2^(56 i) G`. Each row is a kernel
evaluation in its own module, so a check recompiles only a changed row.
-/

namespace EccP384.BaseTable

/-- Entry `j` of row `i` is `(j + 1) 2^(56 i) G` with canonical coordinates, for every entry. -/
theorem basePoints_spec : ∀ i < rows, ∀ j < entries, EntryOk i j := by
  intro i hi
  have : i < 7 := hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · omega

end EccP384.BaseTable
