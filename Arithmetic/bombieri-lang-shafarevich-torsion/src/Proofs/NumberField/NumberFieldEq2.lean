import Proofs.NumberField.NumberFieldEq
import Proofs.NumberField.NumberFieldSubgroupNorm

namespace AuxNs372.AuxNs119

open NumberField AuxNs1944
variable {K : AuxStruct297} [NumberField K] {w : AuxNs5604 K}

theorem aux_eq_lem_4481 (E : AuxNs79 w) {N : ℕ} (hw : ¬ aux_sym_4569 w N) {g : AuxNs181 K} (hg : E.AuxNs3849 g) {z : aux_sym_4014}
    (hz : z ^ N = 1) : g.1 z = z := by
  simpa using aux_eq_lem_3630 E hw hg hz

end AuxNs372.AuxNs119
