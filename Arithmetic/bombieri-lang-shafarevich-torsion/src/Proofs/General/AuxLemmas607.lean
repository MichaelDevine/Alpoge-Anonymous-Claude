import Proofs.Measure.MeasureIntegralMatrix11
import Proofs.Matrix.MatrixDetComplexLe3

set_option autoImplicit false

noncomputable section

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_30344 : AuxStruct51 → detComplexDerivDef_8 := by
  intro h n V _ _ _ G
  exact ⟨AuxNs382.bound G h.aux_sym_4746 h.G2 h.aux_sym_2249 h.aux_sym_6404, fun τ W w W' φ u y hτ hφ hu h0 =>
    AuxNs382.deriv_eq_zero_of_complex_lem_3 G h.aux_sym_2105 h.aux_sym_8878 h.aux_sym_10280 h.E2 hτ h.G2 hφ hu h0⟩

end aux_sym_7646.aux_sym_8701
