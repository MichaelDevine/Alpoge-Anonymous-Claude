import Proofs.NumberField.NumberFieldIdealPrime
import Proofs.NumberField.NumberFieldMvpolyMatrix6

namespace aux_sym_5167.E.AuxNs377
open aux_sym_5167 aux_sym_5167.aux_sym_349

theorem aux_lem_22648 : auxDef_5866 := by
  intro d ε A A' h hA F _ _ hF x h0 h1
  have h2 := hA F hF x h0 h1
  have h3 := aux_le_lem_4573 F
  unfold aux_sym_7133 at h3
  have h4 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)|)
  linarith

end aux_sym_5167.E.AuxNs377
