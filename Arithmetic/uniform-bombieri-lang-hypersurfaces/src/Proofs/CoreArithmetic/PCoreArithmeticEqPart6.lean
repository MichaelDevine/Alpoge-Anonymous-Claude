import Proofs.PolynomialRings.PPolynomialRingsIff
import Proofs.PolynomialRings.PProdExists
set_option autoImplicit false

namespace UniformPoints2.MatrixLinearNs142.P

theorem core_arithmetic_eq_lem_18910 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (deriv_sum_eq_of_coeff_lem : UniformBounds.IsAnalyticDerivExistsPred) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) : UniformPoints2.P.IsValProdIffPred := by
  intro k K _ _ _ _ _ σ _ _ z D f μ O h D' m g e o f' hh e0
  exact prod_exists_of_val_lem matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 deriv_sum_eq_of_coeff_lem val_exists_lem_172 f (UniformPoints2.P.IsPolynomialRingsIffPred48 O) (fun _ _ _ u q => val_abs_ne_zero_lem_2 u q) (abs_le_lem_468 m (μ O)) g o f' hh e0
end UniformPoints2.MatrixLinearNs142.P
