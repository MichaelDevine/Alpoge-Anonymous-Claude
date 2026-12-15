import Proofs.CoreArithmetic.CoreArithmeticNs186DiffOnDiff
import Proofs.MatrixLinear.MatrixLinearNs1612SumExists188
import Proofs.ComplexAnalytic.ComplexAnalyticNs76MvpolyPolyIdeal
import Proofs.ArtinGalois.MatrixLinearNs1050TotDegLe

set_option autoImplicit false
namespace PureShimuraBounds.CoreArithmeticNs3718.CoreArithmeticNs186
open CoreArithmeticNs2088
theorem core_arithmetic_eq_lem_18322 (o : SchemesCurvesNs36) (F : ℕ → ℕ) (ok : ArtinGaloisStruct214 F) (al : PolynomialRingsNs1402.CardNcardAbsStruct2 F) (lv : WittSubspaceNs138) : IsCoreArithmeticExistsPred456 := core_arithmetic_eq_lem_930 o (ComplexAnalyticNs76.IsCoreArithmeticEqPred2 (core_arithmetic_eq_lem_21152 o))
  (MatrixLinearNs1612.abs_mem_lem_350 (core_arithmetic_eq_lem_7528 o) (core_arithmetic_eq_lem_16498 o) (core_arithmetic_eq_lem_19040 o))
  (MatrixLinearNs1612.artin_galois_eq_lem_2332 (core_arithmetic_eq_lem_7528 o) (diff_on_diff_exists_of_poly_lem o) (core_arithmetic_eq_lem_9182 o) PolynomialRingsNs2102.CoreArithmeticNs2366.sym PolynomialRingsNs2102.ArtinGaloisNs188.deriv_sum_eq_of_coeff_lem PolynomialRingsNs2102.CoreArithmeticNs3976.mvpoly_poly_log_height_le_lem_8)
  (MatrixLinearNs1050.fin (core_arithmetic_eq_lem_19040 o) (core_arithmetic_eq_lem_22304 o) (core_arithmetic_eq_lem_12524 o) (core_arithmetic_eq_lem_18500 o) (AbelianHeightsNs516.deriv_norm_integral_le_lem o) (core_arithmetic_eq_lem_14176 o)) F ok al lv
end PureShimuraBounds.CoreArithmeticNs3718.CoreArithmeticNs186
