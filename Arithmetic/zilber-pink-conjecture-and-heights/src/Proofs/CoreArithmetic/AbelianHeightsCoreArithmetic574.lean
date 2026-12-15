module
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic3864
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart32
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart18
public import Proofs.CoreArithmetic.AbelianHeightsMatrix752Part2
public import Proofs.WittSubspace.AbelianHeightsMatrixSum4
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart5
public import Proofs.CoreArithmetic.AbelianHeightsMatrix548Part2
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart48
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart54
public import Proofs.MatrixLinear.AbelianHeightsSumEq456
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart30
public import Proofs.CoreArithmetic.AbelianHeightsMatrix520Part2
public import Proofs.MatrixLinear.AbelianHeightsSum390
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyEqPart10
public import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix292Part2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_prop_lem_574 (h_step_hyp_5954 : IsMvpolyPolyMatrixExistsPred56)
    (hBD : IsMvpolyPolyWeightedHomogExistsPred6) (h_step_hyp_17834 : IsMatrixExistsPred238) (h_step_hyp_26088 : IsMatrixExistsPred10)
    (h_le_hyp_5604 : IsMatrixNeZeroPred4) (h_step_hyp_60528 : IsLinIndepMatrixDerivLtPred)
    (h_step_hyp_9132 : IsMvpolyPolyMatrixExistsPred148) (h_step_hyp_41788 : IsMatrixLinearExistsPred394)
    (h_step_hyp_5758 : IsPolynomialRingsExistsPred380) : IsPolynomialRingsExistsPred408 :=
  core_arithmetic_prop_lem_3864 core_arithmetic_eq_lem_1334 core_arithmetic_lt_lem_910
    core_arithmetic_eq_lem_4920 polynomial_rings_eq_lem_6508
    core_arithmetic_eq_lem_11492 core_arithmetic_eq_lem_2438 matrix_linear_eq_lem_6956
    core_arithmetic_eq_lem_15742 core_arithmetic_le_lem_5238
    polynomial_rings_eq_lem_6032 matrix_linear_eq_lem_10458 hBD matrix_linear_ne_zero_lem_318 h_step_hyp_5954
    h_step_hyp_17834 h_step_hyp_26088 h_le_hyp_5604 h_step_hyp_60528 h_step_hyp_9132 h_step_hyp_41788 h_step_hyp_5758

theorem core_arithmetic_prop_lem_994 (h_step_hyp_5954 : IsMvpolyPolyMatrixExistsPred56)
    (h_step_hyp_56438 : IsMvpolyPolyWeightedHomogExistsPred38) (hCD : IsMvpolyPolyWeightedHomogExistsPred28)
    (h_step_hyp_17834 : IsMatrixExistsPred238) (h_step_hyp_26088 : IsMatrixExistsPred10)
    (h_le_hyp_5604 : IsMatrixNeZeroPred4) (h_step_hyp_60528 : IsLinIndepMatrixDerivLtPred)
    (h_step_hyp_9132 : IsMvpolyPolyMatrixExistsPred148) (h_step_hyp_41788 : IsMatrixLinearExistsPred394)
    (h_step_hyp_5758 : IsPolynomialRingsExistsPred380) : IsPolynomialRingsExistsPred408 :=
  core_arithmetic_prop_lem_574 h_step_hyp_5954
    (matrix_linear_eq_lem_13038 h_step_hyp_56438 witt_subspace_eq_lem_2276 hCD) h_step_hyp_17834 h_step_hyp_26088 h_le_hyp_5604 h_step_hyp_60528
    h_step_hyp_9132 h_step_hyp_41788 h_step_hyp_5758

end Arithmetic2.AbelianHeights
