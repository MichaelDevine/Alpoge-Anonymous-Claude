import Proofs.PolynomialRings.YArtinGaloisNs2734
import Proofs.PolynomialRings.WMvpolyPolyTot
import Proofs.MatrixLinear.YInjAbsLe
set_option autoImplicit false

namespace UniformPoints2.MatrixLinearNs2804.Y
open UniformPoints2.W UniformPoints2.PolynomialRingsNs1966.W

theorem core_arithmetic_eq_lem_25576 (s : ℕ) : AbelianHeightsNs314 7 300 s (matrixLinearDef_936 s) := by
  have u : AbelianHeightsNs314 7 189 s (MatrixLinearNs2212.U 9 s) := polynomial_rings_le_lem_1670 9 s
  have d : AbelianHeightsNs314 7 190 s (MatrixLinearNs2212.U 9 s * MatrixLinearNs2212.U 9 s) := .mul u u
  have a : AbelianHeightsNs314 7 193 s (2 * (MatrixLinearNs2212.U 9 s * MatrixLinearNs2212.U 9 s + 1) ^ s) := .mul .abelian_heights_le_lem_14 (.pow (.computable_eq_lem_30 d) .coreArithmeticDef_56)
  have b : AbelianHeightsNs314 7 193 s (s * (MatrixLinearNs2212.U 9 s * MatrixLinearNs2212.U 9 s)) := (AbelianHeightsNs314.mul .coreArithmeticDef_56 d).mono
  have c : AbelianHeightsNs314 7 194 s (2 * s) := .mul .abelian_heights_le_lem_14 .coreArithmeticDef_56
  exact (AbelianHeightsNs314.matrix_linear_exists_lem_20 (polynomial_rings_le_lem_1670 1 _) (.computable_eq_lem_30 (.add (.add a b) c))).mono
theorem core_arithmetic_le_lem_5082 (s : ℕ) : sum_eq_lem_26 s ≤ SchemesCurvesNs264 7 (100 ^ 3) s := by
  have a : AbelianHeightsNs314 7 900 s (MatrixLinearNs2212.U 10 (matrixLinearDef_936 s)) := (AbelianHeightsNs314.matrix_linear_exists_lem_20 (polynomial_rings_le_lem_1670 10 _) (core_arithmetic_eq_lem_25576 s)).mono
  have b : AbelianHeightsNs314 7 900 s (MatrixLinearNs2212.U 9 (matrixLinearDef_936 s)) := (AbelianHeightsNs314.matrix_linear_exists_lem_20 (polynomial_rings_le_lem_1670 9 _) (core_arithmetic_eq_lem_25576 s)).mono
  have c : AbelianHeightsNs314 7 901 s (MatrixLinearNs2212.U 27 (matrixLinearDef_936 s)) := (AbelianHeightsNs314.matrix_linear_exists_lem_20 (polynomial_rings_le_lem_1670 27 _) (core_arithmetic_eq_lem_25576 s)).mono
  exact (AbelianHeightsNs314.matrix_linear_exists_lem_20 (polynomial_rings_le_lem_1670 1 _) (.computable_eq_lem_30 (.add c (.mul a b)))).mono

theorem convexMeasureDef_422 (matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2212.IsMvpolyPolyDerivIffPred2) (matrixMatrixDef_114 : MatrixLinearNs2212.MatrixLinearNs502) (h_step_hyp_17284 : MatrixLinearNs2212.IsIdealSubmodulePrimeExistsPred) : UniformPoints2.Y.IsFinrankEqPred26 :=
  ⟨sum_eq_lem_26, core_arithmetic_le_lem_5082, fun _ _ _ _ _ _ _ _ _ _ S κ c h _ hq => ideal_exists_of_prime_lem matrix_linear_eq_of_mvpoly_poly_lem_274 matrixMatrixDef_114 h_step_hyp_17284 S κ c h hq⟩
end UniformPoints2.MatrixLinearNs2804.Y
