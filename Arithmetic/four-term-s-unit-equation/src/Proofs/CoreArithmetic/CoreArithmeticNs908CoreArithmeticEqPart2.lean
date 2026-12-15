module

public import Proofs.CoreArithmetic.CoreArithmeticNs908CoreArithmeticNs918

@[expose] public section

noncomputable section

namespace Arithmetic2.E.CoreArithmeticNs908

def IsCoreArithmeticEqPred1848 : Prop :=
  CoreArithmeticNs3744 ∧ EuclideanPlaneR2 ∧ IsCoreArithmeticLePred400 ∧ CoreArithmeticNs1616 ∧ PolynomialRingsNs526 ∧ IsLogPrimeCardExistsPred6 ∧ CoreArithmeticNs180 ∧ ArtinGaloisNs1956 ∧ ArtinGaloisNs2232 ∧ CoreArithmeticNs918 ∧ IsAbelianHeightsExistsPred2 ∧ cardSumZmodDef ∧ CombinatoricsGraphNs734 ∧ IsSqrtPrimeLePred

def IsCoreArithmeticEqPred782 : Prop := PolynomialRingsNs606 ∧ IsLogLePred6 ∧ CoreArithmeticNs2568 ∧ IsTendstoNeZeroPred2 ∧ IsLogSumLePred8 ∧ IsLogSqrtSumLePred ∧ MatrixLinearNs126 ∧ ConvexMeasureNs670 ∧ CoreArithmeticNs3368

theorem core_arithmetic_eq_lem_25662 : IsCoreArithmeticEqPred3016 := fun h A P y w v e r b core_arithmetic_eq_lem_15176 hr hl hd => h _ (A.primeDef_126 P y) w v e r b core_arithmetic_eq_lem_15176 hr hl hd

theorem core_arithmetic_prop_lem_522 (e1 : CoreArithmeticNs3744) (e2 : EuclideanPlaneR2) (core_arithmetic_le_lem_4728 : IsCoreArithmeticLePred400) (abelianHeightsDef_260 : IsMatrixLinearEqPred1568) (mk : PolynomialRingsNs526) (abs_eq_lem_1284 : IsLogPrimeCardExistsPred6) (log_sum_prod_exists_lem : IsCoreArithmeticEqPred1496) (r1 : ArtinGaloisNs1956)
    (r2 : IsMatrixLinearEqPred1678) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (matrixDef_726 : cardSumZmodDef) (deriv_norm_integral_le_lem : IsCoreArithmeticEqPred2668) : IsCoreArithmeticEqPred1848 :=
  have w := abelianHeightsDef_260 core_arithmetic_le_lem_4728
  have n := deriv_norm_integral_le_lem mvpoly_poly_eq_lem_1152 matrixDef_726
  have m := log_sum_prod_exists_lem mk core_arithmetic_le_lem_4728 w
  have r := r2 r1
  ⟨e1, e2, core_arithmetic_le_lem_4728, w, mk, abs_eq_lem_1284, m, r1, r, core_arithmetic_prop_of_matrix_lem_116 r m, mvpoly_poly_eq_lem_1152, matrixDef_726, n, core_arithmetic_eq_lem_25662 n⟩

theorem core_arithmetic_eq_lem_11960 (matrix_linear_eq_lem_9940 : PolynomialRingsNs606) (h_sum_hyp_146 : IsLogLePred6) (matrix_linear_eq_lem_662 : CoreArithmeticNs2568) (cs : IsTendstoNeZeroPred2) (cg : IsLogSumLePred8) (cc : IsCoreArithmeticEqPred1254) (wf : MatrixLinearNs126) (wd : ConvexMeasureNs670) (IsFinrankHasSumSumExistsPred : CoreArithmeticNs3368) : IsCoreArithmeticEqPred782 :=
  ⟨matrix_linear_eq_lem_9940, h_sum_hyp_146, matrix_linear_eq_lem_662, cs, cg, cc cs cg, wf, wd, IsFinrankHasSumSumExistsPred⟩

end Arithmetic2.E.CoreArithmeticNs908
