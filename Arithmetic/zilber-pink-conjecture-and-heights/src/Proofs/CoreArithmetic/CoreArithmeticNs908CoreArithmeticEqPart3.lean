module

public import Proofs.CoreArithmetic.CoreArithmeticNs908AbelianHeightsExists

@[expose] public section

noncomputable section

namespace Arithmetic2.E.CoreArithmeticNs908

def IsCoreArithmeticEqPred250 : Prop :=
  CoreArithmeticNs3744 ∧ EuclideanPlaneR2 ∧ IsCoreArithmeticLePred400 ∧ CoreArithmeticNs1616 ∧ PolynomialRingsNs526 ∧ IsLogPrimeCardExistsPred6 ∧ CoreArithmeticNs180 ∧ ArtinGaloisNs1956 ∧ ArtinGaloisNs2232 ∧ IsAbelianHeightsExistsPred2 ∧ cardSumZmodDef ∧ CombinatoricsGraphNs734 ∧ IsSqrtPrimeLePred

theorem core_arithmetic_eq_lem_1368 : IsCoreArithmeticEqPred3016 := fun h A P y w v e r b core_arithmetic_eq_lem_15176 hr hl hd => h _ (A.primeDef_126 P y) w v e r b core_arithmetic_eq_lem_15176 hr hl hd

theorem core_arithmetic_prop_lem_2360 (e1 : CoreArithmeticNs3744) (e2 : EuclideanPlaneR2) (core_arithmetic_le_lem_4728 : IsCoreArithmeticLePred400) (abelianHeightsDef_260 : IsMatrixLinearEqPred1568) (mk : PolynomialRingsNs526) (abs_eq_lem_1284 : IsLogPrimeCardExistsPred6) (log_sum_prod_exists_lem : IsCoreArithmeticEqPred1496) (r1 : ArtinGaloisNs1956)
    (r2 : IsMatrixLinearEqPred1678) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (matrixDef_726 : cardSumZmodDef) (deriv_norm_integral_le_lem : IsCoreArithmeticEqPred2668) : IsCoreArithmeticEqPred250 :=
  have w := abelianHeightsDef_260 core_arithmetic_le_lem_4728
  have n := deriv_norm_integral_le_lem mvpoly_poly_eq_lem_1152 matrixDef_726
  ⟨e1, e2, core_arithmetic_le_lem_4728, w, mk, abs_eq_lem_1284, log_sum_prod_exists_lem mk core_arithmetic_le_lem_4728 w, r1, r2 r1, mvpoly_poly_eq_lem_1152, matrixDef_726, n, core_arithmetic_eq_lem_1368 n⟩

end Arithmetic2.E.CoreArithmeticNs908
