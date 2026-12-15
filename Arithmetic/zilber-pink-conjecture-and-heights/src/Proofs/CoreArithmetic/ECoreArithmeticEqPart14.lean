import Proofs.CoreArithmetic.ECoreArithmeticLePart3

noncomputable section
namespace Arithmetic2.E
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786

theorem core_arithmetic_eq_lem_11068 (hE : IsLogEqPred12) (hL : IsLogLePred76) (hA : IsLogLePred34) : IsAbsExistsPred22 := by
  intro A d c₀ M hc hM n J matrix_eq_zero_lem_168
  obtain ⟨h0, h1, h2, h3⟩ := hA M n J matrix_eq_zero_lem_168
  have m1 : n ≤ coreArithmeticDef_1512 M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have log_sum_prod_exists_lem : 10 ≤ coreArithmeticDef_1512 M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have abelian_heights_eq_lem_2914 : M ≤ coreArithmeticDef_1512 M n := le_max_right _ _
  have val_fld_1812 : (2 : ℝ) ≤ (coreArithmeticDef_1512 M n : ℝ) := by exact_mod_cast (show 2 ≤ coreArithmeticDef_1512 M n by omega)
  have val_fld_5106 : c₀ ≤ (coreArithmeticDef_1512 M n : ℝ) := hM.trans (by exact_mod_cast abelian_heights_eq_lem_2914)
  have lifts := hL d c₀ hc n 10 (coreArithmeticDef_1512 M n) (combinatoricsGraphDef_180 M n) (coreArithmeticDef_1054 n) 2 J le_rfl m1 log_sum_prod_exists_lem val_fld_1812 val_fld_5106 le_rfl le_rfl h1 h2
  obtain ⟨W, hW, hb, hC, hc'⟩ := hE d c₀ n (combinatoricsGraphDef_180 M n) (coreArithmeticDef_1114 M n) J hc (h3 c₀ hM) lifts
  refine ⟨W, hW, hc', hb, hC, ?_⟩
  show MatrixLinearNs2180 ≤ Real.log W.J
  rw [hW]
  exact h0

theorem core_arithmetic_prop_lem_1036 (h : IsCoreArithmeticEqPred2386) (i : IsCoreArithmeticEqPred546) (ii : IsCoreArithmeticEqPred1388) (h_step_hyp_10472 : IsCoreArithmeticEqPred1096) (core_arithmetic_iff_lem_206 : IsSumZmodLePred2) (k : IsCoreArithmeticLePred208)
    (w : IsCoreArithmeticLePred274) (l : IsPrimeExistsPred92) (c : IsPrimeSumNePred) : IsCardExistsPred56 :=
  h (i w) (ii l) (h_step_hyp_10472 c) core_arithmetic_iff_lem_206 k

theorem core_arithmetic_prop_lem_2894 (mvpoly_poly_eq_lem_1986 : IsCoreArithmeticLePred168) (polynomial_rings_eq_lem_4406 : IsCoreArithmeticLePred312) (polynomial_rings_eq_lem_3516 : IsCoreArithmeticLePred234) (polynomial_rings_exists_lem_690 : IsCoreArithmeticLePred248) (core_arithmetic_le_lem_4402 : IsCoreArithmeticLePred420) (val_fld_2500 : IsCoreArithmeticLePred98) (val_fld_2352 : CardSumStruct4)
    (m1 : IsPrimeLePred84) (log_sum_prod_exists_lem : IsPrimeEqPred62) (abelian_heights_eq_lem_2914 : IsPrimeCardMemPred) (val_fld_1812 : IsPrimeCardExistsPred16) (val_fld_5106 : IsPrimeMemPred12) (val_fld_2816 : IsLogPrimeSumLePred8)
    (val_fld_4138 : IsExpPrimeAbsNeZeroPred) (abelianHeightsDef_260 : IsLogEqPred12) (complexAnalyticDef_38 : IsLogLePred76) (complexAnalyticDef_128 : IsLogLePred34) (convexMeasureDef_642 : IsCoreArithmeticEqPred2386) (l1 : IsPrimeExistsPred92)
    (sqrtNormIntegralDef : IsPrimeSumNePred) (core_arithmetic_le_lem_1308 : IsCoreArithmeticLePred274) (core_arithmetic_le_lem_2090 : IsCoreArithmeticLePred208) (e1 : IsCoreArithmeticEqPred546) (e2 : IsCoreArithmeticEqPred1388) (matrix_linear_eq_lem_9940 : IsCoreArithmeticEqPred1096) (matrix_linear_eq_lem_662 : IsSumZmodLePred2)
    (deriv_norm_integral_le_lem : IsCoreArithmeticLePred220) : IsCoreArithmeticEqPred1778 :=
  ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106, val_fld_2816, val_fld_4138, core_arithmetic_eq_lem_11068 abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128, core_arithmetic_prop_lem_1036 convexMeasureDef_642 e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_1308 l1 sqrtNormIntegralDef, deriv_norm_integral_le_lem⟩

end Arithmetic2.E
