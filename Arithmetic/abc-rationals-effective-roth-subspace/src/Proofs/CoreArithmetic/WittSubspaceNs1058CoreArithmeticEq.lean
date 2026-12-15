import Proofs.CoreArithmetic.WittSubspaceNs1058Part2

namespace ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
open Arithmetic2

theorem core_arithmetic_eq_lem_688 : IsCoreArithmeticLePred388 := by
  intro exp_eventually_lem_18 par cert h_step_hyp_14132 B hB j hj
  obtain ⟨abelian_heights_eq_lem_3072, hunit, hsize, h_eq_hyp_5212⟩ := par j hj
  have h_lin_indep_not_hyp : 1 ≤ depth j := Nat.one_le_two_pow
  have hT : (0 : ℝ) < 20 * (tensor_liouville_prop_lem_2 j : ℝ) / Real.log 2 := by
    have : (1000 : ℝ) ≤ tensor_liouville_prop_lem_2 j := by exact_mod_cast hunit
    exact div_pos (by linarith) (Real.log_pos one_lt_two)
  have h_eq_hyp_6184 : ArtinGaloisNs2698 (coreArithmeticDef_80 j) (depth j) (coreArithmeticDef_630 j) (coreArithmeticDef_1962 j)
      (PolynomialRingsNs1992.polynomialRingsDef_1092 2 (depth j) (coreArithmeticDef_1962 j)) :=
    cert _ _ _ (5 * tensor_liouville_prop_lem_2 j) _ _ hT h_lin_indep_not_hyp (by omega) (by unfold coreArithmeticDef_1962; omega)
      (exp_eventually_lem_18 (coreArithmeticDef_376 j) (tensor_liouville_prop_lem_2 j) hunit)
  have h_eq_hyp_5490 := hB (MatrixLinearStruct354 (coreArithmeticDef_80 j)) (Fin 3) (Place (coreArithmeticDef_80 j)) (depth j + 1) 2
    (3 * coreArithmeticDef_80 j + 5) (size j)
    (by simp [Fintype.card_sum, Fintype.card_prod]; omega)
    (by simp)
    (by simp [Fintype.card_sum, Fintype.card_prod])
    (by omega) hsize (by omega) h_eq_hyp_5212 (by omega)
  refine h_step_hyp_14132 j (coreArithmeticDef_80 j) (depth j) (coreArithmeticDef_630 j) (coreArithmeticDef_1962 j) _ (size j) _ (by omega)
    (by unfold coreArithmeticDef_80; omega) h_lin_indep_not_hyp (by unfold coreArithmeticDef_1962; omega) abelian_heights_eq_lem_3072 le_rfl
    (by unfold abelianHeightsDef_622; omega) h_eq_hyp_6184 ?_
  exact PolynomialRingsNs32.mono h_eq_hyp_5490 (by unfold abelianHeightsDef_622; omega) (by unfold abelianHeightsDef_622; omega)

end ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
