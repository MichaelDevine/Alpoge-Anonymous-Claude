import Proofs.WittSubspace.AllDegreesFormAlgebraLiesOver2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.E.ConstantFamily
open ConvexMeasureNs826

namespace MatrixLinearNs406
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem matrix_linear_le_lem_1960 (h_step_hyp_45770 : CardStruct126) (h_step_hyp_50538 : ConvexMeasureStruct50) (h_step_hyp_37562 : ConvexMeasureStruct104) (S : ConvexMeasureNs860 dep) (hS : S.P.ε ≤ 1)
    {C₀ : ℝ} {t : ConvexMeasureNs106 dep → ℕ} (ht : S.GeneralPosition t C₀) {Z : S.Ω.Sub Unit}
    {b : Submodule (CoreArithmeticNs2718 S.p) (SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N)} (pair : IsWittSubspacePropPred28 S Z b) :
    (S.X.CoreArithmeticNs16 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      ConvexMeasureNs2062.convexMeasureDef_34 (S.submoduleDef_226 t Z) (S.submoduleDef_14 t b) ≤ max (absDef_34 (absDef dep) C₀) (coreArithmeticDef_554 (absDef dep) C₀) * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  rcases pair with ⟨y, T, Y, θ, hT, hY, rfl, rfl⟩ | pair
  · exact ⟨⟨le_sup_right, sup_le inf_le_left S.convex_measure_le_lem_1320⟩,
      (h_step_hyp_45770 dep C₀ S hS t ht y T Y θ hT hY).trans (matrix_linear_le_lem_984 S (le_max_left _ _))⟩
  · exact matrix_linear_le_of_submodule_lem_92 h_step_hyp_50538 h_step_hyp_37562 dep C₀ S hS t ht Z b pair

end MatrixLinearNs406

theorem matrix_linear_eq_lem_8918 : IsWittSubspaceEqPred894 := by
  intro h_step_hyp_29886 h_step_hyp_45770 h_step_hyp_50538 h_step_hyp_37562 h_step_hyp_9728 h_step_hyp_20552 ι _ _ dep S hS α Z b x y hx hy
  have hD : coreArithmeticDef_2894 (absDef dep) = 6 * max (max (max (absDef_34 (absDef dep) (coeff_eq_lem_2 (absDef dep))) (coreArithmeticDef_554 (absDef dep) (coeff_eq_lem_2 (absDef dep))))
      (coreArithmeticDef_1108 (absDef dep) (coeff_eq_lem_2 (absDef dep)))) (absDef_302 (absDef dep) (coeff_eq_lem_2 (absDef dep))) := rfl
  show _ ≤ coreArithmeticDef_2894 (absDef dep) * (absDef_456 x + absDef_456 y) * S.P.ε * S.X.convexMeasureDef_642 S.P
  rw [hD]
  set C := max (max (max (absDef_34 (absDef dep) (coeff_eq_lem_2 (absDef dep))) (coreArithmeticDef_554 (absDef dep) (coeff_eq_lem_2 (absDef dep))))
      (coreArithmeticDef_1108 (absDef dep) (coeff_eq_lem_2 (absDef dep)))) (absDef_302 (absDef dep) (coeff_eq_lem_2 (absDef dep)))
  obtain ⟨t, ht⟩ := h_step_hyp_29886 dep S hS
  have IsCardAbsSumLePred2 : ∀ a, IsWittSubspacePropPred28 S (Z a) (b a) → (S.X.CoreArithmeticNs16 S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      ConvexMeasureNs2062.convexMeasureDef_34 (S.submoduleDef_226 t (Z a)) (S.submoduleDef_14 t (b a)) ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := fun a pa =>
    have sum_ne_zero_of_abs_lem := MatrixLinearNs406.matrix_linear_le_lem_1960 h_step_hyp_45770 h_step_hyp_50538 h_step_hyp_37562 S hS ht pa
    ⟨sum_ne_zero_of_abs_lem.1, sum_ne_zero_of_abs_lem.2.trans (matrix_linear_le_lem_984 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have core_arithmetic_le_lem_5164 : ∀ Z', S.X.CoreArithmeticNs16 S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |matrixLinearDef_900 (S.submoduleDef_226 t Z') - (matrixLinearDef_900 Z' - matrixLinearDef_900 (S.X.CoreArithmeticNs16 S.P))| ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := fun Z' low high =>
    (h_step_hyp_9728 dep _ S hS t ht Z' low high).trans (matrix_linear_le_lem_984 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (h_step_hyp_20552 dep _ S hS t ht).trans (matrix_linear_le_lem_984 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P)
  have IsCombinatoricsGraphIffPred16 := abs_le_lem_294 (f := S.submoduleDef_226 t) (b := fun a => S.submoduleDef_14 t (b a)) (fun Z _ => S.convex_measure_eq_lem_7276 t Z) core_arithmetic_le_lem_5164
    (hx.mono fun a => IsCardAbsSumLePred2 a) (hy.mono fun a => IsCardAbsSumLePred2 a)
  have lin_indep_submodule_eq_of_finrank_lem_6 := finrank_abs_le_of_submodule_card_lem S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := (abs_nonneg _).trans lin_indep_submodule_eq_of_finrank_lem_6
  have size : (1 : ℝ) ≤ absDef_456 x + absDef_456 y := by exact_mod_cast (abs_exists_lem_324 x).trans (Nat.le_add_right ..)
  rw [S.matrix_linear_eq_of_submodule_lem_34] at IsCombinatoricsGraphIffPred16
  calc _ ≤ _ := abs_sub_le _ (finrankSubmoduleDef_6 (x.eval b) (y.eval b) * matrixLinearDef_900 (S.abelianHeightsDef_4 t)) _
    _ ≤ 5 * (absDef_456 x + absDef_456 y) * (C * S.P.ε * S.X.convexMeasureDef_642 S.P) + (absDef_456 x + absDef_456 y) * (C * S.P.ε * S.X.convexMeasureDef_642 S.P) :=
      add_le_add IsCombinatoricsGraphIffPred16 (lin_indep_submodule_eq_of_finrank_lem_6.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end Arithmetic2.AllDegreesForm
