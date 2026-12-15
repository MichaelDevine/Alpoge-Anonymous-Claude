import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs330
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

theorem core_arithmetic_eq_lem_4400 : IsCoreArithmeticEqPred2720 := by
  intro _ _ hT
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := hT S Z _ y e p m h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  have h1 := hq P hP h_le_hyp_15198 E hE
  have hm : (S.ζ P E a).integrable_integral_eq_of_tendsto_lem = 0 := (S.convex_measure_prop_lem_1608 P hP).mean E a hE.1
  have hc : (S.ζ P E a).matrix_linear_eq_lem_3254 = S.ζ P E a := by
    simp only [FilteredRingGrading.matrix_linear_eq_lem_3254, hm, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]
  dsimp only at h1 ⊢
  rwa [hc] at h1

theorem core_arithmetic_eq_lem_23188 : IsCoreArithmeticEqPred2514 := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hComp, -, -,
      -⟩ := hV
  intro A d n S σ _ _ τ _ _ i Z a y e p m h ha
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  have h_exp_le_hyp_114 := hComp _ Z E p hE i
  have h1 := hq P hP h_le_hyp_15198 (E ∘ i) h_exp_le_hyp_114
  dsimp only at h1 ⊢
  rwa [(S.convex_measure_prop_lem_1608 P hP).sub E i a hE.1 ha]

theorem core_arithmetic_eq_lem_2190 : IsCoreArithmeticEqPred1372 := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m ξ h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  have h1 := hq P hP h_le_hyp_15198 E hE
  dsimp only at h1 ⊢
  rw [MatrixLinearNs110.convex_measure_eq_lem_6320, (S.convex_measure_prop_lem_1608 P hP).smul E ξ a hE.1, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact mul_le_mul_of_nonneg_left h1 ξ.coe_nonneg

theorem core_arithmetic_eq_lem_14894 : IsCoreArithmeticEqPred156 := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  have h1 := hq P hP h_le_hyp_15198 E hE
  have h2 := S.sum_ne_zero_of_abs_lem P hP E a hE.1
  dsimp only at h1 ⊢
  calc dist (A.primeDef_126 P y) (S.ζ' P E a)
      ≤ dist (A.primeDef_126 P y) (S.ζ P E a) + dist (S.ζ P E a) (S.ζ' P E a) := dist_triangle _ _ _
    _ ≤ e + S.zmodDef_180 * ∑ x, (a x : ℝ) := by rw [dist_comm (S.ζ P E a)]; linarith

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs330
