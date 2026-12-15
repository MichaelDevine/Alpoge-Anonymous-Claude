import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.ComplexAnalytic.CoefficientNormComplexAnalytic134

set_option autoImplicit false

open TensorProduct

namespace ProjectiveVarieties

theorem core_arithmetic_eq_lem_18740 : SmoothHypersurfaces.IsDerivNormExistsPred → IsAnalyticDerivSumExistsPred := by
  intro hF p k A _ _ _ _ _ δ φ v
  obtain ⟨t, ht⟩ := coefficientNorm.complex_analytic_eq_lem_98 k A
  obtain ⟨c, B, hB, h⟩ := hF ℂ (ℂ ⊗[k] A) t (fun z => (z : ℂ ⊗[k] A)) (∑ i, v i • coefficientNorm.complexAnalyticDef_134 (δ i))
    (by convert ht using 2; ext z; simp)
  set R : ℝ := 1 + ∑ i : t, ‖coefficientNorm.IsConvexMeasureExistsPred2 φ (i : ℂ ⊗[k] A)‖ with h_eq_hyp_7114
  have hs0 : 0 ≤ ∑ i : t, ‖coefficientNorm.IsConvexMeasureExistsPred2 φ (i : ℂ ⊗[k] A)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR : 1 ≤ R := le_add_of_nonneg_right hs0
  have hy : ∀ i : t, ‖coefficientNorm.IsConvexMeasureExistsPred2 φ (i : ℂ ⊗[k] A)‖ ≤ R := fun i =>
    le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun j : t => ‖coefficientNorm.IsConvexMeasureExistsPred2 φ (j : ℂ ⊗[k] A)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))
  obtain ⟨Φ', h0, hs⟩ := h (coefficientNorm.IsConvexMeasureExistsPred2 φ) R hR hy
  have hr : 0 < (B * R ^ c)⁻¹ := inv_pos.mpr (mul_pos hB (pow_pos (by linarith) c))
  refine ⟨(B * R ^ c)⁻¹, fun y => ((Φ' (y 0)).restrictScalars k).comp Algebra.TensorProduct.includeRight,
    hr, ?_, ?_⟩
  · ext x
    simp [h0, coefficientNorm.complex_analytic_eq_lem_632]
  · intro x
    have hg : ∀ s ∈ Metric.ball (0 : ℂ) (B * R ^ c)⁻¹,
        HasDerivAt (fun t => Φ' t (1 ⊗ₜ x)) (Φ' s ((∑ i, v i • coefficientNorm.complexAnalyticDef_134 (δ i)) (1 ⊗ₜ x))) s :=
      fun s hs' => (hs s hs').1 _
    obtain ⟨ha, hd⟩ := coefficientNorm.matrix_linear_eq_lem_10600 hg hr
    refine ⟨ha, hd.trans ?_⟩
    rw [h0]
    exact coefficientNorm.sum_eq_lem_64 δ v φ x

end ProjectiveVarieties
