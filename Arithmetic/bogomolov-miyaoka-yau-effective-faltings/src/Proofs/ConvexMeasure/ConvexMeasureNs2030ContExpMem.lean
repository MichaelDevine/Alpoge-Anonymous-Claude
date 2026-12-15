import Proofs.ConvexMeasure.ConvexMeasureNs2030AbsMem94

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs2030
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {Y Z : MatrixLinearNs626 X n} {J f : X → ℂ} {φ : X → ℝ}

omit [TopologicalSpace X] in
private theorem cont_exp_mem_lem {A B : Set X} {x : X} (hx : x ∈ A \ (A \ B)) : x ∈ B := by
  by_contra hB
  exact hx.2 ⟨hx.1, hB⟩

private theorem cont_exp_eq_lem {A : Set X} (hφ : ContinuousOn φ A) :
    ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) A :=
  ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.neg)

private theorem ConvexMeasureNs114.exp_norm_eq_of_cont_lem (sh : IsMvpolyPolyDerivNeZeroPred) (h : ConvexMeasureNs114 Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : Z.ComplexAnalyticNs154 f) : Z.mass_2 (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      Y.mass_2 fun x => ‖f x * J x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) := by
  have hc : ContinuousOn f Z.Ω := (sh n X Z h.right).2.2.2.2.2.1 f hf
  have hg : ContinuousOn (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) Z.Ω :=
    ((ENNReal.continuous_pow 2).comp_continuousOn hc.enorm).ennreal_mul (cont_exp_eq_lem (hφ.mono h.matrix_linear_eq_lem_108))
      (fun _ _ => Or.inr ENNReal.ofReal_ne_top) fun _ _ => Or.inr (ENNReal.pow_ne_top enorm_ne_top)
  rw [h.sum_mem_lem_2074 _ hg]
  refine core_arithmetic_eq_lem_23912 fun x _ => ?_
  simp only [enorm_mul, mul_pow]
  ring

theorem ConvexMeasureNs114.convex_measure_exists_of_cont_lem_2 (sh : IsMvpolyPolyDerivNeZeroPred) (rem : IsDiffOnDiffNormExistsPred14) (h : ConvexMeasureNs114 Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Z.matrix_linear_eventually_lem_2 φ) : ∃ g ∈ Y.matrix_linear_eventually_lem_2 φ, ∀ x ∈ Z.Ω, g x = f x * J x := by
  have hm : Y.mass_2 (fun x => ‖f x * J x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) < ⊤ := by
    rw [← h.exp_norm_eq_of_cont_lem sh hφ hf.1]
    exact hf.2.2
  obtain ⟨g, hg, hg₀, he⟩ := h.convex_measure_exists_of_cont_exp_lem_2 sh rem (schemes_curves_prop_of_matrix_lem_10 hf.1 h.val_fld_3654) hφ hm
  refine ⟨g, ⟨hg, hg₀, lt_of_eq_of_lt (convex_measure_eq_lem_6958 h.null fun x hx => ?_) hm⟩, he⟩
  rw [he (cont_exp_mem_lem hx)]

theorem ConvexMeasureNs114.convex_measure_mem_of_cont_lem (sh : IsMvpolyPolyDerivNeZeroPred) (h : ConvexMeasureNs114 Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Y.matrix_linear_eventually_lem_2 φ) : f * Z.Ω.indicator J⁻¹ ∈ Z.matrix_linear_eventually_lem_2 φ := by
  have artin_galois_prop_lem_1672 : Z.ComplexAnalyticNs154 (f * Z.Ω.indicator J⁻¹) :=
    mvpoly_poly_exists_lem_254 (schemes_curves_prop_of_matrix_lem_10 (h.artin_galois_prop_lem_1672 hf.1) (prod_mem_lem_170 h.val_fld_3654 h.matrix_det_ne_zero_of_mvpoly_poly_lem)) fun x hx => by
      simp [indicator_of_mem hx]
  refine ⟨artin_galois_prop_lem_1672, fun x hx => by simp [indicator_of_notMem hx], ?_⟩
  rw [h.exp_norm_eq_of_cont_lem sh hφ artin_galois_prop_lem_1672]
  refine lt_of_eq_of_lt (convex_measure_eq_lem_6958 h.null fun x hx => ?_) hf.2.2
  have h_step_hyp_54742 := cont_exp_mem_lem hx
  simp [indicator_of_mem h_step_hyp_54742, h.matrix_det_ne_zero_of_mvpoly_poly_lem x h_step_hyp_54742]

theorem ConvexMeasureNs114.convex_measure_eq_of_cont_lem_64 (sh : IsMvpolyPolyDerivNeZeroPred) (matrix_eq_lem_2602 : ConvexMeasureNs414) (rem : IsDiffOnDiffNormExistsPred14) (h : ConvexMeasureNs114 Y Z J)
    (hφ : ContinuousOn φ Y.Ω) : dim (Z.matrix_linear_eventually_lem_2 φ) = dim (Y.matrix_linear_eventually_lem_2 φ) := by
  refine matrix_linear_eq_of_submodule_lem_60 (Z.Ω.indicator J⁻¹) ((matrix_eq_lem_2602 n X Y h.left).2.1 _ (cont_exp_eq_lem hφ)) ?_ ?_
  · refine Subset.antisymm ?_ fun f hf => ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact h.convex_measure_mem_of_cont_lem sh hφ hg
    · obtain ⟨g, hg, he⟩ := h.convex_measure_exists_of_cont_lem_2 sh rem hφ hf
      refine ⟨g, hg, funext fun x => ?_⟩
      by_cases hx : x ∈ Z.Ω
      · simp [indicator_of_mem hx, he x hx, h.matrix_det_ne_zero_of_mvpoly_poly_lem x hx]
      · simp [indicator_of_notMem hx, hf.2.1 x hx]
  · refine fun g hg h₀ => h.polynomial_rings_eq_zero_lem_8 sh hg.1 hg.2.1 fun x hx => ?_
    simpa [indicator_of_mem hx, h.matrix_det_ne_zero_of_mvpoly_poly_lem x hx] using congrFun h₀ x

end Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs2030
