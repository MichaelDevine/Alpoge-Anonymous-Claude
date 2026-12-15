import Proofs.ConvexMeasure.ConvexMeasureNs2030AbsMem94

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs2030
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {Y Z : MatrixLinearNs626 X n} {J f : X → ℂ} {φ : X → ℝ}

theorem ConvexMeasureNs114.convex_measure_exists_of_cont_lem_6 (sh : IsMvpolyPolyDerivNeZeroPred) (rem : IsDiffOnDiffNormExistsPred14) (h : ConvexMeasureNs114 Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Z.core_arithmetic_eq_lem_244 φ) : ∃ g ∈ Y.core_arithmetic_eq_lem_244 φ, EqOn g f Z.Ω := by
  obtain ⟨hf₁, -, C, hC⟩ := hf
  obtain ⟨G, hG, hG₀, hGf⟩ := h.convex_measure_exists_of_cont_exp_lem sh rem hf₁ hφ hC
  refine ⟨G, ⟨hG, hG₀, C, fun x hx => ?_⟩, hGf⟩
  have c₁ : ContinuousOn (fun y => ‖G y‖ ^ 2) Y.Ω := ((sh n X Y h.left).2.2.2.2.2.1 G hG).norm.pow 2
  have c₂ : ContinuousOn (fun y => C * Real.exp (φ y)) Y.Ω := continuousOn_const.mul hφ.rexp
  exact ContinuousWithinAt.closure_le (h.dense hx) ((c₁ x hx).mono h.matrix_linear_eq_lem_108) ((c₂ x hx).mono h.matrix_linear_eq_lem_108)
    fun y hy => by rw [hGf hy]; exact hC y hy

theorem ConvexMeasureNs114.convex_measure_eq_of_cont_lem_8 (sh : IsMvpolyPolyDerivNeZeroPred) (matrix_eq_lem_2602 : ConvexMeasureNs414) (rem : IsDiffOnDiffNormExistsPred14) (h : ConvexMeasureNs114 Y Z J)
    (hφ : ContinuousOn φ Y.Ω) : dim (Z.core_arithmetic_eq_lem_244 φ) = dim (Y.core_arithmetic_eq_lem_244 φ) := by
  have on : ∀ g : X → ℂ, EqOn g (g * Z.Ω.indicator 1) Z.Ω := fun g x hx => by simp [hx]
  have off : ∀ g : X → ℂ, ∀ x ∉ Z.Ω, (g * Z.Ω.indicator 1 : X → ℂ) x = 0 := fun g x hx => by simp [hx]
  refine matrix_linear_eq_of_submodule_lem_60 (Z.Ω.indicator 1) ((matrix_eq_lem_2602 n X Y h.left).2.2.1 φ) (Subset.antisymm ?_ fun f hf => ?_) ?_
  · rintro _ ⟨g, ⟨hg, -, C, hC⟩, rfl⟩
    exact ⟨mvpoly_poly_exists_lem_254 (h.artin_galois_prop_lem_1672 hg) (on g), off g, C, fun x hx => by simpa [hx] using hC x (h.matrix_linear_eq_lem_108 hx)⟩
  · obtain ⟨g, hg, e⟩ := h.convex_measure_exists_of_cont_lem_6 sh rem hφ hf
    refine ⟨g, hg, funext fun x => ?_⟩
    by_cases hx : x ∈ Z.Ω
    · exact (on g hx).symm.trans (e hx)
    · exact (off g x hx).trans (hf.2.1 x hx).symm
  · exact fun g hg e => h.polynomial_rings_eq_zero_lem_8 sh hg.1 hg.2.1 fun x hx => (on g hx).trans (congrFun e x)

end Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs2030
