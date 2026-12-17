module
public import Proofs.Calculus.ComplexDerivDistEq4
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

private theorem complex_dist_lem_4 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (z : ℍ) : AnalyticOnNhd ℂ (fun w ↦ F (ofComplex (aux_sym_2820 z w))) (Metric.ball 0 1) := by
  have h₁ : DifferentiableOn ℂ (F ∘ ofComplex) {w : ℂ | 0 < w.im} := mdifferentiable_iff.mp hF
  have h₂ : DifferentiableOn ℂ ((F ∘ ofComplex) ∘ aux_sym_2820 z) (Metric.ball 0 1) :=
    h₁.comp (complex_dist_lem_5 z).differentiableOn
      fun w hw ↦ aux_sym_946 z (mem_ball_zero_iff.mp hw)
  exact h₂.analyticOnNhd Metric.isOpen_ball

private theorem complex_dist_subset_lem_2 {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Metric.closedBall (0 : ℂ) |r| ⊆ Metric.ball 0 1 :=
  Metric.closedBall_subset_ball (by rwa [abs_of_nonneg hr₀])

theorem norm_log_of_complex_lem_3 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (z : ℍ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    CircleIntegrable (fun w ↦ Real.log ‖F (ofComplex (aux_sym_2820 z w))‖) 0 r := by
  exact (((complex_dist_lem_4 hF z).mono (complex_dist_subset_lem_2 hr₀ hr₁)).mono
    Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm

theorem norm_log_le_of_complex_lem_12 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    {z : ℍ} (hz : F z ≠ 0) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Real.log ‖F z‖ ≤
      Real.circleAverage (fun w ↦ Real.log ‖F (ofComplex (aux_sym_2820 z w))‖) 0 r := by
  have aux_sym_1515 : F (ofComplex (aux_sym_2820 z 0)) = F z := by rw [aux_eq_lem_5134, ofComplex_apply]
  rcases hr₀.eq_or_lt with rfl | hr
  · refine (Real.circleAverage_const_on_circle fun x hx ↦ ?_).ge
    simp only [abs_zero, Metric.sphere_zero, Set.mem_singleton_iff] at hx
    rw [hx, aux_sym_1515]
  have hA := (complex_dist_lem_4 hF z).mono (complex_dist_subset_lem_2 hr₀ hr₁)
  have hg0 : (fun w ↦ F (ofComplex (aux_sym_2820 z w))) 0 ≠ 0 := by simpa only [aux_sym_1515] using hz
  rw [hA.circleAverage_log_norm hr.ne' hg0]
  simp only [aux_sym_1515]
  refine le_add_of_nonneg_left (finsum_nonneg fun u ↦ ?_)
  by_cases hd : MeromorphicOn.divisor (fun w ↦ F (ofComplex (aux_sym_2820 z w)))
      (Metric.closedBall 0 |r|) u = 0
  · simp [hd]
  have hu : u ∈ Metric.closedBall (0 : ℂ) |r| :=
    (MeromorphicOn.divisor _ _).supportWithinDomain hd
  refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hA u) ?_
  by_cases h_step_22970 : u = 0
  · simp [h_step_22970]
  rw [mem_closedBall_zero_iff, abs_of_nonneg hr₀] at hu
  apply Real.log_nonneg
  rw [zero_sub, norm_neg, le_mul_inv_iff₀ (norm_pos_iff.mpr h_step_22970), one_mul]
  exact hu

end UpperHalfPlane

