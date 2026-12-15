import Proofs.ConvexMeasure.MatrixLinearNs116ConvexMeasureEventually
import Proofs.ConvexMeasure.MatrixLinearNs116CoreArithmeticEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs1552
open Hyperbolic (Space2 matrixNormSumDef)

variable {n : ℕ}

theorem matrix_det_eq_of_diff_lem_2 (A : Space2 n →L[ℂ] Space2 n) :
    ENNReal.ofReal |(A.restrictScalars ℝ).det| = ‖A.det‖ₑ ^ 2 := by
  have h : (A.restrictScalars ℝ).det = ‖A.det‖ ^ 2 := by
    have h₁ := LinearMap.det_restrictScalars (R := ℝ) (f := (A : Space2 n →ₗ[ℂ] Space2 n))
    rw [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq] at h₁
    exact h₁
  rw [h, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem measurable_det_eq_of_diff_on_diff_lem {T : Space2 n → Space2 n} {O : Set (Space2 n)} (hO : IsOpen O) (hT : DifferentiableOn ℂ T O)
    (hi : InjOn T O) (G : Space2 n → ℝ≥0∞) :
    MeasurableSet (T '' O) ∧ ∫⁻ η in T '' O, G η = ∫⁻ ξ in O, ‖(fderiv ℂ T ξ).det‖ₑ ^ 2 * G (T ξ) := by
  have hd : ∀ ξ ∈ O, HasFDerivWithinAt T ((fderiv ℂ T ξ).restrictScalars ℝ) O ξ := fun ξ hξ =>
    ((hT.differentiableAt (hO.mem_nhds hξ)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  refine ⟨measurable_image_of_fderivWithin hO.measurableSet hd hi, ?_⟩
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hO.measurableSet hd hi]
  simp only [matrix_det_eq_of_diff_lem_2]

theorem norm_eq_lem_358 {X : Type} [TopologicalSpace X] {U V : MatrixLinearNs626 X n} {J : X → ℂ} (h : U.IsCoeffEqZeroPred6 V J)
    {O : Set (Space2 n)} {σ : Space2 n → X} (hσ : U.IsDiffOnDiffMemPred O σ) (hV : MapsTo σ O V.Ω) (hi : InjOn (V.p ∘ σ) O)
    {G : X → ℝ≥0∞} (hG : ∀ x ∉ σ '' O, G x = 0) : V.mass_2 G = U.mass_2 fun x => ‖J x‖ₑ ^ 2 * G x := by
  have hc : (core_arithmetic_prop_lem_2 U V).IsDiffOnDiffMemPred O σ := ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hV hξ, (hσ.2.2 ξ hξ).2⟩⟩
  have hT : DifferentiableOn ℂ (V.p ∘ σ) O := differentiableOn_pi.2 fun i => convex_measure_eq_lem_5380 h i O σ hc
  obtain ⟨hm, he⟩ := measurable_det_eq_of_diff_on_diff_lem hσ.1 hT hi fun η => G (σ (Function.invFunOn (V.p ∘ σ) O η))
  have hinv := hi.leftInvOn_invFunOn
  rw [integral_eq_of_measurable_lem_12 (U := V) (σ := fun η => σ (Function.invFunOn (V.p ∘ σ) O η)) hm, he,
    integral_eq_of_measurable_lem_12 hσ.1.measurableSet hσ.2.2]
  · refine setLIntegral_congr_fun hσ.1.measurableSet fun ξ hξ => ?_
    rw [hinv hξ, h.2.2.2.2.2.2 O σ hσ ξ hξ (hV hξ)]
  · intro x _ hx
    rw [hG x hx, mul_zero]
  · rintro _ ⟨ξ, hξ, rfl⟩
    rw [hinv hξ]
    exact ⟨hV hξ, rfl⟩
  · intro x _ hx
    refine hG x ?_
    rintro ⟨ξ, hξ, rfl⟩
    exact hx ⟨_, ⟨ξ, hξ, rfl⟩, by simp only; rw [hinv hξ]⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs1552
