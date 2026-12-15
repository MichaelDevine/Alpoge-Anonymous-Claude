module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureTypeclass

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
namespace PlacedTensorLiouville

theorem exp_integral_le_lem_8 (d ϑ : ℝ) : 0 ≤ integralDef_20 d ϑ :=
  integral_nonneg fun _ => le_max_right _ _

theorem exp_integral_le_lem_6 (d ϑ : ℝ) :
    integralDef_20 d ϑ ≤ (∫ z, Real.exp (d * z) ∂gaussianReal 0 1) * Real.exp (-ϑ) := by
  rw [integralDef_20, ← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    ((integrable_exp_mul_gaussianReal d).mul_const _) (.of_forall fun z => ?_)
  refine max_le ?_ (by positivity)
  simp only [← Real.exp_add, ← sub_eq_add_neg]
  linarith [Real.add_one_le_exp (d * z - ϑ)]

theorem integrable_tendsto_exp_le_lem (d : ℝ) : Tendsto (integralDef_20 d) atTop (𝓝 0) := by
  refine squeeze_zero (exp_integral_le_lem_8 d) (exp_integral_le_lem_6 d) ?_
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (∫ z, Real.exp (d * z) ∂gaussianReal 0 1)

theorem integrable_prop_lem_10 {g : ℝ → ℝ} (anti : Antitone g) (h₀ : ∀ r, 0 ≤ g r) {d : ℝ}
    (h : ∀ r, g r ≤ integralDef_20 d r) : IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul (∫ z, Real.exp (d * z) ∂gaussianReal 0 1))
    anti.measurable.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (h₀ r)]
  exact (h r).trans (exp_integral_le_lem_6 d r)

end PlacedTensorLiouville
