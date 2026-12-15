module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart51
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666

theorem convex_measure_eq_lem_7228 {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) :
    IsAbsLePred114 p q r a b = IsAbsLePred114 p' q' r' a b := by
  rw [← convex_measure_eq_lem_5330, ← convex_measure_eq_lem_5330, convex_measure_eq_lem_4250 (exp_eq_lem_102 p q r)
    (exp_eq_lem_102 p' q' r') fun s _ t _ => ?_]
  have e : (s * p + t * q) ^ 2 + (t * r) ^ 2 = (s * p' + t * q') ^ 2 + (t * r') ^ 2 := by
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [exp_eq_lem_130, exp_eq_lem_130, e]

theorem integral_eq_lem_282 (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂convexMeasureDef_62 p q r = p ^ 2 := by
  have h := integral_eq_of_cont_lem_6 p 0 0 (f := fun z => (z.1 - z.2) ^ 2) (by fun_prop)
  rw [integral_eq_lem_18] at h
  simpa [integral_eq_of_cont_lem_6 p q r (f := fun z => z.1 ^ 2) (by fun_prop)] using h.symm

theorem integral_eq_lem_236 (p q r : ℝ) :
    ∫ z, z.2 ^ 2 ∂convexMeasureDef_62 p q r = q ^ 2 + r ^ 2 := by
  have h := integral_eq_of_cont_lem_6 0 q r (f := fun z => (z.1 - z.2) ^ 2) (by fun_prop)
  rw [integral_eq_lem_18] at h
  simpa [integral_eq_of_cont_lem_6 p q r (f := fun z => z.2 ^ 2) (by fun_prop), ← neg_add_rev, neg_sq]
    using h.symm

theorem FilteredRingGrading.convex_measure_eq_lem_262 {L : Type*} [CoreArithmeticExtendNs4 L] {x y : FilteredRingGrading L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = IsAbsLePred114 p q r a b) :
    norm_integral_eq_of_measurable_lem x ^ 2 = p ^ 2 ∧ tensorLiouvilleDef_126 x y = p * q ∧ norm_integral_eq_of_measurable_lem y ^ 2 = q ^ 2 + r ^ 2 := by
  have h_step_hyp_28838 := convex_measure_eq_lem_4326 x y fun a b => (convex_measure_eq_lem_5330 p q r a b).trans (h a b).symm
  have hx : norm_integral_eq_of_measurable_lem x ^ 2 = p ^ 2 := by
    rw [integral_eq_lem_364, ← convex_measure_eq_lem_5260 x y, integral_map (by fun_prop) (by fun_prop), h_step_hyp_28838,
      integral_eq_lem_282]
  have hy : norm_integral_eq_of_measurable_lem y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [integral_eq_lem_364, ← convex_measure_eq_lem_2862 x y, integral_map (by fun_prop) (by fun_prop), h_step_hyp_28838,
      integral_eq_lem_236]
  refine ⟨hx, ?_, hy⟩
  rw [CoreArithmeticNs3666.tensorLiouvilleDef_126, hx, hy, integral_eq_lem_174, h_step_hyp_28838, integral_eq_lem_18]
  ring

end PlacedTensorLiouville
