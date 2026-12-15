module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleContAbsIntegral
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart38

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666

theorem convex_measure_eq_lem_7228 {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) : IsAbsLePred114 p q r a b = IsAbsLePred114 p' q' r' a b := by
  have law : convexMeasureDef_62 p q r = convexMeasureDef_62 p' q' r' := by
    refine convex_measure_eq_lem_4250 (exp_eq_lem_102 _ _ _) (exp_eq_lem_102 _ _ _) fun s _ t _ => ?_
    rw [exp_eq_lem_130, exp_eq_lem_130]
    congr 2
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [← convex_measure_eq_lem_5330, law, convex_measure_eq_lem_5330]

theorem integral_eq_lem_282 (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂convexMeasureDef_62 p q r = p ^ 2 := by
  have h := integral_eq_lem_18 p 0 0
  rw [integral_eq_of_cont_lem_6 _ _ _ (by fun_prop)] at h ⊢
  simpa using h

theorem integral_eq_lem_236 (p q r : ℝ) : ∫ z, z.2 ^ 2 ∂convexMeasureDef_62 p q r = q ^ 2 + r ^ 2 := by
  have h := integral_eq_lem_18 0 q r
  rw [integral_eq_of_cont_lem_6 _ _ _ (by fun_prop)] at h ⊢
  simpa only [zero_mul, zero_sub, neg_sq] using h

theorem FilteredRingGrading.convex_measure_eq_lem_262 {L : Type*} [CoreArithmeticExtendNs4 L] {x y : FilteredRingGrading L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = IsAbsLePred114 p q r a b) :
    norm_integral_eq_of_measurable_lem x ^ 2 = p ^ 2 ∧ tensorLiouvilleDef_126 x y = p * q ∧ norm_integral_eq_of_measurable_lem y ^ 2 = q ^ 2 + r ^ 2 := by
  have law : FilteredRingGrading.complex_analytic_eq_lem_698 x y = convexMeasureDef_62 p q r :=
    FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => (convex_measure_eq_lem_5330 p q r a b).trans (h a b).symm
  have fst : norm_integral_eq_of_measurable_lem x ^ 2 = p ^ 2 := by
    rw [FilteredRingGrading.integral_eq_lem_364, ← FilteredRingGrading.convex_measure_eq_lem_5260 x y, integral_map (by fun_prop) (by fun_prop), law,
      integral_eq_lem_282]
  have snd : norm_integral_eq_of_measurable_lem y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [FilteredRingGrading.integral_eq_lem_364, ← FilteredRingGrading.convex_measure_eq_lem_2862 x y, integral_map (by fun_prop) (by fun_prop), law,
      integral_eq_lem_236]
  refine ⟨fst, ?_, snd⟩
  rw [tensorLiouvilleDef_126, fst, snd, FilteredRingGrading.integral_eq_lem_174, law, integral_eq_lem_18]
  ring

end PlacedTensorLiouville
