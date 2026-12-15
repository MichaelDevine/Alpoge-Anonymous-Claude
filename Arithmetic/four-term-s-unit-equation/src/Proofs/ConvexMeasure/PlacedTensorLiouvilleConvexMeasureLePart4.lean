module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart38
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_le_lem_1350 {x y : FilteredRingGrading L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂complex_analytic_eq_lem_698 x y, p.1 ≤ p.2 := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂complex_analytic_eq_lem_698 x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a : ℝ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      convex_measure_eq_lem_1912, tendsto_eq_lem_66, inf_eq_left.2 (h _), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge hmem.2⟩

theorem convex_measure_eq_lem_3426 {x y : FilteredRingGrading L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.integrable_integral_eq_of_tendsto_lem ≤ x.integrable_integral_eq_of_tendsto_lem) : x.schemes_curves_eq_lem_2 = y.schemes_curves_eq_lem_2 := by
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[complex_analytic_eq_lem_698 x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_eq_lem_210 x y) (integrable_eq_lem_126 x y) (convex_measure_le_lem_1350 h)]
    refine le_antisymm (integral_mono_ae (integrable_eq_lem_210 x y) (integrable_eq_lem_126 x y) (convex_measure_le_lem_1350 h)) ?_
    rwa [← integral_eq_lem_418, ← integrable_integral_eq_lem_28]
  rw [← convex_measure_eq_lem_5260 x y, ← convex_measure_eq_lem_2862 x y]
  exact Measure.map_congr eq

theorem convex_measure_le_lem_646 {x y z : FilteredRingGrading L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [convex_measure_prop_lem_1492, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem convex_measure_eq_lem_7298 {x y z : FilteredRingGrading L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.integrable_integral_eq_of_tendsto_lem ≤ x.integrable_integral_eq_of_tendsto_lem + y.integrable_integral_eq_of_tendsto_lem) : z.schemes_curves_eq_lem_2 = (complex_analytic_eq_lem_698 x y).map fun p => p.1 + p.2 := by
  rw [← convex_measure_eq_zero_lem_898, convex_measure_eq_lem_3426 (convex_measure_le_lem_646 h) (by rwa [convex_measure_eq_lem_1062])]

end FilteredRingGrading
end PlacedTensorLiouville
