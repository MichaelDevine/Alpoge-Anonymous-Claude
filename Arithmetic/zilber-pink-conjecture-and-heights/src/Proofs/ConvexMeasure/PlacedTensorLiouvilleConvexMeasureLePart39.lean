module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_le_lem_1350 {x y : FilteredRingGrading L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂complex_analytic_eq_lem_698 x y, p.1 ≤ p.2 := by
  have hq : ∀ q : ℚ, complex_analytic_eq_lem_698 x y (Ici (q : ℝ) ×ˢ Iio (q : ℝ)) = 0 := fun q => by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _), convex_measure_eq_lem_5352, ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (h q)]
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) (measure_iUnion_null hq)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, mem_prod.2 ⟨h2.le, h1⟩⟩

theorem convex_measure_eq_lem_3426 {x y : FilteredRingGrading L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.integrable_integral_eq_of_tendsto_lem ≤ x.integrable_integral_eq_of_tendsto_lem) :
    x.schemes_curves_eq_lem_2 = y.schemes_curves_eq_lem_2 := by
  have hle : ∀ᵐ p ∂complex_analytic_eq_lem_698 x y, 0 ≤ p.2 - p.1 := (convex_measure_le_lem_1350 h).mono fun p hp => sub_nonneg.2 hp
  have hi : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (complex_analytic_eq_lem_698 x y) :=
    (integrable_eq_lem_126 x y).sub (integrable_eq_lem_210 x y)
  have h0 : ∫ p, (p.2 - p.1) ∂complex_analytic_eq_lem_698 x y = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hle)
    rw [integral_sub (integrable_eq_lem_126 x y) (integrable_eq_lem_210 x y), ← integral_eq_lem_418, ← integrable_integral_eq_lem_28]
    linarith
  have he := (integral_eq_zero_iff_of_nonneg_ae hle hi).1 h0
  rw [← convex_measure_eq_lem_5260 x y, ← convex_measure_eq_lem_2862 x y]
  exact Measure.map_congr (he.mono fun p hp => by simpa [sub_eq_zero, eq_comm] using hp)

theorem convex_measure_le_lem_646 {x y z : FilteredRingGrading L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [convex_measure_prop_lem_1492, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem convex_measure_eq_lem_7298 {x y z : FilteredRingGrading L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.integrable_integral_eq_of_tendsto_lem ≤ x.integrable_integral_eq_of_tendsto_lem + y.integrable_integral_eq_of_tendsto_lem) : z.schemes_curves_eq_lem_2 = (complex_analytic_eq_lem_698 x y).map fun p => p.1 + p.2 := by
  rw [← convex_measure_eq_zero_lem_898]
  exact (convex_measure_eq_lem_3426 (convex_measure_le_lem_646 h) (by rwa [convex_measure_eq_lem_1062])).symm

end FilteredRingGrading
end PlacedTensorLiouville
