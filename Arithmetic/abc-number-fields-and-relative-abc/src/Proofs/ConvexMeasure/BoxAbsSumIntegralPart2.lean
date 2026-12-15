import Proofs.ConvexMeasure.BoxPrime280Part2

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace ConvexMeasureNs1046

theorem abs_sum_integral_mem_lem_2 (A : ConvexMeasureReductionNs) (P : A.CoreArithmeticInjNs2) {y : A.M.F} {δ R : ℝ} (hy : ConvexMeasureNs1194 y δ R) : ConvexMeasureNs1194 (A.primeDef_126 P y) δ R :=
  hy.convex_measure_prop_lem_10 _ _ _

theorem abs_sum_integral_mem_lem (A : ConvexMeasureReductionNs) (P : A.CoreArithmeticInjNs2) {y z : A.M.F} {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) :
    ∫ p, |p.1 - p.2| ∂FilteredRingGrading.complex_analytic_eq_lem_698 (A.primeDef_126 P (y ⊞₂ z)) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P z) =
      2 * ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R),
        ConvexMeasureNs2062.rel ((A.primeDef_126 P (y ⊞₂ z)).step (i : ℝ)) ((A.primeDef_126 P y ⊞₂ A.primeDef_126 P z).step (i : ℝ)) := by
  have my : ConvexMeasureNs1194 y 1 R := convex_measure_iff_lem_166.2 hy
  have witt_subspace_eq_lem_2366 : ConvexMeasureNs1194 z 1 R := convex_measure_iff_lem_166.2 hz
  have hw := abs_sum_integral_mem_lem_2 A P (my.box one_pos witt_subspace_eq_lem_2366)
  have hw' := (abs_sum_integral_mem_lem_2 A P my).box one_pos (abs_sum_integral_mem_lem_2 A P witt_subspace_eq_lem_2366)
  have two : ((2 * R : ℕ) : ℝ) * 1 = (R : ℝ) + R := by push_cast; ring
  rw [FilteredRingGrading.abs_integral_eq_lem_4 (by simp only [ConvexMeasureReductionNs.convex_measure_eq_lem_1674, FilteredRingGrading.convex_measure_eq_lem_1062]),
    sum_integral_mem_lem_2 one_pos (r := 2 * R) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hw'.computable_exists_lem_38.low a (two ▸ ha)]; exact le_top))
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le)), one_mul]
  push_cast
  simp only [mul_one]

end ConvexMeasureNs1046

open ConvexMeasureNs1046 in
theorem convex_measure_eq_lem_2590 (step : CoreArithmeticNs3782) (eq : CoreArithmeticNs3882) : ConvexMeasureNs1046 := by
  intro A y z R P s polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
  have bound := Finset.sum_le_sum fun i (_ : i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R)) => step A y z R P s i polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
  rw [← Finset.mul_sum] at bound
  simp only [abs_sum_integral_mem_lem A _ hy hz]
  rw [← Finset.mul_sum, Finset.sum_comm, eq A P y z R hy hz, mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound zero_le_two

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
