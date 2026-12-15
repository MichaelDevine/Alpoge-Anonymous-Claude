module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart36
import Proofs.CoreArithmetic.TensorLiouvilleNs138CoreArithmeticEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

private theorem sum_eq_lem_1230 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    (p q : PiLp 2 X) : dist p q ^ 2 = ∑ i, dist (p.ofLp i) (q.ofLp i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

instance {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CoreArithmeticNs176 (X i)] :
    CoreArithmeticNs176 (PiLp 2 X) where
  prop_fld_756 x y := ⟨WithLp.toLp 2 fun i => CoreArithmeticNs176.mid (x.ofLp i) (y.ofLp i), fun z => by
    simp only [sum_eq_lem_1230, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => CoreArithmeticNs176.tendsto_le_lem_12 _ _ _⟩

def convexMeasureDef_66 (_c : {c : ℝ // 0 < c}) (X : Type*) := X
instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] : MetricSpace (convexMeasureDef_66 c X) where
  dist x y := c.1 * dist (show X from x) (show X from y)
  dist_self x := mul_eq_zero_of_right _ (dist_self (α := X) x)
  dist_comm x y := congrArg (c.1 * ·) (dist_comm (α := X) x y)
  dist_triangle x y z := (mul_le_mul_of_nonneg_left (dist_triangle (α := X) x y z) c.2.le).trans_eq
    (mul_add _ _ _)
  eq_of_dist_eq_zero h := (dist_eq_zero (γ := X)).1 ((mul_eq_zero.1 h).resolve_left c.2.ne')

instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] [CoreArithmeticNs176 X] :
    CoreArithmeticNs176 (convexMeasureDef_66 c X) where
  toCompleteSpace := (completeSpace_congr (α := X) (β := convexMeasureDef_66 c X) (e := Equiv.refl X)
    (AntilipschitzWith.isUniformEmbedding (K := ⟨c.1⁻¹, (inv_pos.2 c.2).le⟩)
      (.of_le_mul_dist fun x y => (inv_mul_cancel_left₀ c.2.ne' (dist x y)).ge)
      (LipschitzWith.of_dist_le_mul (K := ⟨c.1, c.2.le⟩) fun _ _ => le_rfl).uniformContinuous)).1
    inferInstance
  prop_fld_756 x y := ⟨CoreArithmeticNs176.mid (X := X) x y, fun z => by
    change (c.1 * _) ^ 2 ≤ ((c.1 * _) ^ 2 + (c.1 * _) ^ 2) / 2 - (c.1 * _) ^ 2 / 4
    nlinarith [mul_le_mul_of_nonneg_left (CoreArithmeticNs176.tendsto_le_lem_12 (X := X) x y z) (sq_nonneg c.1)]⟩

namespace CoreArithmeticNs176

theorem convex_measure_eq_lem_6800 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CoreArithmeticNs176 (X i)]
    (x y : PiLp 2 X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    (polynomial_rings_eq_lem_2166 x y t).ofLp i = polynomial_rings_eq_lem_2166 (x.ofLp i) (y.ofLp i) t := by
  rw [← TensorLiouvilleNs138.core_arithmetic_eq_lem_12316 (p := WithLp.toLp 2 fun j => polynomial_rings_eq_lem_2166 (x.ofLp j) (y.ofLp j) t)
    ht fun z => by
      simp only [sum_eq_lem_1230, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => convex_measure_le_lem_3406 _ _ _ ht]

theorem convex_measure_prop_lem_122 (c : {c : ℝ // 0 < c}) {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X] (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : polynomial_rings_eq_lem_2166 (X := convexMeasureDef_66 c X) x y t = polynomial_rings_eq_lem_2166 (X := X) x y t :=
  (TensorLiouvilleNs138.core_arithmetic_eq_lem_12316 (X := convexMeasureDef_66 c X) ht fun z => by
    change (c.1 * _) ^ 2 ≤ (1 - t) * (c.1 * _) ^ 2 + t * (c.1 * _) ^ 2 - t * (1 - t) * (c.1 * _) ^ 2
    nlinarith [mul_le_mul_of_nonneg_left (convex_measure_le_lem_3406 (X := X) x y z ht) (sq_nonneg c.1)]).symm

end CoreArithmeticNs176

end PlacedTensorLiouville
