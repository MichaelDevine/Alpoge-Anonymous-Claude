module

public import Proofs.Measure.MeasureInnerProdTendstoLe2
import Proofs.Topology.FilterDistEnnrealEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

private theorem dist_sum_eq_lem_3 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    (p q : PiLp 2 X) : dist p q ^ 2 = ∑ i, dist (p.ofLp i) (q.ofLp i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

instance {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, AuxNs355 (X i)] :
    AuxNs355 (PiLp 2 X) where
  fld_1023 x y := ⟨WithLp.toLp 2 fun i => AuxNs355.mid (x.ofLp i) (y.ofLp i), fun z => by
    simp only [dist_sum_eq_lem_3, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => AuxNs355.dist_le_lem_113 _ _ _⟩

def auxDef_515 (_c : {c : ℝ // 0 < c}) (X : Type*) := X
instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] : MetricSpace (auxDef_515 c X) where
  dist x y := c.1 * dist (show X from x) (show X from y)
  dist_self x := mul_eq_zero_of_right _ (dist_self (α := X) x)
  dist_comm x y := congrArg (c.1 * ·) (dist_comm (α := X) x y)
  dist_triangle x y z := (mul_le_mul_of_nonneg_left (dist_triangle (α := X) x y z) c.2.le).trans_eq
    (mul_add _ _ _)
  eq_of_dist_eq_zero h := (dist_eq_zero (γ := X)).1 ((mul_eq_zero.1 h).resolve_left c.2.ne')

instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] [AuxNs355 X] :
    AuxNs355 (auxDef_515 c X) where
  toCompleteSpace := (completeSpace_congr (α := X) (β := auxDef_515 c X) (e := Equiv.refl X)
    (AntilipschitzWith.isUniformEmbedding (K := ⟨c.1⁻¹, (inv_pos.2 c.2).le⟩)
      (.of_le_mul_dist fun x y => (inv_mul_cancel_left₀ c.2.ne' (dist x y)).ge)
      (LipschitzWith.of_dist_le_mul (K := ⟨c.1, c.2.le⟩) fun _ _ => le_rfl).uniformContinuous)).1
    inferInstance
  fld_1023 x y := ⟨AuxNs355.mid (X := X) x y, fun z => by
    change (c.1 * _) ^ 2 ≤ ((c.1 * _) ^ 2 + (c.1 * _) ^ 2) / 2 - (c.1 * _) ^ 2 / 4
    nlinarith [mul_le_mul_of_nonneg_left (AuxNs355.dist_le_lem_113 (X := X) x y z) (sq_nonneg c.1)]⟩

namespace AuxNs355

theorem aux_eq_lem_14714 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, AuxNs355 (X i)]
    (x y : PiLp 2 X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    (aux_sym_3431 x y t).ofLp i = aux_sym_3431 (x.ofLp i) (y.ofLp i) t := by
  rw [← AuxNs4383.eq_of_dist_lem_6 (p := WithLp.toLp 2 fun j => aux_sym_3431 (x.ofLp j) (y.ofLp j) t)
    ht fun z => by
      simp only [dist_sum_eq_lem_3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => dist_le_lem_306 _ _ _ ht]

theorem aux_eq_lem_1275 (c : {c : ℝ // 0 < c}) {X : Type*} [MetricSpace X] [AuxNs355 X] (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : aux_sym_3431 (X := auxDef_515 c X) x y t = aux_sym_3431 (X := X) x y t :=
  (AuxNs4383.eq_of_dist_lem_6 (X := auxDef_515 c X) ht fun z => by
    change (c.1 * _) ^ 2 ≤ (1 - t) * (c.1 * _) ^ 2 + t * (c.1 * _) ^ 2 - t * (1 - t) * (c.1 * _) ^ 2
    nlinarith [mul_le_mul_of_nonneg_left (dist_le_lem_306 (X := X) x y z ht) (sq_nonneg c.1)]).symm

end AuxNs355

end aux_sym_4249
