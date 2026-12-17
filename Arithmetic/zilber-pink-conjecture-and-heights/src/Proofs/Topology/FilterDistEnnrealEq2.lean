module

public import Proofs.Measure.MeasureInnerProdTendstoLe2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4383
open AuxNs355

theorem eq_of_dist_lem_6 {X : Type*} [MetricSpace X] [AuxNs355 X] {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ z, dist z p ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2) :
    p = aux_sym_3431 x y t := by
  obtain ⟨h0, h1⟩ := ht
  have hx := h x
  have hy := h y
  simp only [dist_self, dist_comm y] at hx hy
  exact eq_of_dist_lem_12 ⟨h0, h1⟩
    ((sq_le_sq₀ dist_nonneg (mul_nonneg h0 dist_nonneg)).1 (by linear_combination hx))
    ((sq_le_sq₀ dist_nonneg (mul_nonneg (by linarith) dist_nonneg)).1 (by linear_combination hy))

end aux_sym_4249.AuxNs4383
