module

public import Proofs.Measure.MeasureFilterContinuousEq
public import Proofs.Measure.MeasureFilterDistEq3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_10020
theorem nnreal_eq_of_inner_prod_dist_lem {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X] [aux_sym_10020 X]
    [AuxNs355 X] {C : Set E} (hC : ∀ (a : ℝ≥0), ∀ v ∈ C, (a : ℝ) • v ∈ C) (hC' : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C)
    {f : E → X} (hf : ∀ v ∈ C, ∀ w ∈ C, dist (f v) (f w) = dist v w) (h0 : f 0 = 0) {v w : E} (aux_sym_6589 : v ∈ C)
    (hw : w ∈ C) : f (v + w) = f v ⊞₂ f w ∧ aux_sym_6129 (f v) (f w) = inner ℝ v w ∧
      ∀ a : ℝ≥0, f ((a : ℝ) • v) = a • f v := by
  have hz : (0 : E) ∈ C := by simpa using hC 0 v aux_sym_6589
  have hn : ∀ u ∈ C, aux_sym_2804 (f u) = ‖u‖ := fun u hu => by rw [aux_sym_2804, ← h0, hf u hu 0 hz, dist_zero_right]
  have hi : ∀ u ∈ C, ∀ u' ∈ C, aux_sym_6129 (f u) (f u') = inner ℝ u u' := fun u hu u' hu' => by
    rw [aux_sym_6129, hn u hu, hn u' hu', hf u hu u' hu', dist_eq_norm, norm_sub_sq_real]; ring
  have hvw := hC' v aux_sym_6589 w hw
  have hb : aux_sym_2804 (f v ⊞₂ f w) ^ 2 = ‖v + w‖ ^ 2 := by
    rw [aux_eq_lem_15214, hn v aux_sym_6589, hn w hw, hi v aux_sym_6589 w hw, norm_add_sq_real]; ring
  refine ⟨aux_eq_lem_16131 (le_of_sq_le_sq (by rw [hb, hn _ hvw]) (aux_sym_6881 _)) (le_of_eq ?_), hi v aux_sym_6589 w hw, fun a => ?_⟩
  · rw [hb, hi _ hvw v aux_sym_6589, hi _ hvw w hw, ← inner_add_right, real_inner_self_eq_norm_sq]
  · refine eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [dist_lem, aux_eq_lem_14871, eq_of_nnreal_lem_359, hn _ (hC a v aux_sym_6589), hn v aux_sym_6589, hi _ (hC a v aux_sym_6589) v aux_sym_6589, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg a.coe_nonneg]
    ring
end aux_sym_10020

end aux_sym_4249
