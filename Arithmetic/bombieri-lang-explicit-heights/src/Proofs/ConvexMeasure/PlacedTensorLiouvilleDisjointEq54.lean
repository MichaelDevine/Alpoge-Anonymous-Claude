module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart13
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraph2
import Proofs.ConvexMeasure.CombinatoricsGraphNs280Mono

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

namespace ConvexMeasureNs406
variable {I I' : Finset CombinatoricsGraphNs16} {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (k : ℕ)
set_option linter.unusedVariables false in
theorem disjoint_eq_lem_54 (hx : x.Chain2) (h : x.ConvexMeasureNs1992 I) : (x.pull k).Chain2 ∧ (x.pull k).ConvexMeasureNs1992 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) :=
  CombinatoricsGraphNs280.disjoint_eq_lem_54 k h
theorem disjoint_eq_lem_18 (h : Disjoint I I') (k' : ℕ) : Disjoint (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k' I') := by
  refine Finset.disjoint_left.2 fun b hb hb' => ?_
  obtain ⟨n, hn, j, -, rfl⟩ := CombinatoricsGraphNs280.combinatorics_graph_iff_lem_186.1 hb
  obtain ⟨n', hn', j', -, e⟩ := CombinatoricsGraphNs280.combinatorics_graph_iff_lem_186.1 hb'
  exact Finset.disjoint_left.1 h hn ((CombinatoricsGraphNs280.combinatorics_graph_eq_lem_4620 e).1 ▸ hn')
theorem polynomial_rings_eq_lem_2016 (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp [pull, add, ht]
  · simp only [pull, add, ht.not_ge, ite_false]
    rfl
set_option linter.unusedVariables false in
theorem convex_measure_prop_lem_1460 (hx : x.Chain2) (hx' : x'.Chain2) (h : CombinatoricsGraphNs962 I x x') :
    CombinatoricsGraphNs962 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (x.pull k) (x'.pull k) := by
  obtain ⟨c, on⟩ := CombinatoricsGraphNs280.disjoint_eq_lem_54 k h.1
  obtain ⟨c', val_fld_6358⟩ := CombinatoricsGraphNs280.disjoint_eq_lem_54 k h.2.1
  refine ⟨on, val_fld_6358, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [CombinatoricsGraphNs280.convex_measure_eq_lem_7132 c hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [CombinatoricsGraphNs280.convex_measure_eq_lem_7132 c' ht]; exact Or.inr le_sup_right
  have := h.2.2 s t
  rw [CombinatoricsGraphNs280.combinatorics_graph_eq_lem_5412 h.1 hs, CombinatoricsGraphNs280.combinatorics_graph_eq_lem_5412 h.2.1 ht] at this
  rw [CombinatoricsGraphNs280.combinatorics_graph_eq_lem_5412 on hs, CombinatoricsGraphNs280.combinatorics_graph_eq_lem_5412 val_fld_6358 ht, pull, pull, ite_eq_right hs.not_ge, ite_eq_right ht.not_ge]
  exact this.imp (fun le => CombinatoricsGraphNs280.matrix_le_lem_8 _ le) fun le => CombinatoricsGraphNs280.matrix_le_lem_8 _ le
theorem tendsto_eq_lem_52 (hx : x.Chain2) (hx' : x'.Chain2) (h : CombinatoricsGraphNs962 I x x') :
    Tendsto (fun k => integralDef_18 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (integralDef_18 I x x')) :=
  CombinatoricsGraphNs280.tendsto_eq_lem_52 hx hx' h.1 h.2.1
end ConvexMeasureNs406

theorem ConvexMeasureNs2058.convex_measure_eq_lem_3622 (m : ConvexMeasureNs2058 matrixDef_658) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.Chain2) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, h⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, close⟩ := CombinatoricsGraphNs280.convex_measure_exists_lem_392 m h (half_pos hε)
  have lim : Tendsto (fun k : ℕ => (∑ n ∈ I, ConvexMeasureTypeclass.size n : ℝ) / 2 ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨k, hk⟩ := (lim.eventually_lt_const hδ).exists
  refine ⟨k, fun k' le => ?_⟩
  have sub := CombinatoricsGraphNs280.combinatorics_graph_subset_lem_16 le (subset_refl I)
  rw [dist_comm]
  exact (close (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k' I) _ _ (CombinatoricsGraphNs280.combinatorics_graph_le_lem_500 sub) (CombinatoricsGraphNs280.combinatorics_graph_le_lem_500 subset_rfl)
    ((CombinatoricsGraphNs280.sum_le_lem_390 le sub).trans hk.le)).trans_lt (half_lt_self hε)
theorem ConvexMeasureNs2058.tendsto_eq_lem_544 (m : ConvexMeasureNs2058 matrixDef_658) {I : Finset CombinatoricsGraphNs16} {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (ConvexMeasureStruct2 matrixDef_658), (∀ k, ConvexMeasureNs1526 (h k)) ∧
      ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.Chain2 → x.ConvexMeasureNs1992 I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, core_arithmetic_eq_lem_22754, lim⟩ := CombinatoricsGraphNs280.tendsto_eq_lem_382 hg
  refine ⟨h, fun k => ⟨_, core_arithmetic_eq_lem_22754 k⟩, fun x _ on => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, close⟩ := CombinatoricsGraphNs280.convex_measure_exists_lem_392 m on (half_pos hε)
  filter_upwards [lim.eventually_lt_const hδ] with k hk
  have le := CombinatoricsGraphNs280.combinatorics_graph_le_lem_500 (k := k) (I := I) subset_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, CombinatoricsGraphNs280.sum_lt_lem_6 k x, CombinatoricsGraphNs280.convex_measure_eq_lem_7282]
  exact (close (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (g.symm ∘ CombinatoricsGraphNs16.approx k) _ (fun _ _ e => hg.core_arithmetic_eq_lem_90.2 _ _ (le e))
    (fun a b e => @le ((h k)⁻¹ a) ((h k)⁻¹ b) ((core_arithmetic_eq_lem_22754 k).core_arithmetic_eq_lem_90.2 a b e)) hk.le).trans_lt (half_lt_self hε)

end PlacedTensorLiouville
