module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart13
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraph2Part2
import Proofs.ConvexMeasure.CombinatoricsGraphNs280MonoPart2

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
  obtain ⟨rfl, -⟩ := CombinatoricsGraphNs280.combinatorics_graph_eq_lem_4620 e
  exact Finset.disjoint_left.1 h hn hn'
theorem polynomial_rings_eq_lem_2016 (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [ConvexMeasureNs406.pull, ConvexMeasureNs406.add, ht]
  rfl

private theorem convex_measure_eq_lem_2572 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} {t : ℝ} (ht : 0 < t) :
    x.pull k t = Setoid.comap (CombinatoricsGraphNs16.approx k) (x t) := by
  simp only [ConvexMeasureNs406.pull, not_le.2 ht, ↓reduceIte]

private theorem convex_measure_le_lem_3138 {J : Finset matrixDef_658} {y z : ConvexMeasureNs406 matrixDef_658} (hy : y.Chain2) {s : ℝ}
    (hs : s ≤ 0) (hz : z.Chain2) (hzJ : z.ConvexMeasureNs1992 J) (t : ℝ) : y.core_arithmetic_eq_lem_110 J s ≤ z.core_arithmetic_eq_lem_110 J t := by
  rw [CombinatoricsGraphNs280.convex_measure_eq_lem_7132 hy hs]
  rcases le_or_gt t 0 with ht | ht
  · rw [CombinatoricsGraphNs280.convex_measure_eq_lem_7132 hz ht]
  · exact (CombinatoricsGraphNs280.combinatorics_graph_eq_lem_5412 hzJ ht).symm ▸ hzJ.pos t ht

set_option linter.unusedVariables false in
theorem convex_measure_prop_lem_1460 (hx : x.Chain2) (hx' : x'.Chain2) (h : CombinatoricsGraphNs962 I x x') :
    CombinatoricsGraphNs962 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (x.pull k) (x'.pull k) := by
  obtain ⟨hI, hI', hc⟩ := h
  obtain ⟨c, matrix_eq_zero_lem_168⟩ := CombinatoricsGraphNs280.disjoint_eq_lem_54 k hI
  obtain ⟨c', hJ'⟩ := CombinatoricsGraphNs280.disjoint_eq_lem_54 k hI'
  refine ⟨matrix_eq_zero_lem_168, hJ', fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · exact Or.inl (convex_measure_le_lem_3138 c hs c' hJ' t)
  rcases le_or_gt t 0 with ht | ht
  · exact Or.inr (convex_measure_le_lem_3138 c' ht c matrix_eq_zero_lem_168 s)
  rw [CombinatoricsGraphNs280.combinatorics_graph_eq_lem_5412 matrix_eq_zero_lem_168 hs, CombinatoricsGraphNs280.combinatorics_graph_eq_lem_5412 hJ' ht, convex_measure_eq_lem_2572 k hs, convex_measure_eq_lem_2572 k ht]
  have e := hc s t
  rw [CombinatoricsGraphNs280.combinatorics_graph_eq_lem_5412 hI hs, CombinatoricsGraphNs280.combinatorics_graph_eq_lem_5412 hI' ht] at e
  exact e.imp (fun e => CombinatoricsGraphNs280.matrix_le_lem_8 _ e) (fun e => CombinatoricsGraphNs280.matrix_le_lem_8 _ e)
theorem tendsto_eq_lem_52 (hx : x.Chain2) (hx' : x'.Chain2) (h : CombinatoricsGraphNs962 I x x') :
    Tendsto (fun k => integralDef_18 (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (integralDef_18 I x x')) :=
  CombinatoricsGraphNs280.tendsto_eq_lem_52 hx hx' h.1 h.2.1
end ConvexMeasureNs406

theorem ConvexMeasureNs2058.convex_measure_eq_lem_3622 (m : ConvexMeasureNs2058 matrixDef_658) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.Chain2) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, hI⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hF⟩ := CombinatoricsGraphNs280.convex_measure_exists_lem_392 m hI (half_pos hε)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ n ∈ I, ConvexMeasureTypeclass.size n : ℝ) / δ) one_lt_two
  refine ⟨k, fun n hn => ?_⟩
  have matrix_eq_zero_lem_168 : CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I ⊆ CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 n I := CombinatoricsGraphNs280.combinatorics_graph_subset_lem_16 hn subset_rfl
  rw [div_lt_iff₀ hδ] at hk
  rw [CombinatoricsGraphNs280.sum_lt_lem_6, CombinatoricsGraphNs280.sum_lt_lem_6, dist_comm]
  refine lt_of_le_of_lt (hF (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 n I) (CombinatoricsGraphNs16.approx k) (CombinatoricsGraphNs16.approx n)
    (CombinatoricsGraphNs280.combinatorics_graph_le_lem_500 matrix_eq_zero_lem_168) (CombinatoricsGraphNs280.combinatorics_graph_le_lem_500 subset_rfl)
    ((CombinatoricsGraphNs280.sum_le_lem_390 hn matrix_eq_zero_lem_168).trans ?_)) (half_lt_self hε)
  rw [div_le_iff₀ (by positivity)]
  linarith
theorem ConvexMeasureNs2058.tendsto_eq_lem_544 (m : ConvexMeasureNs2058 matrixDef_658) {I : Finset CombinatoricsGraphNs16} {g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (ConvexMeasureStruct2 matrixDef_658), (∀ k, ConvexMeasureNs1526 (h k)) ∧
      ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.Chain2 → x.ConvexMeasureNs1992 I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, hh, hlim⟩ := CombinatoricsGraphNs280.tendsto_eq_lem_382 hg
  refine ⟨h, fun k => ⟨_, hh k⟩, fun x _ hx => Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hF⟩ := CombinatoricsGraphNs280.convex_measure_exists_lem_392 m hx (half_pos hε)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim δ hδ
  refine ⟨K, fun k hk => ?_⟩
  have e₁ : (x.move g).pull k = CombinatoricsGraphNs280.monoDef (g.symm ∘ CombinatoricsGraphNs16.approx k) x := rfl
  rw [e₁, CombinatoricsGraphNs280.sum_lt_lem_6, CombinatoricsGraphNs280.convex_measure_eq_lem_7282, Real.dist_0_eq_abs,
    abs_of_nonneg dist_nonneg]
  refine lt_of_le_of_lt (hF (CombinatoricsGraphNs16.core_arithmetic_prop_lem_58 k I) _ _ (fun ω ω' hω => ?_) (fun ω ω' hω => ?_) ?_)
    (half_lt_self hε)
  · exact (Renaming.core_arithmetic_eq_lem_90 hg).2 _ _ (CombinatoricsGraphNs280.combinatorics_graph_le_lem_500 subset_rfl hω)
  · exact CombinatoricsGraphNs280.combinatorics_graph_le_lem_500 subset_rfl ((Renaming.core_arithmetic_eq_lem_90 (hh k)).2 _ _ hω)
  · exact (le_abs_self _).trans (by simpa using (hK k hk).le)

end PlacedTensorLiouville
