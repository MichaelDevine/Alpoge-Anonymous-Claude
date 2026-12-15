module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem ConvexMeasureNs90.convex_measure_eq_of_prime_zmod_lem_24 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W) (hp : 3 ≤ p)
    (h_step_hyp_47430 : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p = Set.Ioo 1 (p : ℝ)) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (h_step_hyp_3590 : ConvexMeasureNs1140 p (core_arithmetic_prop_lem_2 p γ))
    {e : towerBound → ZMod p} (he : MatrixLinearNs1134 e) : D.zmod_eq_of_measurable_lem_2 (core_arithmetic_prop_lem_2 p γ) e = D.zmod_eq_of_measurable_lem_2 γ e := by
  refine D.congr h_step_hyp_3590 hγ he ?_
  have h1 : D.m {1} = 0 := by
    rw [D.convex_measure_eq_lem_2316 hp]
    unfold zmodDef_38
    rw [withDensity_apply _ (measurableSet_singleton 1)]
    apply setLIntegral_measure_zero
    rw [Measure.restrict_apply (measurableSet_singleton 1)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have h2 : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.log_eq_zero_lem_28.2.1
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_ (measure_union_null h1 h2)
  intro μ hμ
  simp only [Set.mem_setOf_eq] at hμ
  by_contra hc
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_compl_iff, not_or, not_not] at hc
  apply hμ
  unfold core_arithmetic_prop_lem_2
  have hm : μ ∈ Set.Ioo 1 (p : ℝ) := ⟨lt_of_le_of_ne hc.2.1 (Ne.symm hc.1), hc.2.2⟩
  rw [h_step_hyp_47430, Set.indicator_of_mem hm]

end AnalyticZeroFree
