module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart26

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading.ConvexMeasureNs2082
variable {L : Type*} [CoreArithmeticExtendNs4 L]
open ConvexMeasureNs2062

theorem convex_measure_exists_lem_268 (x : FilteredRingGrading L) {D : Set ℝ} (hD : Dense D) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ D, convexMeasureDef_34 (x.step a) (x.step b) < ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := (x.anti.comp_monotone (Subtype.mono_coe _)).directed_ge
  have cont_mem_lem_26 := CoreArithmeticExtendNs4.convex_measure_eq_lem_1810 dir
  rw [show ⨅ b : Iio a, x.step b = x.step a from ((x.left a).trans iInf_subtype').symm] at cont_mem_lem_26
  obtain ⟨_, ⟨b₀, rfl⟩, -, h₀⟩ := cont_mem_lem_26.exists_between (lt_add_of_pos_right _ hε)
  obtain ⟨b, hb, h₁, h₂⟩ := hD.exists_between (show b₀.1 < a from b₀.2)
  refine ⟨b, hb, ?_⟩
  have := convex_measure_le_lem_2072 (x.anti h₁.le)
  rw [convex_measure_eq_lem_1834 (x.anti h₂.le)]
  linarith

theorem closed_abs_mem_lem_2 {S : Set L} (hS : core_arithmetic_eq_lem_154 S ⊆ S) : IsClosed {x : FilteredRingGrading L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun x y hx lim a => ?_
  obtain ⟨k, -, conv⟩ := tendsto_eq_lem_116 lim
  have mem : ∀ᵐ b, y.step b ∈ S := by
    filter_upwards [conv] with b hb
    refine hS fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hb.eventually (gt_mem_nhds hε)).exists
    exact ⟨_, hx (k n) b, by rwa [convex_measure_le_lem_2826]⟩
  refine hS fun ε hε => ?_
  obtain ⟨b, hb, sum_ne_zero_of_abs_lem⟩ := convex_measure_exists_lem_268 y (Measure.dense_of_ae mem) a hε
  exact ⟨_, hb, sum_ne_zero_of_abs_lem⟩

theorem closed_abs_eq_zero_lem : IsClosed {p : FilteredRingGrading L × FilteredRingGrading L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun p q hp lim => ?_
  obtain ⟨k, hk, h_step_hyp_62608⟩ := tendsto_eq_lem_116 lim.fst_nhds
  obtain ⟨m, hm, h_step_hyp_33020⟩ := tendsto_eq_lem_116 (lim.snd_nhds.comp hk.tendsto_atTop)
  have le : ∀ᵐ a, q.1.step a ≤ q.2.step a := by
    filter_upwards [h_step_hyp_62608, h_step_hyp_33020] with a h₁ h₂
    exact convex_measure_le_of_tendsto_lem_22 (h₁.comp hm.tendsto_atTop) h₂ (.of_forall fun n => hp (k (m n)) a)
  exact core_arithmetic_le_lem_3214 (Measure.dense_of_ae le) fun _ h => h

end FilteredRingGrading.ConvexMeasureNs2082
end PlacedTensorLiouville
