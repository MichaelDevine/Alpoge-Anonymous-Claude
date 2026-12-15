module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart70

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
  have e : ⨅ b : Iio a, x.step b = x.step a := by rw [x.left, iInf_subtype']
  have hT := CoreArithmeticExtendNs4.tendsto_eq_lem_404 (a := fun b : Iio a => x.step b) fun b c h => x.anti h
  rw [e] at hT
  obtain ⟨⟨b₀, h₀⟩, hb⟩ := eventually_atTop.1 (hT.eventually_lt_const (lt_add_of_pos_right _ hε))
  obtain ⟨b, h_step_hyp_39484, h1, h2⟩ := hD.exists_between h₀
  refine ⟨b, h_step_hyp_39484, ?_⟩
  rw [convex_measure_eq_lem_1834 (x.anti h2.le)]
  linarith [hb ⟨b, h2⟩ h1.le]

theorem closed_abs_mem_lem_2 {S : Set L} (hS : core_arithmetic_eq_lem_154 S ⊆ S) :
    IsClosed {x : FilteredRingGrading L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun u p hu hp => ?_
  obtain ⟨k, -, hk⟩ := tendsto_eq_lem_116 hp
  have good : ∀ᵐ a, p.step a ∈ S := hk.mono fun a ha => hS fun ε hε => by
    obtain ⟨n, hn⟩ := (ha.eventually_lt_const hε).exists
    exact ⟨_, hu (k n) a, by rwa [convex_measure_le_lem_2826]⟩
  refine fun a => hS fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := convex_measure_exists_lem_268 p (Measure.dense_of_ae good) a hε
  exact ⟨_, hb, hab⟩

theorem closed_abs_eq_zero_lem : IsClosed {p : FilteredRingGrading L × FilteredRingGrading L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun u p hu hp => ?_
  obtain ⟨k, hk, h1⟩ := tendsto_eq_lem_116 ((continuous_fst.tendsto p).comp hp)
  obtain ⟨k', hk', h2⟩ :=
    tendsto_eq_lem_116 (((continuous_snd.tendsto p).comp hp).comp hk.tendsto_atTop)
  have good : ∀ᵐ t, p.1.step t ≤ p.2.step t := by
    filter_upwards [h1, h2] with t ha hb
    exact convex_measure_le_of_tendsto_lem_22 (ha.comp hk'.tendsto_atTop) hb (.of_forall fun n => hu (k (k' n)) t)
  intro t
  rw [p.2.left t]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc⟩ := (Measure.dense_of_ae good).exists_between hb
  exact (p.1.anti hbc.2.le).trans (hc.trans (p.2.anti hbc.1.le))

end FilteredRingGrading.ConvexMeasureNs2082
end PlacedTensorLiouville
