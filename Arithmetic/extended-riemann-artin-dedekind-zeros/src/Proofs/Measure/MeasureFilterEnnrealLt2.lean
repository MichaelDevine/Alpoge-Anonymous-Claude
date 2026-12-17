module

public import Proofs.Measure.MeasureIntegrableIntegralEqZero8

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440.AuxNs6457
variable {L : Type*} [aux_sym_7861 L]
open AuxStruct315

theorem aux_lt_lem_663 (x : aux_sym_6440 L) {D : Set ℝ} (hD : Dense D) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ D, aux_decl_247 (x.step a) (x.step b) < ε := by
  have e : ⨅ b : Iio a, x.step b = x.step a := by rw [x.left, iInf_subtype']
  have hT := aux_sym_7861.tendsto_nhds_lem_204 (a := fun b : Iio a => x.step b) fun b c h => x.anti h
  rw [e] at hT
  obtain ⟨⟨b₀, h₀⟩, hb⟩ := eventually_atTop.1 (hT.eventually_lt_const (lt_add_of_pos_right _ hε))
  obtain ⟨b, h_step_34884, h1, h2⟩ := hD.exists_between h₀
  refine ⟨b, h_step_34884, ?_⟩
  rw [aux_eq_lem_3923 (x.anti h2.le)]
  linarith [hb ⟨b, h2⟩ h1.le]

theorem aux_mem_lem_1457 {S : Set L} (hS : aux_decl_224 S ⊆ S) :
    IsClosed {x : aux_sym_6440 L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun u p hu hp => ?_
  obtain ⟨k, -, hk⟩ := tendsto_nhds_exists_lem_2 hp
  have good : ∀ᵐ a, p.step a ∈ S := hk.mono fun a ha => hS fun ε hε => by
    obtain ⟨n, hn⟩ := (ha.eventually_lt_const hε).exists
    exact ⟨_, hu (k n) a, by rwa [aux_eq_lem_10867]⟩
  refine fun a => hS fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := aux_lt_lem_663 p (Measure.dense_of_ae good) a hε
  exact ⟨_, hb, hab⟩

theorem aux_sym_320 : IsClosed {p : aux_sym_6440 L × aux_sym_6440 L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun u p hu hp => ?_
  obtain ⟨k, hk, h1⟩ := tendsto_nhds_exists_lem_2 ((continuous_fst.tendsto p).comp hp)
  obtain ⟨k', hk', h2⟩ :=
    tendsto_nhds_exists_lem_2 (((continuous_snd.tendsto p).comp hp).comp hk.tendsto_atTop)
  have good : ∀ᵐ t, p.1.step t ≤ p.2.step t := by
    filter_upwards [h1, h2] with t ha hb
    exact le_of_tendsto_eventually_lem_5 (ha.comp hk'.tendsto_atTop) hb (.of_forall fun n => hu (k (k' n)) t)
  intro t
  rw [p.2.left t]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc⟩ := (Measure.dense_of_ae good).exists_between hb
  exact (p.1.anti hbc.2.le).trans (hc.trans (p.2.anti hbc.1.le))

end aux_sym_6440.AuxNs6457
end aux_sym_4249
