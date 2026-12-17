module

public import Proofs.Measure.MeasureIntegrableIntegralEqZero4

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
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := (x.anti.comp_monotone (Subtype.mono_coe _)).directed_ge
  have aux_sym_7911 := aux_sym_7861.i_inf_lem_3 dir
  rw [show ⨅ b : Iio a, x.step b = x.step a from ((x.left a).trans iInf_subtype').symm] at aux_sym_7911
  obtain ⟨_, ⟨b₀, rfl⟩, -, h₀⟩ := aux_sym_7911.exists_between (lt_add_of_pos_right _ hε)
  obtain ⟨b, hb, h₁, h₂⟩ := hD.exists_between (show b₀.1 < a from b₀.2)
  refine ⟨b, hb, ?_⟩
  have := aux_sym_5520 (x.anti h₁.le)
  rw [aux_eq_lem_3923 (x.anti h₂.le)]
  linarith

theorem aux_mem_lem_1457 {S : Set L} (hS : aux_decl_224 S ⊆ S) : IsClosed {x : aux_sym_6440 L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun x y hx lim a => ?_
  obtain ⟨k, -, conv⟩ := tendsto_nhds_exists_lem_2 lim
  have mem : ∀ᵐ b, y.step b ∈ S := by
    filter_upwards [conv] with b hb
    refine hS fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hb.eventually (gt_mem_nhds hε)).exists
    exact ⟨_, hx (k n) b, by rwa [aux_eq_lem_10867]⟩
  refine hS fun ε hε => ?_
  obtain ⟨b, hb, aux_sym_3679⟩ := aux_lt_lem_663 y (Measure.dense_of_ae mem) a hε
  exact ⟨_, hb, aux_sym_3679⟩

theorem aux_sym_320 : IsClosed {p : aux_sym_6440 L × aux_sym_6440 L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun p q hp lim => ?_
  obtain ⟨k, hk, h_step_55429⟩ := tendsto_nhds_exists_lem_2 lim.fst_nhds
  obtain ⟨m, hm, h_step_29105⟩ := tendsto_nhds_exists_lem_2 (lim.snd_nhds.comp hk.tendsto_atTop)
  have le : ∀ᵐ a, q.1.step a ≤ q.2.step a := by
    filter_upwards [h_step_55429, h_step_29105] with a h₁ h₂
    exact le_of_tendsto_eventually_lem_5 (h₁.comp hm.tendsto_atTop) h₂ (.of_forall fun n => hp (k (m n)) a)
  exact aux_le_lem_4960 (Measure.dense_of_ae le) fun _ h => h

end aux_sym_6440.AuxNs6457
end aux_sym_4249
