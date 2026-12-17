module

public import Proofs.Topology.FilterEnnrealNnreal2
public import Proofs.Matrix.MatrixTendstoEventually17
public import Proofs.Topology.FilterEnnrealNnrealNonempty3
public import Proofs.Topology.FilterEnnrealNnrealEq2
public import Proofs.Measure.MeasureIntegrableIntegralEq59
public import Proofs.Topology.FilterEnnrealNnrealNonempty4

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

theorem aux_nonempty_lem_88 (F : Flat) (hF : F.AuxNs5223) : Nonempty (AuxNs3874 F) := by
  obtain ⟨r, hr, h_step_45126⟩ := aux_exists_lem_427 F
  have h0 : AuxNs2687 r := ⟨h_step_45126, hr.move, hr.aux_decl_49, hr.add⟩
  obtain ⟨ρ⟩ := r.aux_nonempty_lem_31
  obtain ⟨m⟩ := h0.aux_nonempty_lem_106 ρ
  refine ⟨⟨m.W.N, h0.aux_sym_127 m, m.F, h0.aux_sym_7184 m, h0.aux_lem_415 m, h0.add' m,
    aux_lem_30262 h0 m fun _ _ hd => aux_nonempty_lem_84 hF hr h0 hd, ?_⟩⟩
  intro σ κ _ _ _ s I E hs U hU
  obtain ⟨w⟩ := aux_nonempty_lem_84 hF hr h0 (disjoint_empty_right I)
  obtain ⟨V, hVU, hV, hmem⟩ := mem_nhds_iff.1 hU
  refine mem_of_superset (eventually_curry_iff.2 ?_) (Set.preimage_mono hVU)
  filter_upwards [tendsto_nhds_of_finset_lem_5 h0 m w.A s ⟨fun i => ⟨(hs.1 i).1, (hs.1 i).2.1⟩, hs.2⟩
    (hV.mem_nhds hmem), eventually_gt_atTop 0] with L hL h_step_14704
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul] at hL
    exact .of_forall fun j => by simpa [logFinsetCardDef_15] using hL
  have t := ((hr.aux_sym_2084 hF s I E hs (Nat.cast_pos.2 h_step_14704)).sub_const
    ((L : ℝ) * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
  rw [← mul_sub] at t
  exact (t.congr fun j => by simp only [logFinsetCardDef_15]; ring) (hV.mem_nhds hL)

end aux_sym_4249.AuxNs65
