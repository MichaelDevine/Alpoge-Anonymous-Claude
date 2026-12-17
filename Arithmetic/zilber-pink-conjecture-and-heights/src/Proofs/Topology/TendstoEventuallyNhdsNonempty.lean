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
  obtain ⟨r, hr, hs⟩ := aux_exists_lem_427 F
  have h0 : AuxNs2687 r := ⟨hs, hr.move, hr.aux_decl_49, hr.add⟩
  obtain ⟨ρ⟩ := r.aux_nonempty_lem_31
  obtain ⟨m⟩ := h0.aux_nonempty_lem_106 ρ
  have hw : ∀ I I', Disjoint I I' → Nonempty (MatrixFinsetStruct r I I') := fun _ _ hd => aux_nonempty_lem_84 hF hr h0 hd
  refine ⟨⟨m.W.N, h0.aux_sym_127 m, m.F, h0.aux_sym_7184 m, h0.aux_lem_415 m, h0.add' m, aux_lem_30262 h0 m hw, ?_⟩⟩
  intro σ κ _ _ _ s I E aux_sym_6589
  obtain ⟨w⟩ := hw I ∅ (disjoint_empty_right I)
  have aux_sym_5952 := tendsto_nhds_of_finset_lem_5 h0 m w.A s ⟨fun i => ⟨(aux_sym_6589.1 i).1, (aux_sym_6589.1 i).2.1⟩, aux_sym_6589.2⟩
  have inner : ∀ᶠ L : ℕ in atTop, Tendsto (fun j => logFinsetCardDef_15 (auxDef_11793 F.toAuxStruct18 (finsetDef_206 E j L)) s I j L) aux_sym_265
      (𝓝 ((Fintype.card σ : ℝ) * (L * (Real.log (auxDef_1352 r s (1 / L)) - Real.log (Fintype.card σ))))) := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    rcases isEmpty_or_nonempty σ with hσ | hσ
    · simp [logFinsetCardDef_15]
    · have := ((hr.aux_sym_2084 hF s I E aux_sym_6589 (L := L) (by exact_mod_cast hL)).sub_const
        (L * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
      convert this using 2 <;> first | (unfold logFinsetCardDef_15; ring) | ring
  intro U hU
  obtain ⟨V, hVU, hV, hm⟩ := mem_nhds_iff.1 hU
  have : ∀ᶠ L : ℕ in atTop, ∀ᶠ j in (aux_sym_265 : Filter ℕ), logFinsetCardDef_15 (auxDef_11793 F.toAuxStruct18 (finsetDef_206 E j L)) s I j L ∈ U := by
    filter_upwards [inner, aux_sym_5952 (hV.mem_nhds hm)] with L h₁ h₂
    exact Filter.mem_of_superset (h₁ (hV.mem_nhds h₂)) fun j hj => hVU hj
  exact this

end aux_sym_4249.AuxNs65
