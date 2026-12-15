module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs168SumExists262
public import Proofs.AbelianHeights.AbelianHeightsNs164AbelianHeights370

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164
open NumberField IsDedekindDomain

theorem polynomial_rings_prop_lem_496 (h_step_hyp_8508 : AbelianHeightsNs50) (h_step_hyp_5896 : ArtinGaloisNs2570) :
    IsAbelianHeightsEqPred302 := by
  intro h_step_hyp_13586 h_step_hyp_45946 h_step_hyp_54796 h_step_hyp_41094 hUp h_step_hyp_36928 h_step_hyp_60278 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ h_lt_hyp_894 hy _ hInt
    h_step_hyp_31798 sumDef_264 halg
  have val_prod_le_lem_4 : ∃ x : Fin g → mvpolyPolyDef_804 hM ρ, IsTranscendenceBasis L x :=
    ⟨fun i => (m₀.coord i : mvpolyPolyDef_804 hM ρ), m₀.isTranscendenceBasis⟩
  obtain ⟨S, hS⟩ := h_step_hyp_8508 h_step_hyp_13586 h_step_hyp_45946 h_step_hyp_41094 hUp g M hM L F ρ δ h_lt_hyp_894 h_step_hyp_31798 halg val_prod_le_lem_4
  obtain ⟨L₁, _, _, a₁, h⟩ := abelian_heights_eq_lem_844 L (mvpolyPolyDef_804 hM ρ)
    (fun L' K' _ _ _ _ _ _ w' => IsMvpolyPolyPropPred146 hM ρ δ K' w') S hS
    (fun w _ => h_step_hyp_5896 h_step_hyp_45946 hUp h_step_hyp_36928 h_step_hyp_60278 g M hM L F ρ δ h_lt_hyp_894 h_step_hyp_31798 halg val_prod_le_lem_4 w)
  refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hb c hc j hj w' => ?_⟩
  have h_step_hyp_15650 : j = b.comp a₁ :=
    RingHom.ext fun x => (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hb.1) x)
  subst h_step_hyp_15650
  exact CombinatoricsGraphNs168.combinatorics_graph_eq_lem_2160 h_step_hyp_54796 g M hM L y F ρ m m₀ a N₁ δ hy hInt sumDef_264 halg L' K' _ hb w'
    (h L' K' b hb _ hj w') c hc

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164
