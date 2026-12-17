import Proofs.Scheme.MeasureSchemeNumberFieldDefs

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential AuxNs2369 TopologicalSpace
open scoped TensorProduct

theorem aux_lem_6128 : auxDef_10510 := by
  intro aux_sym_6199 hI E A _ _ _ _ _ _ C _ _ 𝒳 f i hM U hU
  obtain ⟨_, e, hg, he, hr, -, -⟩ := hI E A C 𝒳 f i hM
  have := hM.proper
  have : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ((U x : 𝒳.Opens) : Set 𝒳))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hU x⟩)
  refine ⟨s.card, fun k => (s.equivFin.symm k).1, fun W hW => ?_⟩
  obtain ⟨x, hx⟩ := (aux_sym_6199.centre A 𝒳 f (W.comap e.toRingHom) fun a => by
    rw [ValuationSubring.mem_comap]
    change e (aux_sym_391 f a) ∈ W
    rw [he]
    exact hW a).exists
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  refine ⟨s.equivFin ⟨z, hz⟩, fun h a => ?_⟩
  have hxU : x ∈ U (s.equivFin.symm (s.equivFin ⟨z, hz⟩)).1 := by simpa using hxz
  have g : genericPoint 𝒳 ∈ U (s.equivFin.symm (s.equivFin ⟨z, hz⟩)).1 := hg ▸ h
  rw [← hr _ g h a]
  exact hx.1 (((aux_sym_6199.sections A 𝒳 f _ g).2.1 _).1 ⟨g, a, rfl⟩ x hxU)

end aux_sym_5167.AuxNs6225.aux_sym_956
