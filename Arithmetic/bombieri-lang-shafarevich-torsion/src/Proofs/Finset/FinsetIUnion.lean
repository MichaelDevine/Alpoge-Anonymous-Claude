module
public import Proofs.Submodule.SubmoduleIdealLocalRing

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs109

theorem aux_lem_22312 : submoduleFinsetDef := by
  intro k A M _ _ _ _ _ _ _ V hV
  classical
  refine ⟨(associatedPrimes.finite A M).toFinset.image fun P ↦ V ⊓ P.restrictScalars k, ?_, ?_⟩
  · simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    rintro _ ⟨P, hP, rfl⟩ hle
    exact hV P hP fun x hx ↦ (hle hx).2
  · intro c hc hF
    by_contra h
    have hmem : c ∈ ⋃ P ∈ associatedPrimes A M, (P : Set A) := by
      rw [biUnion_associatedPrimes_eq_compl_regular A M]
      exact h
    obtain ⟨P, hP, h_step_48520⟩ := Set.mem_iUnion₂.mp hmem
    exact hF _ (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hP)) ⟨hc, h_step_48520⟩

end aux_sym_5167.aux_sym_6953.AuxNs109
