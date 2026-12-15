module
public import Proofs.MatrixLinear.PolynomialRingsNs28IdealPrimeStruct18

@[expose] public section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs28

theorem prime_mem_lem_30 : IsSubmodulePrimeExistsPred := by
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
    obtain ⟨P, hP, h_step_hyp_54798⟩ := Set.mem_iUnion₂.mp hmem
    exact hF _ (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hP)) ⟨hc, h_step_hyp_54798⟩

end Arithmetic2.AbelianHeights.PolynomialRingsNs28
