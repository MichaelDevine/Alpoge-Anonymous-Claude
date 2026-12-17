module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly60

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

theorem aux_lem_8777 : mvpolyIdealDef_3 := by
  intro n I hI
  let M : Submonoid (MvPolynomial (Fin n) ℤ) :=
    (nonZeroDivisors ℤ).map (C : ℤ →+* MvPolynomial (Fin n) ℤ)
  have hdisj : Disjoint (I : Set (MvPolynomial (Fin n) ℤ)) M := by
    rw [Set.disjoint_left]
    intro x hx h_step_42628
    obtain ⟨c, hc, rfl⟩ := Submonoid.mem_map.mp h_step_42628
    exact nonZeroDivisors.ne_zero hc (hI c hx)
  obtain ⟨Q, hQ, hIQ, h_step_10494⟩ := Ideal.exists_le_prime_disjoint I M hdisj
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (J := Q) hIQ
  refine ⟨P, hP, fun c hc => ?_⟩
  by_contra h
  exact Set.disjoint_left.mp h_step_10494 (hPQ hc)
    (Submonoid.mem_map.mpr ⟨c, mem_nonZeroDivisors_of_ne_zero h, rfl⟩)

end aux_sym_5167.aux_sym_6953
