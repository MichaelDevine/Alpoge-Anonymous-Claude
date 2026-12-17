module

public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly60

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

private theorem mem_of_ideal_lem_43 {R : Type} [CommRing R] {I P Q : Ideal R}
    (hP : P ∈ I.minimalPrimes) (hQ : Q ∈ I.minimalPrimes) (aux_sym_8036 : Q ≠ P) :
    ∃ s ∈ Q, s ∉ P := by
  have hP' : Minimal (fun q : Ideal R ↦ q.IsPrime ∧ I ≤ q) P := hP
  have hQ' : Minimal (fun q : Ideal R ↦ q.IsPrime ∧ I ≤ q) Q := hQ
  exact SetLike.not_le_iff_exists.1 fun h ↦ aux_sym_8036 (le_antisymm h (hP'.2 hQ'.1 h))

theorem aux_lem_15378 : idealDef_96 := by
  intro R _ _ I P hP
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
  have hsep : ∀ Q ∈ hfin.toFinset.erase P, ∃ s ∈ Q, s ∉ P := fun Q hQ ↦ by
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hQ
    exact mem_of_ideal_lem_43 hP hQ.2 hQ.1
  choose! s h_step_1917 hsP using hsep
  have : P.IsPrime := hP.1.1
  refine ⟨∏ Q ∈ hfin.toFinset.erase P, s Q, fun hmem ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨Q, hQ, h⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact hsP Q hQ h
  · have h_step_3470 : (∏ Q ∈ hfin.toFinset.erase P, s Q) * f ∈ I.radical := by
      rw [← Ideal.sInf_minimalPrimes]
      refine Submodule.mem_sInf.2 fun Q hQ ↦ ?_
      by_cases hQP : Q = P
      · subst hQP
        exact Ideal.mul_mem_left _ _ hf
      · have hmem : Q ∈ hfin.toFinset.erase P := by
          rw [Finset.mem_erase, Set.Finite.mem_toFinset]
          exact ⟨hQP, hQ⟩
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s hmem
        rw [hc, mul_assoc]
        exact Ideal.mul_mem_right _ Q (h_step_1917 Q hmem)
    exact Ideal.mem_radical_iff.1 h_step_3470

end aux_sym_5167.aux_sym_6953
