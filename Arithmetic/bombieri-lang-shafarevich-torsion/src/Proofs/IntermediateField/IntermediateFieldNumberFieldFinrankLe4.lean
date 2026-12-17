import Proofs.IntermediateField.IntermediateFieldRingHomSubgroup

namespace AuxNs1944.AuxNs5077

open NumberField Module IntermediateField

theorem finrank_le_of_number_field_lem_19 (k : Type) [Field k] [NumberField k] :
    finrank ℚ (normalClosure ℚ k aux_sym_4014) ≤ finrank ℚ k ^ finrank ℚ k := by
  classical
  have key : ∀ s : Finset (k →ₐ[ℚ] aux_sym_4014),
      finrank ℚ (⨆ f ∈ s, f.fieldRange : AuxStruct297) ≤ finrank ℚ k ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ f ∈ (∅ : Finset (k →ₐ[ℚ] aux_sym_4014)), f.fieldRange : AuxStruct297) = ⊥ by simp]
      simp
    | insert f s hf ih =>
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hf, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm
  have := key Finset.univ
  rw [Finset.card_univ, AlgHom.card] at this
  rwa [show normalClosure ℚ k aux_sym_4014 = ⨆ f ∈ (Finset.univ : Finset (k →ₐ[ℚ] aux_sym_4014)), f.fieldRange by
    simp [normalClosure_def]]

end AuxNs1944.AuxNs5077
