import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

theorem aux_lem_9793 : auxDef_11750 := by
  intro _ h_step_7988 h_step_28045 h_step_36498 h_step_49761 M Γ Γ'
  by_contra aux_sym_8036
  obtain ⟨t, ht, hfd⟩ := M.function.1
  obtain ⟨Z⟩ := h_step_36498 M Γ t ht
  obtain ⟨Z'⟩ := h_step_36498 M Γ' t ht
  have h1 := (h_step_49761 M Γ t Z ht).1
  have h2 := (h_step_49761 M Γ' t Z' ht).1
  let h_step_55407 : (Z.S ⊕ Z'.S) → aux_sym_2892 M := Sum.elim (fun _ => Γ) (fun _ => Γ')
  let aux_sym_6353 : ∀ i, ValuationSubring (h_step_55407 i).L := fun i =>
    Sum.rec (motive := fun i => ValuationSubring (h_step_55407 i).L) (fun q => q.1) (fun q => q.1) i
  let Af : (Z.S ⊕ Z'.S) → Subalgebra M.O M.K := Sum.elim (fun q => Z.A q.1) (fun q => Z'.A q.1)
  let aux_sym_6746 : ∀ i, (h_step_55407 i).V := fun i =>
    Sum.rec (motive := fun i => (h_step_55407 i).V) (fun q => Z.t q.1) (fun q => Z'.t q.1) i
  have h_step_41252 : ∀ i, aux_decl_578 (h_step_55407 i) (aux_sym_6353 i) (Af i) ∧ aux_decl_540 t (Af i) (aux_sym_6746 i).1 := by
    rintro (q | q)
    · exact Z.germ q.1 (Z.divisor.1 q.1 q.2)
    · exact Z'.germ q.1 (Z'.divisor.1 q.1 q.2)
  have hinj : Function.Injective Af := by
    rintro (q | q) (q' | q') h
    · have e1 := (Z.germ q.1 (Z.divisor.1 q.1 q.2)).1.image
      have e2 := (Z.germ q'.1 (Z.divisor.1 q'.1 q'.2)).1.image
      have : Z.A q.1 = Z.A q'.1 := h
      rw [this, e2] at e1
      exact congrArg Sum.inl (Subtype.ext (SetLike.coe_injective e1.symm))
    · exact absurd ((h_step_7988 M Γ Γ' _ _ _ _ (Z.germ q.1 (Z.divisor.1 q.1 q.2)).1
        (Z'.germ q'.1 (Z'.divisor.1 q'.1 q'.2)).1).2 h) aux_sym_8036
    · exact absurd ((h_step_7988 M Γ' Γ _ _ _ _ (Z'.germ q.1 (Z'.divisor.1 q.1 q.2)).1
        (Z.germ q'.1 (Z.divisor.1 q'.1 q'.2)).1).2 h).symm aux_sym_8036
    · have e1 := (Z'.germ q.1 (Z'.divisor.1 q.1 q.2)).1.image
      have e2 := (Z'.germ q'.1 (Z'.divisor.1 q'.1 q'.2)).1.image
      have : Z'.A q.1 = Z'.A q'.1 := h
      rw [this, e2] at e1
      exact congrArg Sum.inr (Subtype.ext (SetLike.coe_injective e1.symm))
  have hle := h_step_28045 M (Z.S ⊕ Z'.S) h_step_55407 aux_sym_6353 Af t (fun i => (h_step_41252 i).1) hinj ht aux_sym_6746
    (fun i => (h_step_41252 i).2)
  rw [Fintype.sum_sum_type] at hle
  have s1 : (∑ q : Z.S, aux_sym_5593 M.auxDef_206 (aux_sym_6353 (Sum.inl q)) ((h_step_55407 (Sum.inl q)).ρ (aux_sym_6746 (Sum.inl q))))
      = ∑ Q ∈ Z.S, aux_sym_5593 M.auxDef_206 Q (Γ.ρ (Z.t Q)) :=
    Finset.sum_coe_sort Z.S (fun Q => aux_sym_5593 M.auxDef_206 Q (Γ.ρ (Z.t Q)))
  have s2 : (∑ q : Z'.S, aux_sym_5593 M.auxDef_206 (aux_sym_6353 (Sum.inr q)) ((h_step_55407 (Sum.inr q)).ρ (aux_sym_6746 (Sum.inr q))))
      = ∑ Q ∈ Z'.S, aux_sym_5593 M.auxDef_206 Q (Γ'.ρ (Z'.t Q)) :=
    Finset.sum_coe_sort Z'.S (fun Q => aux_sym_5593 M.auxDef_206 Q (Γ'.ρ (Z'.t Q)))
  rw [s1, s2, h1, h2] at hle
  have hpos : 0 < Module.finrank (IntermediateField.adjoin M.F {t}) M.K := Module.finrank_pos
  omega

end aux_sym_5167.AuxNs2369
