import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

section

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [AuxNs699 k F] [AuxNs699 k E]

private theorem aux_lt_lem_1241 (hS : finrankFinsetSumDef) (P : aux_sym_9762 k F) :
    ∃ Q : aux_sym_9762 k E, Q.aux_sym_277 F = P ∧ 0 < Q.aux_sym_5212 F := by
  obtain ⟨S, hmem, hsum⟩ := hS k F E P
  have aux_sym_8036 : ∑ Q ∈ S, Q.aux_sym_5212 F ≠ 0 := by
    rw [hsum]
    exact Module.finrank_pos.ne'
  obtain ⟨Q, hQ, h_step_17208⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_8036
  exact ⟨Q, (hmem Q).mpr hQ, Nat.pos_of_ne_zero h_step_17208⟩

private theorem alg_hom_iff_lem_66 (hR : algHomDef_252) (hS : finrankFinsetSumDef) (hI : auxDef_4706) (D : AuxNs84 k F)
    (D' : AuxNs84 k E) (hD : ∀ Q : aux_sym_9762 k E, D' Q = (Q.aux_sym_5212 F : ℤ) * D (Q.aux_sym_277 F)) (f : F) :
    algebraMap F E f ∈ aux_sym_2217 k D' ↔ f ∈ aux_sym_2217 k D := by
  rw [hI k E, hI k F]
  by_cases hf : f = 0
  · subst hf
    simp [aux_sym_9762.aux_decl_218]
  have hf' : algebraMap F E f ≠ 0 := (map_ne_zero _).mpr hf
  simp only [aux_sym_9762.aux_decl_218, hf, hf', false_or, hD]
  constructor
  · intro h P
    obtain ⟨Q, rfl, hpos⟩ := aux_lt_lem_1241 (E := E) hS P
    have h1 := h Q
    rw [hR k F E Q f hf] at h1
    have h_step_47541 : (0 : ℤ) < Q.aux_sym_5212 F := by exact_mod_cast hpos
    nlinarith
  · intro h Q
    rw [hR k F E Q f hf]
    have h1 := h (Q.aux_sym_277 F)
    have hnn : (0 : ℤ) ≤ Q.aux_sym_5212 F := by positivity
    nlinarith

end

theorem aux_lem_10909 : auxDef_3773 := by
  intro hR hS hI _ _ _ _ _ k F E _ _ _ _ _ _ _ _ _ _ D D' hD f
  exact alg_hom_iff_lem_66 hR hS hI D D' hD f

end aux_sym_5167.AuxNs6291
