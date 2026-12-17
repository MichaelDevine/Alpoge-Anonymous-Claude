module
public import Proofs.MvPolynomial.MvpolyMatrixComplex52

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

open Matrix

theorem aux_lem_14862 : auxDef_6887 := by
  intro hB hE h_step_51950 hInj aux_sym_5952 g
  obtain ⟨K, hK, h_step_42058⟩ := hE g
  refine ⟨K, hK, fun M hM aux_sym_2075 τ τ' hτ hτ' h_step_1732 => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ aux_sym_2075
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ aux_sym_2075
  have h_step_30331 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 h_step_1732
  obtain ⟨R, b, hF'⟩ := h_step_51950 g τ τ' hτ hτ' (h_step_42058 M hM hKM τ τ' hτ hτ' h_step_30331)
  have aux_sym_9320 : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ aux_sym_728 τ M p q + b =
      aux_sym_728 τ' M p q + ((2 : ℕ) : ℂ) • aux_sym_8733 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (aux_sym_728 τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := h_step_30331 p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact aux_sym_5952 g M τ τ' R b hM h2 hτ hτ' hF' aux_sym_9320

end aux_sym_5167.aux_sym_6953
