module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyMatrixPart4

@[expose] public section

namespace Arithmetic2.AbelianHeights

open Matrix

theorem core_arithmetic_eq_lem_11492 : IsPolynomialRingsEqPred768 := by
  intro hB hE h_step_hyp_58680 hInj matrix_eq_zero_lem_168 g
  obtain ⟨K, hK, h_exp_le_hyp_114⟩ := hE g
  refine ⟨K, hK, fun M hM log_height_le_lem_26 τ τ' hτ hτ' h_step_hyp_2004 => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ log_height_le_lem_26
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ log_height_le_lem_26
  have h_exists_hyp_262 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 h_step_hyp_2004
  obtain ⟨R, b, hF'⟩ := h_step_hyp_58680 g τ τ' hτ hτ' (h_exp_le_hyp_114 M hM hKM τ τ' hτ hτ' h_exists_hyp_262)
  have val_fld_5684 : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ polynomialRingsDef_88 τ M p q + b =
      polynomialRingsDef_88 τ' M p q + ((2 : ℕ) : ℂ) • matrixMatrixDef_236 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (polynomialRingsDef_88 τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := h_exists_hyp_262 p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact matrix_eq_zero_lem_168 g M τ τ' R b hM h2 hτ hτ' hF' val_fld_5684

end Arithmetic2.AbelianHeights
