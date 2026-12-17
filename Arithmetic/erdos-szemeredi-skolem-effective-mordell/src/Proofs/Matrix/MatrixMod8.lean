module
public import Proofs.Matrix.MatrixDetComplex44

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix

theorem aux_lem_26321 (hL : matrixDetComplexDef_17)
    (hN : matrixDetComplexDef_25) : matrixDetComplexDef_38 := by
  intro g
  obtain ⟨K₁, hK₁, hL'⟩ := hL g
  obtain ⟨K₂, hK₂, hN'⟩ := hN g
  refine ⟨K₁ * K₂, Nat.mul_pos hK₁ hK₂, fun M hM aux_sym_2075 γ hγ hcong τ hτ A h hθ => ?_⟩
  obtain ⟨hunit, rfl⟩ :=
    hL' M hM (dvd_trans (Dvd.intro K₂ rfl) aux_sym_2075) γ hγ hcong τ hτ A h hθ
  have h0 := hN' M hM (dvd_trans (Dvd.intro_left K₁ rfl) aux_sym_2075) γ hγ hcong τ hτ _ h hθ
  rw [h0, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hunit.ne_zero]

end aux_sym_5167.aux_sym_6953
