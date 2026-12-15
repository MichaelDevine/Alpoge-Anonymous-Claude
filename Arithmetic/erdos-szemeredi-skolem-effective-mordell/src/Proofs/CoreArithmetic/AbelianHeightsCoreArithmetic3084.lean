module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixDetExistsPart3

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix

theorem core_arithmetic_prop_lem_3084 (hL : IsMatrixDetExistsPred16)
    (hN : IsMatrixDetExistsPred22) : IsMatrixDetExistsPred38 := by
  intro g
  obtain ⟨K₁, hK₁, hL'⟩ := hL g
  obtain ⟨K₂, hK₂, hN'⟩ := hN g
  refine ⟨K₁ * K₂, Nat.mul_pos hK₁ hK₂, fun M hM log_height_le_lem_26 γ hγ hcong τ hτ A h hθ => ?_⟩
  obtain ⟨hunit, rfl⟩ :=
    hL' M hM (dvd_trans (Dvd.intro K₂ rfl) log_height_le_lem_26) γ hγ hcong τ hτ A h hθ
  have h0 := hN' M hM (dvd_trans (Dvd.intro_left K₁ rfl) log_height_le_lem_26) γ hγ hcong τ hτ _ h hθ
  rw [h0, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hunit.ne_zero]

end Arithmetic2.AbelianHeights
