module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPolyMatrixPart2
public import Proofs.PolynomialRings.AbelianHeightsMatrix746
public import Proofs.ArtinGalois.AbelianHeightsDiffEqMvpoly
public import Proofs.PolynomialRings.AbelianHeightsModelPolynomialRings446
public import Proofs.ArtinGalois.AbelianHeightsBaseChangeArtinGalois1002

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_prop_lem_1778 (hD : IsMvpolyPolyMatrixExistsPred96) (hT : IsMatrixCardExistsPred6)
    (hG : IsMatrixExistsPred170) (matrix_eq_zero_lem_168 : IsMatrixNeZeroPred8) (hK : IsMatrixEqPred26)
    (hO : IsMatrixExistsPred46) (hAn : IsAnalyticMatrixEqPred) (h_step_hyp_26658 : IsMvpolyPolyMatrixExistsPred118)
    (h_step_hyp_1060 : IsMatrixDetDerivExistsPred) : IsMvpolyPolyMatrixExistsPred104 := by
  refine hO hAn h_step_hyp_26658 fun g => ?_
  obtain ⟨M₁, hM₁, h₁⟩ := hG hD hT g
  obtain ⟨M₂, hM₂, h₂⟩ := h_step_hyp_1060 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hd τ hτ b z₀ => ?_⟩
  obtain ⟨I, hI⟩ := h₂ M hM ((Dvd.intro_left M₁ rfl).trans hd) τ hτ b z₀ z₀.2
  exact hK hAn g M τ hτ b z₀
    (matrix_eq_zero_lem_168 hAn g M τ hτ b z₀ I hI (h₁ M hM ((Dvd.intro M₂ rfl).trans hd) τ hτ b z₀ I hI))

theorem core_arithmetic_prop_lem_3698 (h_step_hyp_33476 : IsWittSubspaceExistsPred274)
    (h_step_hyp_20032 : IsWittSubspaceExistsPred88) (hL : IsMvpolyPolyMatrixExistsPred60)
    (hAlg : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      IsMvpolyPolyMatrixExistsPred8 g M hM) :
    IsMvpolyPolyMatrixExistsPred98 ∧ IsMvpolyPolyMatrixExistsPred30 :=
  ⟨h_step_hyp_33476 hL artin_galois_eq_lem_6414 polynomial_rings_eq_lem_5558 coeff_eq_lem_376 hAlg,
    h_step_hyp_20032 hL artin_galois_eq_lem_6414 polynomial_rings_eq_lem_5558 coeff_eq_lem_376 hAlg⟩

end Arithmetic2.AbelianHeights
