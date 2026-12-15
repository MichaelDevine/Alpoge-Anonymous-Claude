import Proofs.MatrixLinear.AMatrixLinearLePart2

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70

theorem matrix_linear_le_lem_754 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) (h : γ ≤ γ') : Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h

theorem polynomial_rings_prop_lem_1740 (h_step_hyp_46810 : IsMatrixLinearLePred134) (hR : ArtinGaloisNs2116) (h_step_hyp_57370 : WittSubspaceNs1074) (h_finite_hyp_214 : IsPrimeExistsPred64) (h_step_hyp_8816 : IsPrimeLePred112)
    (hS1 : IsMvpolyPolyPrimeLePred58) (h_le_hyp_4022 : PolynomialRingsNs166) (hSt : IsMvpolyPolySubmoduleNeZeroPred) (h_step_hyp_31798 : IsMvpolyPolyPrimeLePred50) (h_card_hyp_78 : IsSubmodulePrimeProdLePred) (h_step_hyp_568 : PolynomialRingsNs1636) : MvpolyPolyPrimeStruct16 := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨h1, h2, -⟩ := h_step_hyp_46810 s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, h_eq_hyp_6184⟩ := hC p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (r ^ 2) (by omega) (by omega)
  refine ⟨sumDef_324 d κ δ, matrixLinearDef_218 d κ, ?_⟩
  rw [← h_step_hyp_568 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r κ δ h]
  exact h_card_hyp_78 p d r m k (polynomial_rings_eq_lem_3802 d r s l m κ / 2) τ (artinGaloisDef_1432 d r s l m κ τ) (absSumAbsDef d s l m κ)
    (fun j => IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) _ (IsMvpolyPolyProdLePred (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r h κ δ j)) hd (by omega)
    (hS1 h_step_hyp_46810 hR h_step_hyp_57370 h_finite_hyp_214 h_step_hyp_8816 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ h_eq_hyp_6184 τ hτ)
    (fun j hj => hSt hR h_step_hyp_57370 h_le_hyp_4022 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    (fun j hj1 hj2 => ⟨matrix_linear_le_lem_754 (h_step_hyp_31798 s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).1 (by exact_mod_cast hk),
      (h_step_hyp_31798 s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).2⟩)

end Arithmetic2.A
