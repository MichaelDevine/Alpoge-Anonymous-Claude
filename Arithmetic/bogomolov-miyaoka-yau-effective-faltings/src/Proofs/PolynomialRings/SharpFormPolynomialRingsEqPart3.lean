import Proofs.WittSubspace.SharpFormCombinatoricsGraphNs10
import Proofs.MatrixLinear.PolynomialRingsNs74MatrixDetProd

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.MatrixLinearNs1430
open Fintype (card)

theorem polynomial_rings_eq_lem_320 : WittSubspaceStruct22 := by
  intro K γ σ _ _ _ _ _ s r 𝒮 c t ϑ ξ z ⟨hT, artin_galois_exists_of_submodule_matrix_lem, hreg, _⟩ ⟨E, _, _, t₀, h_step_hyp_47282, h_step_hyp_5898, h_submodule_hyp_48⟩
  set IsZmodLePred10 : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with h_eq_hyp_6320
  have mvpoly_poly_coeff_eq_lem_106 : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ IsZmodLePred10 =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [h_eq_hyp_6320, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (matrix_exists_lem_172 𝒮 h_step_hyp_5898 _).1 h_submodule_hyp_48
  have hE : mvpolyPolyDef_1352 (algebraMap ℚ E ∘ IsZmodLePred10) t₀ h_step_hyp_47282 (mvpolyPolyDef_1414 𝒮 J) ≠ 0 := by
    rw [mvpoly_poly_coeff_eq_lem_106 E]
    exact (det_eq_lem_76 𝒮 _ (fun b k => (z b k : E)) t₀ h_step_hyp_47282 J).trans_ne matrix_eq_zero_lem_168
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have h_eq_hyp_8676 : mvpolyPolyDef_1352 (algebraMap ℚ K ∘ IsZmodLePred10) t ϑ W' = 0 := by
    rw [mvpoly_poly_coeff_eq_lem_106 K, matrix_linear_eq_of_mvpoly_poly_lem_420]
    exact hreg.1
  have h_step_hyp_51126 : ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (algebraMap ℚ K ∘ IsZmodLePred10) t ϑ W' := by
    rw [mvpoly_poly_coeff_eq_lem_106 K]
    exact matrix_linear_eq_of_mvpoly_poly_lem_330 z 𝒮.monic artin_galois_exists_of_submodule_matrix_lem
  have h_le_hyp_7008 : mvpolyPolyDef_1352 (algebraMap ℚ E ∘ IsZmodLePred10) t₀ h_step_hyp_47282 W' = 0 := by
    rw [mvpoly_poly_coeff_eq_lem_106 E, matrix_linear_eq_of_mvpoly_poly_lem_420]
    exact h_step_hyp_5898.1
  have hK := matrix_linear_prop_of_mvpoly_poly_lem_146 IsZmodLePred10 (mvpolyPolyDef_1414 𝒮 J) (𝒮.monic.map _) hT h_eq_hyp_8676 h_step_hyp_51126 h_le_hyp_7008 hE
  rw [mvpoly_poly_coeff_eq_lem_106 K] at hK
  exact (matrix_exists_lem_172 𝒮 hreg _).2 ⟨J, (det_eq_lem_76 𝒮 _ (fun b k => (z b k : K)) t ϑ J).symm.trans_ne hK⟩

end Arithmetic2.V.SharpForm
