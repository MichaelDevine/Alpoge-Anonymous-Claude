import Proofs.PolynomialRings.PolynomialRingsNs2264MvpolyPolyPred16
import Proofs.MatrixLinear.PolynomialRingsNs74MatrixDetProd

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs1376
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.MatrixLinearNs1430
open Fintype (card)

theorem polynomial_rings_eq_lem_3582 : IsPolynomialRingsEqPred1052 := by
  intro h_step_hyp_15664 a G hG hnorm F γ σ _ _ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT witt_subspace_prop_of_mvpoly_poly_lem_138 artin_galois_exists_of_submodule_matrix_lem E _ _ z
    t₀ h_step_hyp_47282 h hz h_step_hyp_5898 h_submodule_hyp_48
  set d : Fin (card σ) × γ → F := fun p => z p.1 p.2
  set cF : γ ⊕ (Fin (card σ) × γ) → F := Sum.elim c d with hcF
  have mvpoly_poly_coeff_eq_lem_106 : ∀ (S : Type) [CommRing S] [Algebra F S], algebraMap F S ∘ cF =
      Sum.elim (algebraMap F S ∘ c) fun p : Fin (card σ) × γ => algebraMap F S (z p.1 p.2) := by
    intro S _ _
    rw [hcF, Sum.comp_elim]
    rfl
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (matrix_exists_lem_172 𝒮 h_step_hyp_5898 _).1 h_submodule_hyp_48
  have hE : mvpolyPolyDef_1352 (algebraMap F E ∘ cF) t₀ h_step_hyp_47282 (mvpolyPolyDef_1414 𝒮 J) ≠ 0 := by
    rw [mvpoly_poly_coeff_eq_lem_106 E]
    exact (det_eq_lem_76 𝒮 _ (fun b k => algebraMap F E (z b k)) t₀ h_step_hyp_47282 J).trans_ne matrix_eq_zero_lem_168
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have h_eq_hyp_8676 : mvpolyPolyDef_1352 (algebraMap F K ∘ cF) T Θ W' = 0 := by
    rw [mvpoly_poly_coeff_eq_lem_106 K, matrix_linear_eq_of_mvpoly_poly_lem_420]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138
  have h_step_hyp_51126 : ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (algebraMap F K ∘ cF) T Θ W' := artin_galois_exists_of_submodule_matrix_lem _ d
  have h_le_hyp_7008 : mvpolyPolyDef_1352 (algebraMap F E ∘ cF) t₀ h_step_hyp_47282 W' = 0 := by
    rw [mvpoly_poly_coeff_eq_lem_106 E, matrix_linear_eq_of_mvpoly_poly_lem_420]
    exact h_step_hyp_5898.1
  have hK : mvpolyPolyDef_1352 (algebraMap F K ∘ cF) T Θ (mvpolyPolyDef_1414 𝒮 J) ≠ 0 := fun h0 =>
    hE (h_step_hyp_15664 F _ (Fin s) K E cF T Θ W' (mvpolyPolyDef_1414 𝒮 J) hT (𝒮.monic.map _) h_step_hyp_51126 h_eq_hyp_8676 h0 t₀ h_step_hyp_47282 h_le_hyp_7008)
  have h_le_hyp_5482 := core_arithmetic_le_lem_4888 (g := g) (show card σ ≤ a by omega)
  have h_le_hyp_724 := hG.2 g
  have hγ := hsize.1
  have h_step_hyp_11468 : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have h_step_hyp_44912 : PolynomialRingsNs1488 (G g) W' := witt_subspace_prop_of_mvpoly_poly_lem_18 (by nlinarith) (artin_galois_prop_of_mvpoly_poly_lem_376 _ hsize.2.1)
  have hfb : PolynomialRingsNs1488 (G g) (mvpolyPolyDef_1414 𝒮 J) := witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) (matrix_linear_prop_of_mvpoly_poly_lem_52 𝒮 hsize J)
  have h_lt_hyp_1960 : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (cF k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have h_le_hyp_7042 : mvpolyPolyDef_1352 cF t ϑ W' = 0 := by
    rw [hcF, matrix_linear_eq_of_mvpoly_poly_lem_420]
    exact hreg.1
  rcases hnorm F _ s (G g) W' (mvpolyPolyDef_1414 𝒮 J) cF (H + |h|) K T Θ t ϑ h_step_hyp_11468 (𝒮.monic.map _) h_step_hyp_44912 hfb h_lt_hyp_1960 hc' hT h_eq_hyp_8676
    h_step_hyp_51126 hK h_le_hyp_7042 with hrel | coeff_ne_zero_of_val_lem
  · left
    rwa [← Function.iterate_succ_apply G 3 g] at hrel
  · right
    exact (matrix_exists_lem_172 𝒮 hreg _).2 ⟨J, (det_eq_lem_76 𝒮 c z t ϑ J).symm.trans_ne coeff_ne_zero_of_val_lem⟩

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
