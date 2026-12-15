import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.PolynomialRings.PolynomialRingsNs1048MvpolyPolyEq

set_option autoImplicit false
open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.B
open PolynomialRingsNs1048

theorem polynomial_rings_eq_lem_5832 : PolynomialRingsStruct298 → IsPolynomialRingsEqPred1232 := by
  intro o k E L J _ _ _ _ _ _ _ _ _ n r m p κ τ δ y A₀ η D ω poly_prop_of_coeff_lem_4 _ ga N d N' d' q e' q' l S G x x₂ G' P P₂ z _ pa _
  have _ : CharZero k := (algebraMap k ℂ).charZero
  have kill : ∀ u c, D (.inr u) (algebraMap E L c) = 0 := fun u c => by
    rw [((o.val_fld_4424 k L).2.2 E).2 p τ δ poly_prop_of_coeff_lem_4.basis poly_prop_of_coeff_lem_4.dual]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((ga.dual (.inr u) (.inl i)).trans (ite_eq_right Sum.inr_ne_inl))
  have matrixLinearDef_936 : ∀ j, aeval z (G' j) = 0 := fun j => (pa.generic.2 _ _ (pa.lin_indep_exists_lem.1 j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩
  have on : ∀ {A : Type} [CommRing A] (ψ : A →+* L) (F : Fin q' → CombinatoricsGraphNs8 N' A), (∀ j, eval₂ ψ z (F j) = 0) → ∀ f ∈ gen F, eval₂ ψ z f = 0 := fun ψ F h =>
    show gen F ≤ RingHom.ker (eval₂Hom ψ z) from Ideal.span_le.2 (Set.range_subset_iff.2 h)
  obtain ⟨β, hβ⟩ := pa.cover L (algebraMap E L) z ⟨pa.generic.1, on _ G' matrixLinearDef_936⟩
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 pa.generic.1
  obtain ⟨h0, -, hω⟩ := pa.val β fun e => hβ (by rw [e, eval₂_zero])
  obtain ⟨T, artinGaloisDef_540, hT⟩ := mvpoly_poly_eq_zero_of_inj_lem (E := E) (Sum.elim z (Sum.elim (fun c : (Fin r × Fin n) × Fin N' => D (.inr c.1) (z c.2)) fun c : Bool =>
    cond c (aeval z (P.h β))⁻¹ (z i₀ * ω)⁻¹))
  refine ⟨T, artinGaloisDef_540, fun A _ _ _ G₁ P₁ _ _ h_step_hyp_38604 _ _ _ h_le_hyp_10430 coreArithmeticDef_660 _ φ => ?_⟩
  subst h_le_hyp_10430 coreArithmeticDef_660
  obtain ⟨w, hw⟩ := hT A (A.val : A →+* E) Subtype.val_injective (fun c h => ⟨⟨c, h_step_hyp_38604 h⟩, rfl⟩) ℂ (φ : A →+* ℂ)
  simp only [ConvexMeasureNs1584.complexAnalyticDef_134, ConvexMeasureNs1584.IsConvexMeasureExistsPred2, complexAnalyticDef_134, aeval_def, eval₂_map] at matrixLinearDef_936 h0 hω hw
  have z0 := on _ G₁ matrixLinearDef_936
  have polynomial_rings_eq_lem_3802 : ∀ u c, D (.inr u) (((algebraMap E L).comp (A.val : A →+* E)) c) = 0 := fun u c => kill u _
  obtain ⟨x', w', h⟩ := PolynomialRingsNs1048.pass P₁ β _ _ (gen G₁) _ w hw i₀ z0 (fun u f q => (log_card_sum_le_lem _ (D (.inr u)) (polynomial_rings_eq_lem_3802 u) z f).symm.trans (by rw [z0 f q, map_zero]))
    (mul_inv_cancel₀ h0) ((congrArg (z i₀ * · * (z i₀ * ω)⁻¹) ((matrix_det_eq_lem_358 P₁ β _ (fun u => D (.inr u)) polynomial_rings_eq_lem_3802 z).trans hω)).trans
      (mul_inv_cancel₀ (mul_ne_zero hi ga.ne)))
  exact ⟨x', β, w', h⟩

end ProjectiveVarieties.B
