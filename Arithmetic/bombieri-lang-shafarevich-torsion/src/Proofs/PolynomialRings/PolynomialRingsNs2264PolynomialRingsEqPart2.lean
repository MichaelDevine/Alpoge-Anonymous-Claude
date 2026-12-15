import Proofs.PolynomialRings.PolynomialRingsNs2264PolynomialRingsNs1424
import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsEqPart2

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs1728

theorem polynomial_rings_eq_lem_366 (hg : PolynomialRingsNs1424) : IsMvpolyPolyEqZeroPred42 := by
  intro F γ σ K _ _ _ _ s r _ _ 𝒮 ρ c e x' h_step_hyp_49074 hT artin_galois_exists_of_submodule_matrix_lem h_prod_ne_zero_hyp_6 hB hA hρ S' _ _ t ϑ hreg
  obtain ⟨hW, -, coeff_ne_zero_of_val_lem⟩ := hreg
  have hBs : ∀ l : σ ⊕ Fin r, mvpolyPolyDef_1352 (algebraMap F S' ∘ c) t ϑ 𝒮.B ≠ 0 := fun l h =>
    coeff_ne_zero_of_val_lem l (by rw [MatrixLinearNs598.artinGaloisDef_50, h, div_zero])
  have hx' : (fun l => mvpolyPolyDef_1352 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_hyp_49074 (𝒮.A l) /
      mvpolyPolyDef_1352 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_hyp_49074 𝒮.B) = x' := by
    funext l; rw [← hA l, mul_div_cancel_left₀ _ hB]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hgen : mvpolyPolyDef_1352 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_hyp_49074 (IsMvpolyPolySuppNeZeroPred 𝒮.B 𝒮.A (ρ i)) = 0 := by
      rw [mvpoly_poly_eq_lem_1044 _ _ _ _ _ _ hB, hx', hρ i, mul_zero]
    have h := hg F γ (Fin s) K S' c _ h_step_hyp_49074 𝒮.W _ hT 𝒮.monic artin_galois_exists_of_submodule_matrix_lem h_prod_ne_zero_hyp_6 hgen t ϑ hW
    rw [mvpoly_poly_eq_lem_1044 _ _ _ _ _ _ (hBs (.inr i))] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hBs (.inr i)))
  · have hgen : mvpolyPolyDef_1352 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_hyp_49074
        (𝒮.A (.inl (e j)) - 𝒮.B * Polynomial.C (X (.inr j))) = 0 := by
      simp only [mvpolyPolyDef_1352, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hA ⊢
      rw [← hA]; simp [abelianHeightsDef_36]
    have h := hg F γ (Fin s) K S' c _ h_step_hyp_49074 𝒮.W _ hT 𝒮.monic artin_galois_exists_of_submodule_matrix_lem h_prod_ne_zero_hyp_6 hgen t ϑ hW
    simp only [mvpolyPolyDef_1352, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    rw [MatrixLinearNs598.artinGaloisDef_50, div_eq_iff (hBs (.inl (e j))), mvpolyPolyDef_1352, mvpolyPolyDef_1352, sub_eq_zero.1 h]
    simp [abelianHeightsDef_36, mul_comm]
end Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
