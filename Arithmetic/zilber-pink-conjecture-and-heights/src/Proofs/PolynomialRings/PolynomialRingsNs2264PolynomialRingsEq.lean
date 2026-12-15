import Proofs.PolynomialRings.PolynomialRingsNs2264PolynomialRingsNs1424

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace PolynomialRingsNs1424

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1112 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : abelianHeightsDef_36 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [abelianHeightsDef_36, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [abelianHeightsDef_36, subst] at hp ⊢ <;> rw [hp]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_46 {F γ ι K S : Type} [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
    (c : γ → F) {T : ι → K} (hT : AlgebraicIndependent F T) (t : ι → S) {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : abelianHeightsDef_36 (algebraMap F K ∘ c) T f = 0) : abelianHeightsDef_36 (algebraMap F S ∘ c) t f = 0 := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1112] at hf ⊢
  rw [hT.eq_zero_of_aeval_eq_zero _ hf, map_zero]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_176 {γ ι R : Type} [CommRing R] (c : γ → R) (t : ι → R) (θ : R)
    (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h0 : mvpolyPolyDef_1352 c t θ W = 0) :
    mvpolyPolyDef_1352 c t θ P = mvpolyPolyDef_1352 c t θ (P %ₘ W) := by
  conv_lhs => rw [← Polynomial.modByMonic_add_div P W]
  simp only [mvpolyPolyDef_1352, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_186 {γ ι S : Type} [CommRing S] (c : γ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h : ∀ k, abelianHeightsDef_36 c t (P.coeff k) = 0) : mvpolyPolyDef_1352 c t θ P = 0 := by
  rw [mvpolyPolyDef_1352, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

end PolynomialRingsNs1424

open PolynomialRingsNs1424 in
theorem polynomial_rings_eq_lem_6460 : PolynomialRingsNs1424 := by
  intro F γ ι K S _ _ _ _ _ c T Θ W P hT hW artin_galois_exists_of_submodule_matrix_lem h_prod_ne_zero_hyp_6 hP t θ hθ
  have hR := artin_galois_exists_of_submodule_matrix_lem (P %ₘ W) (Polynomial.degree_modByMonic_lt _ hW)
    (by rw [← polynomial_rings_eq_of_mvpoly_poly_lem_176 _ _ _ W P h_prod_ne_zero_hyp_6]; exact hP)
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_176 _ _ _ W P hθ]
  exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_186 _ _ _ _ fun k => polynomial_rings_eq_zero_of_mvpoly_poly_lem_46 c hT t (hR k)

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
