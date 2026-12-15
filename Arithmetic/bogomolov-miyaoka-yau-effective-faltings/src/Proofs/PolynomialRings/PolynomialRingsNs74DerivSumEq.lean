module
public import Proofs.ArtinGalois.PolynomialRingsNs74PolynomialRingsNs1412

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66

namespace PolynomialRingsNs1412

variable {γ ι S : Type} [CommRing S] [Fintype γ] [Fintype ι]

theorem deriv_sum_eq_of_mvpoly_poly_lem_70 (D : Derivation ℤ S S) (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    D (abelianHeightsDef_36 c x P) = ∑ k, Sum.elim (D ∘ c) (D ∘ x) k * abelianHeightsDef_36 c x (pderiv k P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [abelianHeightsDef_36]
  | add p q hp hq => simp [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k h =>
    have hX : ∀ j, abelianHeightsDef_36 c x (pderiv j (p * X k)) = abelianHeightsDef_36 c x (pderiv j p) * Sum.elim c x k +
        if j = k then abelianHeightsDef_36 c x p else 0 := by
      intro j
      rw [Derivation.leibniz, pderiv_X]
      by_cases hj : j = k
      · subst hj; simp [abelianHeightsDef_36, add_comm, mul_comm]
      · simp [abelianHeightsDef_36, Ne.symm hj, hj, add_comm, mul_comm]
    simp only [hX, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [map_mul, D.leibniz, h]
    have hk : D (abelianHeightsDef_36 c x (X k)) = Sum.elim (D ∘ c) (D ∘ x) k := by
      cases k <;> simp [abelianHeightsDef_36]
    have hk' : abelianHeightsDef_36 c x (X k) = Sum.elim c x k := by cases k <;> simp [abelianHeightsDef_36]
    rw [hk, hk', smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [← mul_assoc]
    rw [add_comm]; congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem poly_deriv_eq_of_mvpoly_lem_32 (D : Derivation ℤ S S) (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    D (mvpolyPolyDef_1352 c x Θ a) = ∑ k, Sum.elim (D ∘ c) (D ∘ x) k *
      mvpolyPolyDef_1352 c x Θ (a.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      mvpolyPolyDef_1352 c x Θ (Polynomial.derivative a) * D Θ := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    have hs : ∀ k, (p + q).sum (fun n b => Polynomial.monomial n (pderiv k b)) =
        p.sum (fun n b => Polynomial.monomial n (pderiv k b)) + q.sum (fun n b => Polynomial.monomial n (pderiv k b)) :=
      fun k => Polynomial.sum_add_index _ _ _ (fun n => by simp) (fun n b b' => by simp)
    simp only [mvpolyPolyDef_1352, Polynomial.eval₂_add, map_add, hs] at hp hq ⊢
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n b =>
    have hs : ∀ k, (Polynomial.monomial n b).sum (fun n b => Polynomial.monomial n (pderiv k b)) =
        Polynomial.monomial n (pderiv k b) := fun k => Polynomial.sum_monomial_index _ _ (by simp)
    simp only [mvpolyPolyDef_1352, hs, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, map_mul, map_natCast,
      D.leibniz, D.leibniz_pow, deriv_sum_eq_of_mvpoly_poly_lem_70, smul_eq_mul, nsmul_eq_mul]
    rw [add_comm]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    · ring


end PolynomialRingsNs1412

theorem polynomial_rings_eq_lem_3750 : PolynomialRingsNs1412 := by
  intro γ σ S _ _ _ _ s r 𝒮 D c t ϑ f hW hW'
  have key := PolynomialRingsNs1412.poly_deriv_eq_of_mvpoly_lem_32 D c t ϑ 𝒮.W
  rw [hW, D.map_zero] at key
  have hθ : D ϑ = -(∑ k, Sum.elim (D ∘ c) (D ∘ t) k *
      mvpolyPolyDef_1352 c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
      mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative 𝒮.W) := by
    field_simp
    linear_combination -key
  rw [PolynomialRingsNs1412.poly_deriv_eq_of_mvpoly_lem_32, hθ]
  simp only [MatrixLinearNs598.MatrixLinearNs108]
  field_simp
  ring

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
