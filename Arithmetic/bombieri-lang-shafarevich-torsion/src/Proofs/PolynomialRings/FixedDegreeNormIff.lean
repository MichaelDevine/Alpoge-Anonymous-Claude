import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 PolynomialRingsValuesNs4
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace PolynomialRingsNs1614

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

abbrev norm_iff_lem : (γ ⊕ Fin s) ⊕ Fin r → γ ⊕ WittSubspaceNs120 s r φ :=
  Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_10 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p + q) = subst c p + subst c q :=
  map_add _ p q

theorem polynomial_rings_eq_of_mvpoly_poly_lem_14 (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p * q) = subst c p * subst c q :=
  map_mul _ p q

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1238 (c : γ → R) (x : WittSubspaceNs120 s r φ → R) (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => abelianHeightsDef_36 c x (artinGaloisDef_50 l)) (subst c P) =
      abelianHeightsDef_36 c x (rename norm_iff_lem (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, abelianHeightsDef_36]
  | add p q hp hq => simp only [polynomial_rings_eq_of_mvpoly_poly_lem_10, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_14, map_mul, hp]
    congr 1
    rcases v with g | l | l <;> simp [subst, abelianHeightsDef_36, artinGaloisDef_50, norm_iff_lem]

theorem deriv_eq_of_mvpoly_poly_lem_182 (c : γ → R) (x : WittSubspaceNs120 s r φ → R) (j : Fin r)
    (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => abelianHeightsDef_36 c x (artinGaloisDef_50 l)) (pderiv (Sum.inr j) (subst c P)) =
      abelianHeightsDef_36 c x (rename norm_iff_lem (pderiv (Sum.inr j)
        (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [polynomial_rings_eq_of_mvpoly_poly_lem_10, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : eval (fun l => abelianHeightsDef_36 c x (artinGaloisDef_50 l)) (pderiv (Sum.inr j) (subst c (X v))) =
        abelianHeightsDef_36 c x (rename norm_iff_lem (pderiv (Sum.inr j)
          (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm (X v)))) := by
      rcases v with g | l | l <;> simp [subst, abelianHeightsDef_36, artinGaloisDef_50, norm_iff_lem, pderiv_X, Pi.single_apply]
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_14, map_mul, pderiv_mul, map_add, hp, hX, polynomial_rings_eq_of_mvpoly_poly_lem_1238]

end PolynomialRingsNs1614

open PolynomialRingsNs1614 in
theorem det_eq_lem_200 : PolynomialRingsNs1614 := by
  intro s r φ R _ 𝓛 c x
  simp only [matrixDetDerivDef, polynomialRingsDef_294]
  rw [RingHom.map_det, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact deriv_eq_of_mvpoly_poly_lem_182 c x j (𝓛.ρ i)

end Arithmetic2.FixedDegree
