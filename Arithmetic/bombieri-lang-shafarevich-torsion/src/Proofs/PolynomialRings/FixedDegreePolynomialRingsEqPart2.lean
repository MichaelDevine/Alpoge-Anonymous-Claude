import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 PolynomialRingsValuesNs4
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace PolynomialRingsNs182

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1238 (c : γ → R) (x : WittSubspaceNs120 s r φ → R) (w : Fin s ⊕ Fin r → R)
    (hw : ∀ l, w l = abelianHeightsDef_36 c x (artinGaloisDef_50 (γ := γ) (φ := φ) l))
    (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval w (subst c Q) = abelianHeightsDef_36 c x (rename (Sum.map id Sum.inl) Q) := by
  have h : (eval w).comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom =
      (abelianHeightsDef_36 c x).comp (rename (R := ℤ) (Sum.map id (Sum.inl : Fin s ⊕ Fin r → WittSubspaceNs120 s r φ))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [abelianHeightsDef_36]) fun i => by
      rcases i with g | l
      · simp [abelianHeightsDef_36]
      · simp [hw l, artinGaloisDef_50, abelianHeightsDef_36]
  exact RingHom.congr_fun h Q

theorem mvpoly_poly_deriv_eq_lem_162 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (i : γ ⊕ (Fin s ⊕ Fin r)) :
    pderiv l (subst c (X i : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ)) =
      subst c (pderiv (Sum.inr l) (X i)) := by
  rcases i with g | m
  · simp [subst, pderiv_X]
  · by_cases h : m = l
    · subst h; simp [subst, pderiv_X]
    · simp [subst, pderiv_X, h]

theorem deriv_eq_of_mvpoly_poly_lem_6 [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    pderiv l (subst c Q) = subst c (pderiv (Sum.inr l) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX := mvpoly_poly_deriv_eq_lem_162 c l i
    simp only [subst] at hp hX ⊢
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, hX]

end PolynomialRingsNs182

open PolynomialRingsNs182 in
theorem abs_eq_lem_304 : PolynomialRingsNs182 := by
  intro s r φ R _ 𝓛 c x z hx hν i
  classical
  rcases i with ⟨i, _ | a⟩
  · exact polynomial_rings_eq_of_mvpoly_poly_lem_1238 c x z.x hx (𝓛.ρ i)
  · simp only [primePrimeDef, mvpolyPolyDef_284, Option.elim, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hx, hν, deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_1238 c x z.x hx]

end Arithmetic2.FixedDegree
