import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdeal

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial

namespace PolynomialRingsNs1438

variable {R : Type} [CommRing R]

lemma polynomial_rings_eq_lem_1318 (j : R) : wittSubspaceDef_454 j (X 0) = X 0 - C j * X 1 := by
  simp [wittSubspaceDef_454]

lemma polynomial_rings_eq_lem_2604 (j : R) : wittSubspaceDef_454 j (X 1) = X 1 := by
  simp [wittSubspaceDef_454]

lemma mvpoly_poly_eq_lem_1848 (j a : R) : wittSubspaceDef_454 j (C a) = C a := by
  simp [wittSubspaceDef_454, algebraMap_eq]

lemma mvpoly_poly_eq_lem_1392 (j : R) (p q : MvPolynomial (Fin 2) R) : wittSubspaceDef_454 j (p + q) = wittSubspaceDef_454 j p + wittSubspaceDef_454 j q := by
  simp [wittSubspaceDef_454]

lemma polynomial_rings_eq_of_mvpoly_poly_lem_1276 (j : R) (p q : MvPolynomial (Fin 2) R) : wittSubspaceDef_454 j (p * q) = wittSubspaceDef_454 j p * wittSubspaceDef_454 j q := by
  simp [wittSubspaceDef_454]

lemma polynomial_rings_eq_of_mvpoly_poly_lem_526 (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma polynomial_rings_eq_of_mvpoly_poly_lem_932 (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    coeffSumDef_4 (wittSubspaceDef_454 j G) (x + j * y) y = coeffSumDef_4 G x y := by
  unfold coeffSumDef_4 wittSubspaceDef_454
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_526]
  congr 2
  funext i
  fin_cases i <;> simp

lemma polynomial_rings_eq_of_mvpoly_poly_lem_870 (j : R) (G : MvPolynomial (Fin 2) R) :
    coeffSumDef_4 (wittSubspaceDef_454 j G) 0 1 = coeffSumDef_4 G (-j) 1 := by
  have h := polynomial_rings_eq_of_mvpoly_poly_lem_932 j G (-j) 1
  simpa using h

lemma polynomial_rings_prop_of_mvpoly_poly_lem_832 (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (wittSubspaceDef_454 j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1) (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold wittSubspaceDef_454
  exact h

lemma polynomial_rings_eq_of_mvpoly_poly_lem_1382 {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (wittSubspaceDef_454 j G) = wittSubspaceDef_454 (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [mvpoly_poly_eq_lem_1848]
  | add p q hp hq => simp [mvpoly_poly_eq_lem_1392, hp, hq]
  | mul_X p n hp =>
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1276, map_mul, hp, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_1276, map_X]
    fin_cases n <;> simp [polynomial_rings_eq_lem_1318, polynomial_rings_eq_lem_2604]

lemma mvpoly_poly_eq_lem_1926 (j : R) : wittSubspaceDef_454 (-j) (wittSubspaceDef_454 j (X 0)) = X 0 := by
  rw [polynomial_rings_eq_lem_1318]
  simp [wittSubspaceDef_454, algebraMap_eq]

lemma mvpoly_poly_abs_eq_lem_32 (j : R) (G : MvPolynomial (Fin 2) R) : wittSubspaceDef_454 (-j) (wittSubspaceDef_454 j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [mvpoly_poly_eq_lem_1848]
  | add p q hp hq => simp [mvpoly_poly_eq_lem_1392, hp, hq]
  | mul_X p n hp =>
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1276, polynomial_rings_eq_of_mvpoly_poly_lem_1276, hp]
    fin_cases n
    · show p * wittSubspaceDef_454 (-j) (wittSubspaceDef_454 j (X 0)) = p * X 0
      rw [mvpoly_poly_eq_lem_1926]
    · simp [polynomial_rings_eq_lem_2604]

end PolynomialRingsNs1438

open PolynomialRingsNs1438 in
theorem polynomial_rings_eq_lem_5218 : Arithmetic2.WittSubspaceNs82.PolynomialRingsNs1438 := by
  intro R _ j G
  exact ⟨polynomial_rings_prop_of_mvpoly_poly_lem_832 j G, polynomial_rings_eq_of_mvpoly_poly_lem_932 j G, polynomial_rings_eq_of_mvpoly_poly_lem_870 j G,
    fun S _ f => polynomial_rings_eq_of_mvpoly_poly_lem_1382 f j G, mvpoly_poly_abs_eq_lem_32 j G⟩

end Arithmetic2.WittSubspaceNs82
