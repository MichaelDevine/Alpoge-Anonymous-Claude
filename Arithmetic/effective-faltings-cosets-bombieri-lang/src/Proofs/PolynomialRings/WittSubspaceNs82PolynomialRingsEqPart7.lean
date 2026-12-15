module
public import Proofs.WittSubspace.WittSubspaceNs82WittSubspace336

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.WittSubspaceNs70

namespace PolynomialRingsNs1246

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_162 (G : MvPolynomial (Fin 2) R) :
    map f (mvpolyPolyDef_66 R r G) = mvpolyPolyDef_66 S r (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [mvpolyPolyDef_66]
  | add P Q hP hQ => simp only [mvpolyPolyDef_66, map_add] at hP hQ ⊢; rw [hP, hQ]
  | mul_X P n hP =>
    simp only [mvpolyPolyDef_66, map_mul, map_X] at hP ⊢
    rw [hP]
    fin_cases n <;> simp

theorem polynomial_rings_eq_lem_638 : map f (mvpolyPolyProdDef_48 R r) = mvpolyPolyProdDef_48 S r := by
  simp [mvpolyPolyProdDef_48, map_prod]

theorem mvpoly_poly_eq_lem_2062 : map f (mvpolyPolyProdDef_18 R r) = mvpolyPolyProdDef_18 S r := by
  simp [mvpolyPolyProdDef_18, map_prod]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1330 (K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (j : Fin 5) :
    map f (mvpolyPolyAbsDef_2 R r K' G s₀ n₀ M j) = mvpolyPolyAbsDef_2 S r K' (map f G) (f s₀) (f n₀) (f M) j := by
  fin_cases j <;>
    simp [mvpolyPolyAbsDef_2, polynomial_rings_eq_of_mvpoly_poly_lem_162, polynomial_rings_eq_lem_638, mvpoly_poly_eq_lem_2062]

end PolynomialRingsNs1246

theorem mvpoly_poly_eq_lem_2228 : PolynomialRingsNs1246 := by
  intro F _ _ p _ K _ d q r m K' σ G s₀ n₀ M L sumDef_264 hconst
  funext x
  rw [wittMvpolyDef_12, SchemesCurvesNs564.primePrimeDef, ← MvPolynomial.eval₂_map, PolynomialRingsNs1246.polynomial_rings_eq_of_mvpoly_poly_lem_1330, sumDef_264, hconst]
  simp

end Arithmetic2.WittSubspaceNs82
