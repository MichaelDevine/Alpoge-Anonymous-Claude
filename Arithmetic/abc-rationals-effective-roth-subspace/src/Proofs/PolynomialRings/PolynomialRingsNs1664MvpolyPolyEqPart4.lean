import Proofs.PolynomialRings.PolynomialRingsNs1664ArtinGaloisEqPart2

noncomputable section
namespace ExplicitBounds.CurveHeights.PolynomialRingsNs1664
open Arithmetic2
open D Polynomial

variable {F : Type} [Field F]

private theorem mvpoly_poly_eq_lem_1688 (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    ((artin_galois_eq_lem_7100 u v P).map (MvPolynomial.map (algebraMap F L))).eval₂ (MvPolynomial.eval ![x, z]) y =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [artin_galois_eq_lem_7100, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [artin_galois_eq_lem_7100]

theorem mvpoly_poly_eq_lem_190 (L : Type) [Field L] [Algebra F L] (G : MvPolynomial (Fin 3) F) (u v : F)
    (x y z : L) :
    value_2 (lift L (IsSumEqZeroPred6 G u v)) x y z = (algebraMap F L (MvPolynomial.eval ![u, 1, v] G))⁻¹ *
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] G := by
  unfold value_2 lift IsSumEqZeroPred6
  rw [Polynomial.map_mul, Polynomial.eval₂_mul, mvpoly_poly_eq_lem_1688, Polynomial.map_C,
    Polynomial.eval₂_C, MvPolynomial.map_C, MvPolynomial.eval_C, map_inv₀]

end ExplicitBounds.CurveHeights.PolynomialRingsNs1664
