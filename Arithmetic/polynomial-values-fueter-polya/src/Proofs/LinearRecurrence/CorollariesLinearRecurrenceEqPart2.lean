module
public import Proofs.PolynomialRings.CorollariesCoreArithmeticNs1940Part2

@[expose] public section
namespace Corollaries



private theorem linear_recurrence_eq_lem_626 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : ℕ)
    (t : R) : (matrixPrimeSumDef_2 l t).map f = matrixPrimeSumDef_2 l (f t) := by
  ext s i
  simp only [matrixPrimeSumDef_2, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

private theorem linear_recurrence_eq_lem_490 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : ℕ)
    (t : R) (g : Fin l → R) : (mvpolyPolyMatrixDef_68 l t g).map f = mvpolyPolyMatrixDef_68 l (f t) (f ∘ g) := by
  change f.mapMatrix (mvpolyPolyMatrixDef_68 l t g) = _
  simp only [mvpolyPolyMatrixDef_68, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← linear_recurrence_eq_lem_626 f l t, ← RingHom.mapMatrix_apply, ← map_pow]
  ext s i
  simp [Matrix.smul_apply]

theorem poly_eq_of_mvpoly_lem_162 {R : Type*} [CommRing R] {l : ℕ}
    {Q : Polynomial (MvPolynomial (Option (Fin l)) ℤ)}
    (hQ : (mvpolyPolyMatrixDef_68 l (MvPolynomial.X none) fun r => MvPolynomial.X (some r)).charpoly =
        Polynomial.X ^ l - Polynomial.C (∑ r : Fin l,
          MvPolynomial.X none ^ (r : ℕ) * MvPolynomial.X (some r) ^ l) +
        (l : Polynomial (MvPolynomial (Option (Fin l)) ℤ)) * Q) (t : R) (g : Fin l → R) :
    (mvpolyPolyMatrixDef_68 l t g).charpoly =
      Polynomial.X ^ l - Polynomial.C (∑ r : Fin l, t ^ (r : ℕ) * g r ^ l) +
        (l : Polynomial R) *
          Q.map (MvPolynomial.eval₂Hom (Int.castRingHom R) fun i => Option.elim i t g) := by
  set φ := MvPolynomial.eval₂Hom (Int.castRingHom R) fun i : Option (Fin l) => Option.elim i t g
  have hM : (mvpolyPolyMatrixDef_68 l (MvPolynomial.X none) fun r => MvPolynomial.X (some r)).map φ =
      mvpolyPolyMatrixDef_68 l t g := by
    rw [linear_recurrence_eq_lem_490]
    congr 1 <;> simp [φ, Function.comp_def]
  rw [← hM, Matrix.charpoly_map, hQ]
  simp only [map_sum, map_mul, map_pow, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_mul, Polynomial.map_natCast, add_left_inj, sub_right_inj]
  rw [← Polynomial.coe_mapRingHom, map_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [φ]

end Corollaries
