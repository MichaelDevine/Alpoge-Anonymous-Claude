module

public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

@[expose] public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

open MvPolynomial WittVector

private theorem prime_eq_lem_102 {p : ℕ} {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (a b : R) : f (sumDef_32 p a b) = sumDef_32 p (f a) (f b) := by
  simp [sumDef_32, map_sum, -Nat.cast_div]

variable (p : ℕ) [hp : Fact p.Prime]

private theorem mvpoly_poly_ne_zero_lem : (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0 :=
  Nat.cast_ne_zero.2 hp.out.ne_zero

private theorem witt_eq_lem_246 (hc : IsPrimeEqPred126) :
    wittAdd p 1 = X (0, 1) + X (1, 1) + sumDef_32 p (X (0, 0)) (X (1, 0)) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) + X 1) 1
  have h0 := wittAdd_zero p
  apply mul_left_cancel₀ (mvpoly_poly_ne_zero_lem p)
  rw [mul_add, mul_add, hc p hp.out]
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  unfold wittAdd at h0 ⊢
  rw [h0] at h
  linear_combination h

private theorem witt_mvpoly_poly_eq_lem_34 :
    wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (1, 0) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) * X 1) 1
  have h0 := wittMul_zero p
  apply mul_left_cancel₀ (mvpoly_poly_ne_zero_lem p)
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  unfold wittMul at h0 ⊢
  rw [h0] at h
  linear_combination h

theorem coeff_eq_lem_586 : IsWittSubspaceEqPred946 := by
  intro hc p _ R _ x y
  constructor
  · simp [add_coeff, witt_eq_lem_246 p hc, peval, Function.uncurry, prime_eq_lem_102]
  · simp [mul_coeff, witt_mvpoly_poly_eq_lem_34 p, peval, Function.uncurry]

end Arithmetic2.CurveReduction.WittSubspaceNs32
