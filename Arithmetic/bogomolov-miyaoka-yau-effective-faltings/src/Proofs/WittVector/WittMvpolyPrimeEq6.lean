module

public import Proofs.WittVector.WittNumberFieldPlace9

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

open MvPolynomial WittVector

private theorem aux_eq_lem_5860 {p : ℕ} {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (a b : R) : f (aux_decl_454 p a b) = aux_decl_454 p (f a) (f b) := by
  simp [aux_decl_454, map_sum, -Nat.cast_div]

variable (p : ℕ) [hp : Fact p.Prime]

private theorem mvpoly_ne_zero_lem : (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0 :=
  Nat.cast_ne_zero.2 hp.out.ne_zero

private theorem aux_eq_lem_16314 (hc : primeDef_184) :
    wittAdd p 1 = X (0, 1) + X (1, 1) + aux_decl_454 p (X (0, 0)) (X (1, 0)) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) + X 1) 1
  have h0 := wittAdd_zero p
  apply mul_left_cancel₀ (mvpoly_ne_zero_lem p)
  rw [mul_add, mul_add, hc p hp.out]
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  unfold wittAdd at h0 ⊢
  rw [h0] at h
  linear_combination h

private theorem aux_lem_22743 :
    wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (1, 0) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) := by
  have h := wittStructureInt_prop p (X (0 : Fin 2) * X 1) 1
  have h0 := wittMul_zero p
  apply mul_left_cancel₀ (mvpoly_ne_zero_lem p)
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  unfold wittMul at h0 ⊢
  rw [h0] at h
  linear_combination h

theorem aux_lem_18707 : auxDef_8485 := by
  intro hc p _ R _ x y
  constructor
  · simp [add_coeff, aux_eq_lem_16314 p hc, peval, Function.uncurry, aux_eq_lem_5860]
  · simp [mul_coeff, aux_lem_22743 p, peval, Function.uncurry]

end aux_sym_5167.aux_sym_3096.AuxNs150
