import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50

noncomputable section

namespace Arithmetic2.MatrixLinearNs136.WittSubspaceNs420

open MvPolynomial

variable {σ τ F : Type} [Field F]

section Dir

variable [Fintype σ]

theorem mvpoly_poly_eq_lem_2480 (x u : σ → F) (p q : MvPolynomial σ ℤ) : derivDef_6 x u (p + q) = derivDef_6 x u p + derivDef_6 x u q := by
  simp only [derivDef_6, map_add, mul_add, Finset.sum_add_distrib]

theorem mvpoly_poly_eq_lem_2612 (x u : σ → F) (p q : MvPolynomial σ ℤ) : derivDef_6 x u (p - q) = derivDef_6 x u p - derivDef_6 x u q := by
  simp only [derivDef_6, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_406 (x u : σ → F) (p q : MvPolynomial σ ℤ) :
    derivDef_6 x u (p * q) = derivDef_6 x u p * aeval x q + aeval x p * derivDef_6 x u q := by
  unfold derivDef_6
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

theorem deriv_eq_zero_lem_10 (x u : σ → F) (c : ℤ) : derivDef_6 x u (C c) = 0 := by
  simp only [derivDef_6, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]

theorem deriv_eq_lem_702 (x u : σ → F) (l : σ) : derivDef_6 x u (X l) = u l := by
  unfold derivDef_6
  rw [Finset.sum_eq_single l (fun b _ hb => by rw [pderiv_X_of_ne (Ne.symm hb), map_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ l) h), pderiv_X_self, map_one, mul_one]

theorem mvpoly_poly_abs_eq_lem_56 (x u : σ → F) (b : σ) (e : ℕ) : derivDef_6 x u (X b ^ e) * x b = e * u b * x b ^ e := by
  induction e with
  | zero => rw [pow_zero, ← C_1, deriv_eq_zero_lem_10]; simp
  | succ e ih =>
    rw [pow_succ, polynomial_rings_eq_of_mvpoly_poly_lem_406, map_pow, aeval_X, deriv_eq_lem_702]
    push_cast
    linear_combination x b * ih

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1396 [Fintype τ] (φ : σ → MvPolynomial τ ℤ) (x u : τ → F) (P : MvPolynomial σ ℤ) :
    derivDef_6 x u (bind₁ φ P) = derivDef_6 (fun a => aeval x (φ a)) (fun a => derivDef_6 x u (φ a)) P := by
  induction P using MvPolynomial.induction_on
  next c => rw [bind₁_C_right, deriv_eq_zero_lem_10, deriv_eq_zero_lem_10]
  next p q hp hq => rw [map_add, mvpoly_poly_eq_lem_2480, mvpoly_poly_eq_lem_2480, hp, hq]
  next p n hp => rw [map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_406, polynomial_rings_eq_of_mvpoly_poly_lem_406, hp, bind₁_X_right, deriv_eq_lem_702, aeval_bind₁, aeval_X]

theorem matrix_linear_eq_lem_5798 {m : ℕ} {r : MvPolynomial σ ℤ} (hr : r.IsHomogeneous m) (c : F) (z : σ → F) :
    aeval (c • z) r = c ^ m * aeval z r := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hr.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem polynomial_rings_eq_of_mvpoly_poly_lem_602 {m : ℕ} {r : MvPolynomial σ ℤ} (hr : r.IsHomogeneous m) (c : F) (z u : σ → F) :
    derivDef_6 (c • z) (c • u) r = c ^ m * derivDef_6 z u r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨a, ha⟩ : ∃ a, r = C a :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hr.totalDegree_le)⟩
    rw [ha, deriv_eq_zero_lem_10, deriv_eq_zero_lem_10, mul_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    unfold derivDef_6
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := hr.pderiv (i := l)
    rw [Nat.add_sub_cancel] at h
    rw [matrix_linear_eq_lem_5798 h]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end Dir

end Arithmetic2.MatrixLinearNs136.WittSubspaceNs420
