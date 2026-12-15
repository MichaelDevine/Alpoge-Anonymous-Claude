module

public import Proofs.MatrixLinear.MatrixLinearNs370MvpolyPolyIdeal

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace PolynomialRingsNs356
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {K : Type} [Field K]

theorem polynomial_rings_eq_of_matrix_det_lem_4 {H : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) :
    mvpoly_poly_ideal_eq_zero_lem_10 H (matrix_linear_prop_of_mvpoly_poly_lem_16 (H⁻¹ 0)) = X * C X ∧ mvpoly_poly_ideal_eq_zero_lem_10 H (matrix_linear_prop_of_mvpoly_poly_lem_16 (H⁻¹ 1)) = X ∧ mvpoly_poly_ideal_eq_zero_lem_10 H (matrix_linear_prop_of_mvpoly_poly_lem_16 (H⁻¹ 2)) = 1 := by
  have h : ∀ r, Matrix.vecMul (H⁻¹ r) H = (1 : Matrix (Fin 3) (Fin 3) K) r := fun r =>
    congrFun (Matrix.nonsing_inv_mul H hH.isUnit) r
  simp [matrix_eq_lem_2720, h]

theorem matrix_det_exists_lem_6 {A : Type} [CommRing A] {t a b : A} (ha : t ∣ a - 1) (hb : t ∣ b - 1) : t ∣ a * b - 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact dvd_add (hb.mul_left a) ha

theorem polynomial_rings_dvd_of_matrix_det_lem {H H' : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) {l : Fin 3 → K}
    (h₁ : Matrix.vecMul l H 2 = 1) (h₀ : Matrix.vecMul l H' 2 = 0) (q : ℕ) :
    ∃ u : PolynomialRingsNs662 K, u.IsHomogeneous q ∧ X ^ q ∣ mvpoly_poly_ideal_eq_zero_lem_10 H u - 1 ∧ X ∣ mvpoly_poly_ideal_eq_zero_lem_10 H' u := by
  refine ⟨matrix_linear_prop_of_mvpoly_poly_lem_16 (H⁻¹ 2) ^ q - (matrix_linear_prop_of_mvpoly_poly_lem_16 (H⁻¹ 2) - matrix_linear_prop_of_mvpoly_poly_lem_16 l) ^ q, ?_, ?_, ?_⟩
  · refine (matrix_eq_lem_2906 _ q).sub ?_
    simpa using ((mvpoly_poly_eq_lem_660 _).sub (mvpoly_poly_eq_lem_660 l)).pow q
  · simp only [map_sub, _root_.map_pow, (polynomial_rings_eq_of_matrix_det_lem_4 hH).2.2, one_pow, sub_sub_cancel_left, dvd_neg, matrix_eq_lem_2720 H l, h₁,
      C_1, sub_add_cancel_left]
    exact pow_dvd_pow_of_dvd (dvd_neg.2 (dvd_mul_right _ _)) q
  · have h := map_dvd (mvpoly_poly_ideal_eq_zero_lem_10 H') (sub_dvd_pow_sub_pow (matrix_linear_prop_of_mvpoly_poly_lem_16 (H⁻¹ 2)) (matrix_linear_prop_of_mvpoly_poly_lem_16 (H⁻¹ 2) - matrix_linear_prop_of_mvpoly_poly_lem_16 l) q)
    rw [sub_sub_cancel, matrix_eq_lem_2720, h₀, C_0, C_0, zero_add] at h
    exact (dvd_mul_right _ _).trans h

variable {P : Type} [Fintype P] [DecidableEq P] {H : P → Matrix (Fin 3) (Fin 3) K} (hH : ∀ x, (H x).det ≠ 0)
  (IsMatrixLePred24 : ∀ x y, x ≠ y → ∃ l, Matrix.vecMul l (H x) 2 = 1 ∧ Matrix.vecMul l (H y) 2 = 0)
include hH IsMatrixLePred24

theorem card_dvd_lem (q : ℕ) (x : P) : ∃ u : PolynomialRingsNs662 K, u.IsHomogeneous ((Fintype.card P - 1) * (q * q)) ∧
    ∀ y, X ^ q ∣ mvpoly_poly_ideal_eq_zero_lem_10 (H y) u - if y = x then 1 else 0 := by
  have h : ∀ y, ∃ u : PolynomialRingsNs662 K, y ≠ x → u.IsHomogeneous q ∧ X ^ q ∣ mvpoly_poly_ideal_eq_zero_lem_10 (H x) u - 1 ∧ X ∣ mvpoly_poly_ideal_eq_zero_lem_10 (H y) u := fun y => by
    by_cases hy : y = x
    · exact ⟨0, fun h => absurd hy h⟩
    · obtain ⟨l, h₁, h₀⟩ := IsMatrixLePred24 x y (Ne.symm hy)
      obtain ⟨u, hu⟩ := polynomial_rings_dvd_of_matrix_det_lem (hH x) h₁ h₀ q
      exact ⟨u, fun _ => hu⟩
  choose u hu using h
  refine ⟨∏ y ∈ Finset.univ.erase x, u y ^ q, ?_, fun y => ?_⟩
  · have := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase x) (fun y => u y ^ q) (fun _ => q * q)
      fun y hy => (hu y (Finset.ne_of_mem_erase hy)).1.pow q
    simpa using this
  rw [map_prod]
  split_ifs with hy
  · subst hy
    refine Finset.prod_induction _ (fun a => X ^ q ∣ a - 1) (fun _ _ => matrix_det_exists_lem_6) (by simp) fun w hw => ?_
    rw [_root_.map_pow]
    exact (hu w (Finset.ne_of_mem_erase hw)).2.1.trans (sub_one_dvd_pow_sub_one _ q)
  · rw [sub_zero]
    refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩))
    rw [_root_.map_pow]
    exact pow_dvd_pow_of_dvd (hu y hy).2.2 q

theorem matrix_eq_of_card_lem_4 (q : ℕ) {n : ℕ} (hn : (Fintype.card P - 1) * (q * q) + q ≤ n) :
    ∃ S : P → Matrix (CombinatoricsGraphNs4 n) (MatrixLinearNs166 q) K, ∀ x y, IsMatrixMatrixEqPred2 (H x) q n * S y = if x = y then 1 else 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
  choose u hu hu' using card_dvd_lem hH IsMatrixLePred24 q
  let F : P → MatrixLinearNs166 q → PolynomialRingsNs662 K := fun y a => u y * prodMatrixDef (H y)⁻¹ ![a.2, a.1 - a.2, q + s - a.1]
  have hom : ∀ y a, (F y a).IsHomogeneous ((Fintype.card P - 1) * (q * q) + q + s) := fun y a => by
    have := a.1.2
    have := a.2.2
    rw [add_assoc]
    refine (hu y).mul (polynomial_rings_eq_of_matrix_lem_6 _ ⟨_, Finset.mem_piAntidiag.2 ⟨?_, by simp⟩⟩)
    rw [Fin.sum_univ_three]
    change (a.2 : ℕ) + (a.1 - a.2) + (q + s - a.1) = q + s
    omega
  refine ⟨fun y => matrixCoeffDef_18 (F y) _, fun x y => ?_⟩
  rw [matrix_linear_eq_of_matrix_lem_564 _ _ (hom y)]
  ext a b
  have h := X_pow_dvd_iff.1 ((hu' y x).mul_right (mvpoly_poly_ideal_eq_zero_lem_10 (H x) (prodMatrixDef (H y)⁻¹ ![b.2, b.1 - b.2, q + s - b.1]))) a.1 a.1.2
  rw [sub_mul, ← map_mul, coeff_sub, sub_eq_zero] at h
  rw [matrixCoeffMatrixDef, h]
  split_ifs with hxy
  · subst hxy
    have e : mvpoly_poly_ideal_eq_zero_lem_10 (H x) (prodMatrixDef (H x)⁻¹ ![b.2, b.1 - b.2, q + s - b.1]) = C (X ^ (b.2 : ℕ)) * X ^ (b.1 : ℕ) := by
      obtain ⟨h₀, h₁, h₂⟩ := polynomial_rings_eq_of_matrix_det_lem_4 (hH x)
      simp only [prodMatrixDef, Fin.prod_univ_three, map_mul, _root_.map_pow, h₀, h₁, h₂, one_pow, mul_one, mul_pow,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_comm (X ^ _), mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 b.2.2)]
    obtain ⟨d, i⟩ := a
    obtain ⟨d', i'⟩ := b
    rw [one_mul, e, coeff_C_mul_X_pow]
    by_cases hd : d = d'
    · subst hd
      simp [Matrix.one_apply, coeff_X_pow, Fin.ext_iff]
    · simp [hd, Fin.val_ne_of_ne hd]
  · simp

end PolynomialRingsNs356
end PlacedTensorLiouville.MatrixLinearNs370
