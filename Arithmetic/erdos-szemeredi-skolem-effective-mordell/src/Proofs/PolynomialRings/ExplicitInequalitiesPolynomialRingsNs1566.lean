module
public import Proofs.MatrixLinear.ExplicitInequalitiesSpecialise

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open MvPolynomial Matrix Arithmetic2.AbelianHeights.MatrixLinearNs8

private structure PolynomialRingsNs1566 (c B : Type) [CommRing B] where
  polynomial_rings_eq_lem_4394 : ℕ
  det_ne_zero_of_lin_indep_lem : ℕ
  val_fld_3888 : Fin polynomial_rings_eq_lem_4394 → ℤ
  val_fld_4786 : Fin det_ne_zero_of_lin_indep_lem → ℤ
  mat : Matrix (Fin polynomial_rings_eq_lem_4394) (Fin det_ne_zero_of_lin_indep_lem) (MvPolynomial c B)
  isHomogeneous : IsMvpolyPolyPropPred178 val_fld_3888 val_fld_4786 mat

namespace PolynomialRingsNs1566

variable {c B : Type} [CommRing B] {r : ℕ}
  {P : ℕ → ∀ a b : ℕ, (Fin a → ℤ) → (Fin b → ℤ) → Matrix (Fin a) (Fin b) (MvPolynomial c B) → Prop}
  (hP : ∀ j a b ta tb D, P j a b ta tb D → IsMvpolyPolyPropPred178 ta tb D)
  (core_arithmetic_exists_lem_630 : ∀ j < r, ∀ a b ta tb D, P j a b ta tb D → ∃ n prod_eq_of_matrix_sum_lem D', P (j + 1) b n tb prod_eq_of_matrix_sum_lem D' ∧
    ∀ v, D *ᵥ v = 0 ↔ ∃ z, D' *ᵥ z = v)

include hP core_arithmetic_exists_lem_630 in
private theorem matrix_linear_exists_of_submodule_norm_lem (j : ℕ) (M : PolynomialRingsNs1566 c B) :
    ∃ (n : ℕ) (prod_eq_of_matrix_sum_lem : Fin n → ℤ) (D' : Matrix (Fin M.det_ne_zero_of_lin_indep_lem) (Fin n) (MvPolynomial c B)),
      IsMvpolyPolyPropPred178 M.val_fld_4786 prod_eq_of_matrix_sum_lem D' ∧ M.mat * D' = 0 ∧
        (j < r → P j M.polynomial_rings_eq_lem_4394 M.det_ne_zero_of_lin_indep_lem M.val_fld_3888 M.val_fld_4786 M.mat →
          P (j + 1) M.det_ne_zero_of_lin_indep_lem n M.val_fld_4786 prod_eq_of_matrix_sum_lem D' ∧ ∀ v, M.mat *ᵥ v = 0 → ∃ z, D' *ᵥ z = v) := by
  by_cases h : j < r ∧ P j M.polynomial_rings_eq_lem_4394 M.det_ne_zero_of_lin_indep_lem M.val_fld_3888 M.val_fld_4786 M.mat
  · obtain ⟨n, prod_eq_of_matrix_sum_lem, D', hD', det_exists_lem_30⟩ := core_arithmetic_exists_lem_630 j h.1 _ _ _ _ _ h.2
    refine ⟨n, prod_eq_of_matrix_sum_lem, D', hP _ _ _ _ _ _ hD', ext_of_mulVec_single fun l => ?_,
      fun _ _ => ⟨hD', fun v => (det_exists_lem_30 v).1⟩⟩
    rw [← mulVec_mulVec, (det_exists_lem_30 _).2 ⟨_, rfl⟩, zero_mulVec]
  · exact ⟨0, Fin.elim0, 0, fun _ l => l.elim0, Matrix.ext fun _ l => l.elim0,
      fun hj h_step_hyp_54458 => (h ⟨hj, h_step_hyp_54458⟩).elim⟩

private def next (j : ℕ) (M : PolynomialRingsNs1566 c B) : PolynomialRingsNs1566 c B where
  polynomial_rings_eq_lem_4394 := M.det_ne_zero_of_lin_indep_lem
  det_ne_zero_of_lin_indep_lem := (matrix_linear_exists_of_submodule_norm_lem hP core_arithmetic_exists_lem_630 j M).choose
  val_fld_3888 := M.val_fld_4786
  val_fld_4786 := (matrix_linear_exists_of_submodule_norm_lem hP core_arithmetic_exists_lem_630 j M).choose_spec.choose
  mat := (matrix_linear_exists_of_submodule_norm_lem hP core_arithmetic_exists_lem_630 j M).choose_spec.choose_spec.choose
  isHomogeneous := (matrix_linear_exists_of_submodule_norm_lem hP core_arithmetic_exists_lem_630 j M).choose_spec.choose_spec.choose_spec.1

private theorem mvpoly_poly_matrix_exists_lem_14 (j : ℕ) (M : PolynomialRingsNs1566 c B) :
    M.mat * (show Matrix (Fin M.det_ne_zero_of_lin_indep_lem) (Fin (next hP core_arithmetic_exists_lem_630 j M).det_ne_zero_of_lin_indep_lem) (MvPolynomial c B) from
      (next hP core_arithmetic_exists_lem_630 j M).mat) = 0 ∧
      (j < r → P j M.polynomial_rings_eq_lem_4394 M.det_ne_zero_of_lin_indep_lem M.val_fld_3888 M.val_fld_4786 M.mat →
        P (j + 1) M.det_ne_zero_of_lin_indep_lem (next hP core_arithmetic_exists_lem_630 j M).det_ne_zero_of_lin_indep_lem M.val_fld_4786 (next hP core_arithmetic_exists_lem_630 j M).val_fld_4786
          (next hP core_arithmetic_exists_lem_630 j M).mat ∧
        ∀ v, M.mat *ᵥ v = 0 → ∃ z, (next hP core_arithmetic_exists_lem_630 j M).mat *ᵥ z = v) :=
  (matrix_linear_exists_of_submodule_norm_lem hP core_arithmetic_exists_lem_630 j M).choose_spec.choose_spec.choose_spec.2

private def IsAbsAbsLePred2 (M : PolynomialRingsNs1566 c B) : ℕ → PolynomialRingsNs1566 c B
  | 0 => M
  | j + 1 => next hP core_arithmetic_exists_lem_630 j (IsAbsAbsLePred2 M j)

private theorem polynomial_rings_prop_of_abs_lem_12 (M : PolynomialRingsNs1566 c B)
    (hM : P 0 M.polynomial_rings_eq_lem_4394 M.det_ne_zero_of_lin_indep_lem M.val_fld_3888 M.val_fld_4786 M.mat) :
    ∀ j ≤ r, P j (IsAbsAbsLePred2 hP core_arithmetic_exists_lem_630 M j).polynomial_rings_eq_lem_4394 (IsAbsAbsLePred2 hP core_arithmetic_exists_lem_630 M j).det_ne_zero_of_lin_indep_lem
      (IsAbsAbsLePred2 hP core_arithmetic_exists_lem_630 M j).val_fld_3888 (IsAbsAbsLePred2 hP core_arithmetic_exists_lem_630 M j).val_fld_4786
      (IsAbsAbsLePred2 hP core_arithmetic_exists_lem_630 M j).mat
  | 0, _ => hM
  | j + 1, hj => ((mvpoly_poly_matrix_exists_lem_14 hP core_arithmetic_exists_lem_630 j _).2 hj (polynomial_rings_prop_of_abs_lem_12 M hM j (by omega))).1

private def polynomialRingsDef_14 (M : PolynomialRingsNs1566 c B) : MatrixLinearNs2248 c B where
  rank j := (IsAbsAbsLePred2 hP core_arithmetic_exists_lem_630 M j).polynomial_rings_eq_lem_4394
  twist j := (IsAbsAbsLePred2 hP core_arithmetic_exists_lem_630 M j).val_fld_3888
  diff j := (IsAbsAbsLePred2 hP core_arithmetic_exists_lem_630 M j).mat
  homogeneous j := (IsAbsAbsLePred2 hP core_arithmetic_exists_lem_630 M j).isHomogeneous
  diff_mul_diff j := (mvpoly_poly_matrix_exists_lem_14 hP core_arithmetic_exists_lem_630 j _).1

end PolynomialRingsNs1566

open PolynomialRingsNs1566 in
theorem polynomial_rings_eq_lem_1888 : MvpolyPolyMatrixStruct26 := by
  intro c B _ r P hP core_arithmetic_exists_lem_630 a b ta tb D hD
  let M : PolynomialRingsNs1566 c B := ⟨a, b, ta, tb, D, hP 0 a b ta tb D hD⟩
  refine ⟨polynomialRingsDef_14 hP core_arithmetic_exists_lem_630 M, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun j hj v core_arithmetic_eq_lem_15176 => ?_,
    polynomial_rings_prop_of_abs_lem_12 hP core_arithmetic_exists_lem_630 M hD⟩
  exact ((mvpoly_poly_matrix_exists_lem_14 hP core_arithmetic_exists_lem_630 j _).2 hj (polynomial_rings_prop_of_abs_lem_12 hP core_arithmetic_exists_lem_630 M hD j hj.le)).2 v core_arithmetic_eq_lem_15176

end Arithmetic2.AbelianHeights.ExplicitInequalities
