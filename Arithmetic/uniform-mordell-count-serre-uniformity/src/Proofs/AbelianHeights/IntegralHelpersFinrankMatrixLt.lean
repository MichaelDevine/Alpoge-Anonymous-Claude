module
public import Proofs.MatrixLinear.IntegralMvpolyPoly1088

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module AbcStatement

section Helpers
variable {F : Type} [Field F] [NumberField F]

private theorem finrank_matrix_lt_lem : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private theorem log_height_eq_zero_lem : ht (1 : F) = 0 := by rw [ht, logHeight₁_one, zero_div]

private theorem log_le_lem_886 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_matrix_lt_lem (F := F)
  have h := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log 2) (finrank ℚ F : ℝ)]

private theorem log_height_eq_zero_lem_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  simp only [ht]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) finrank_matrix_lt_lem.le

private theorem abelian_heights_le_lem_912 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  refine (log_height_eq_zero_lem_2 x y⁻¹).trans ?_
  simp only [ht, logHeight₁_inv, le_refl]

private theorem log_height_log_abs_le_lem_2 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, ht, logHeight₁_zero, zero_div, le_refl]
  | succ n ih =>
    have h := log_le_lem_886 (n : F) 1
    rw [log_height_eq_zero_lem] at h
    push_cast
    linarith

private theorem abelian_heights_le_lem_716 (x : F) (n : ℕ) :
    ht (x ^ n) ≤ n * ht x := by
  induction n with
  | zero => simp only [pow_zero, log_height_eq_zero_lem, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    rw [pow_succ]
    have h := log_height_eq_zero_lem_2 (x ^ n) x
    push_cast
    linarith

end Helpers

theorem sum_le_lem_836 {F : Type} [Field F] [NumberField F] (a b c x y : F) :
    ∑ j, ht (matrixLinearDef_672 a b c j) + ∑ l, ht (matrixLinearDef_1274 a x y l) ≤
      5 * ht a + 3 * ht b + ht c + 4 * ht x + 2 * ht y + 50 := by
  simp only [Fin.sum_univ_five, Fintype.sum_sum_type, Fin.sum_univ_four, Finset.univ_unique,
    Finset.sum_singleton, matrixLinearDef_672, matrixLinearDef_1274, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
  have core_arithmetic_eq_lem_23628 : ht (6 : F) ≤ 6 * Real.log 2 := by exact_mod_cast log_height_log_abs_le_lem_2 (F := F) 6
  have h4 : ht (4 : F) ≤ 4 * Real.log 2 := by exact_mod_cast log_height_log_abs_le_lem_2 (F := F) 4
  have h_eq_hyp_3496 : ht (27 : F) ≤ 27 * Real.log 2 := by exact_mod_cast log_height_log_abs_le_lem_2 (F := F) 27
  have h3 : ht (3 : F) ≤ 3 * Real.log 2 := by exact_mod_cast log_height_log_abs_le_lem_2 (F := F) 3
  have h2 : ht (2 : F) ≤ 2 * Real.log 2 := by exact_mod_cast log_height_log_abs_le_lem_2 (F := F) 2
  have polynomial_rings_eq_lem_5864 := abelian_heights_le_lem_716 a 3
  have hb2 := abelian_heights_le_lem_716 b 2
  have hx2 := abelian_heights_le_lem_716 x 2
  have e1 := log_le_lem_886 (4 * a ^ 3) (27 * b ^ 2)
  have e2 := log_height_eq_zero_lem_2 (4 : F) (a ^ 3)
  have matrix_linear_eq_lem_9940 := log_height_eq_zero_lem_2 (27 : F) (b ^ 2)
  have f1 := abelian_heights_le_lem_912 (3 * x ^ 2 + a) 2
  have f2 := log_le_lem_886 (3 * x ^ 2) a
  have linear_recurrence_eq_lem_228 := log_height_eq_zero_lem_2 (3 : F) (x ^ 2)
  have g1 := log_le_lem_886 x 1
  have g2 := log_le_lem_886 y 1
  rw [log_height_eq_zero_lem] at g1 g2
  have hl := Real.log_two_lt_d9
  push_cast at polynomial_rings_eq_lem_5864 hb2 hx2
  linarith

end Corollaries.Integral
