module
public import Proofs.NumberField.NumberFieldMvpolyMatrix90

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module aux_sym_4157

section Helpers
variable {F : Type} [Field F] [NumberField F]

private theorem finrank_lt_lem_4 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private theorem aux_eq_zero_lem_98 : ht (1 : F) = 0 := by rw [ht, logHeight₁_one, zero_div]

private theorem aux_le_lem_5666 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_lt_lem_4 (F := F)
  have h := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log 2) (finrank ℚ F : ℝ)]

private theorem aux_le_lem_773 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  simp only [ht]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) finrank_lt_lem_4.le

private theorem aux_le_lem_8258 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  refine (aux_le_lem_773 x y⁻¹).trans ?_
  simp only [ht, logHeight₁_inv, le_refl]

private theorem aux_le_lem_4581 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, ht, logHeight₁_zero, zero_div, le_refl]
  | succ n ih =>
    have h := aux_le_lem_5666 (n : F) 1
    rw [aux_eq_zero_lem_98] at h
    push_cast
    linarith

private theorem aux_le_lem_6585 (x : F) (n : ℕ) :
    ht (x ^ n) ≤ n * ht x := by
  induction n with
  | zero => simp only [pow_zero, aux_eq_zero_lem_98, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    rw [pow_succ]
    have h := aux_le_lem_773 (x ^ n) x
    push_cast
    linarith

end Helpers

theorem sum_le_of_number_field_lem_5 {F : Type} [Field F] [NumberField F] (a b c x y : F) :
    ∑ j, ht (auxDef_6050 a b c j) + ∑ l, ht (auxDef_11113 a x y l) ≤
      5 * ht a + 3 * ht b + ht c + 4 * ht x + 2 * ht y + 50 := by
  simp only [Fin.sum_univ_five, Fintype.sum_sum_type, Fin.sum_univ_four, Finset.univ_unique,
    Finset.sum_singleton, auxDef_6050, auxDef_11113, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
  have aux_sym_10106 : ht (6 : F) ≤ 6 * Real.log 2 := by exact_mod_cast aux_le_lem_4581 (F := F) 6
  have h4 : ht (4 : F) ≤ 4 * Real.log 2 := by exact_mod_cast aux_le_lem_4581 (F := F) 4
  have h_step_19903 : ht (27 : F) ≤ 27 * Real.log 2 := by exact_mod_cast aux_le_lem_4581 (F := F) 27
  have h3 : ht (3 : F) ≤ 3 * Real.log 2 := by exact_mod_cast aux_le_lem_4581 (F := F) 3
  have h2 : ht (2 : F) ≤ 2 * Real.log 2 := by exact_mod_cast aux_le_lem_4581 (F := F) 2
  have aux_sym_8664 := aux_le_lem_6585 a 3
  have hb2 := aux_le_lem_6585 b 2
  have hx2 := aux_le_lem_6585 x 2
  have e1 := aux_le_lem_5666 (4 * a ^ 3) (27 * b ^ 2)
  have e2 := aux_le_lem_773 (4 : F) (a ^ 3)
  have aux_sym_7858 := aux_le_lem_773 (27 : F) (b ^ 2)
  have f1 := aux_le_lem_8258 (3 * x ^ 2 + a) 2
  have f2 := aux_le_lem_5666 (3 * x ^ 2) a
  have aux_sym_2616 := aux_le_lem_773 (3 : F) (x ^ 2)
  have g1 := aux_le_lem_5666 x 1
  have g2 := aux_le_lem_5666 y 1
  rw [aux_eq_zero_lem_98] at g1 g2
  have hl := Real.log_two_lt_d9
  push_cast at aux_sym_8664 hb2 hx2
  linarith

end AuxNs3019.Integral
