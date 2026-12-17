module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly105
public import Proofs.NumberField.NumberFieldPlaceIdealEq9

public section

namespace AuxNs3019.AuxNs4487

open NumberField Height Module aux_sym_4157

variable {F : Type} [Field F] [NumberField F]


theorem eq_of_alg_hom_lem_259 (τ : F ≃ₐ[ℚ] F) (x : F) : ht (τ x) = ht x := aux_sym_6345 F τ x

theorem finrank_lt_lem_9 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos

theorem aux_sym_6339 (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) finrank_lt_lem_9.le

theorem aux_lem_7544 (x : F) : ht x⁻¹ = ht x := by simp only [ht, logHeight₁_inv]

theorem aux_sym_1665 (x : F) : ht (-x) = ht x := by simp only [ht, logHeight₁_neg]

theorem aux_sym_7452 : ht (1 : F) = 0 := by simp [ht]

theorem aux_sym_8418 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) finrank_lt_lem_9.le

theorem aux_le_lem_9477 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← aux_lem_7544 y]
  exact aux_sym_8418 x y⁻¹

theorem aux_le_lem_992 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have h := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  have hd := finrank_lt_lem_9 (F := F)
  rw [ht, ht, ht, ← add_div, div_add' _ _ _ hd.ne']
  exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem log_le_lem_657 (x y : F) : ht (x - y) ≤ ht x + ht y + Real.log 2 := by
  rw [sub_eq_add_neg, ← aux_sym_1665 y]
  exact aux_le_lem_992 x (-y)

theorem finrank_exp_eq_lem (x : F) : mulHeight₁ x = Real.exp (finrank ℚ F * ht x) := by
  rw [ht, mul_div_cancel₀ _ finrank_lt_lem_9.ne', logHeight₁_eq_log_mulHeight₁,
    Real.exp_log (mulHeight₁_pos x)]

end AuxNs3019.AuxNs4487
