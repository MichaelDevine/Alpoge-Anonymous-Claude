module
public import Proofs.PolynomialRings.WittSubspaceNs402DefsEuclidNcardExists
public import Proofs.WittSubspace.CorollariesWittSubspaceEq

public section

namespace Corollaries.AbelianHeightsNs378

open NumberField Height Module AbcStatement

variable {F : Type} [Field F] [NumberField F]


theorem finrank_lt_lem_100 (τ : F ≃ₐ[ℚ] F) (x : F) : ht (τ x) = ht x := witt_subspace_eq_lem_2014 F τ x

theorem finrank_le_lem_224 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos

theorem log_height_le_lem_88 (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) finrank_le_lem_224.le

theorem log_height_eq_lem_14 (x : F) : ht x⁻¹ = ht x := by simp only [ht, logHeight₁_inv]

theorem log_height_le_lem_20 (x : F) : ht (-x) = ht x := by simp only [ht, logHeight₁_neg]

theorem log_height_log_eq_zero_lem_2 : ht (1 : F) = 0 := by simp [ht]

theorem log_height_le_lem_132 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) finrank_le_lem_224.le

theorem log_height_le_lem_150 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← log_height_eq_lem_14 y]
  exact log_height_le_lem_132 x y⁻¹

theorem log_le_lem_156 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have h := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  have hd := finrank_le_lem_224 (F := F)
  rw [ht, ht, ht, ← add_div, div_add' _ _ _ hd.ne']
  exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem abelian_heights_le_lem_870 (x y : F) : ht (x - y) ≤ ht x + ht y + Real.log 2 := by
  rw [sub_eq_add_neg, ← log_height_le_lem_20 y]
  exact log_le_lem_156 x (-y)

theorem log_height_finrank_exp_eq_lem (x : F) : mulHeight₁ x = Real.exp (finrank ℚ F * ht x) := by
  rw [ht, mul_div_cancel₀ _ finrank_le_lem_224.ne', logHeight₁_eq_log_mulHeight₁,
    Real.exp_log (mulHeight₁_pos x)]

end Corollaries.AbelianHeightsNs378
