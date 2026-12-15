module
public import Mathlib
public import Proofs.AbelianHeights.AbcStatementNaturalRadical

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField AbcStatement

variable {F : Type} [Field F] [NumberField F]

theorem finrank_le_lem_48 : (0 : ℝ) < Module.finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

theorem log_height_le_lem_88 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) finrank_le_lem_48.le

@[simp] theorem mvpoly_poly_sum_ne_zero_lem_2 : ht (0 : F) = 0 := by simp [ht]

@[simp] theorem log_height_log_eq_zero_lem_2 : ht (1 : F) = 0 := by simp [ht]

@[simp] theorem log_height_le_lem_20 (x : F) : ht (-x) = ht x := by simp [ht, Height.logHeight₁_neg]

@[simp] theorem log_height_eq_lem_14 (x : F) : ht x⁻¹ = ht x := by simp [ht, Height.logHeight₁_inv]

theorem log_height_le_lem_132 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) finrank_le_lem_48.le

theorem log_le_lem_156 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  have p := finrank_le_lem_48 (F := F)
  rw [ht, ht, ht, div_le_iff₀ p]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem log_height_le_lem_150 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  simpa [div_eq_mul_inv] using log_height_le_lem_132 x y⁻¹

theorem finrank_ne_zero_lem_20 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem log_height_log_card_le_lem_2 {α : Type*} (s : Finset α) (x : α → F) : ht (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) := by
  simp only [ht, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_prod_le s x) finrank_le_lem_48.le

theorem log_sum_le_lem_126 {α : Type*} (s : Finset α) (x : α → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  have p := finrank_le_lem_48 (F := F)
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ p]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem log_le_lem_392 (N : ℕ) : ht (N : F) ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have := log_sum_le_lem_126 (F := F) (Finset.range N) fun _ => 1
    simpa using this

end Arithmetic2.CurveReduction
