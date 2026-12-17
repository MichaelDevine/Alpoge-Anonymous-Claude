module
public import Mathlib
public import Proofs.NumberField.NumberFieldFinrankIdeal6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField aux_sym_4157

variable {F : Type} [Field F] [NumberField F]

theorem finrank_lt_lem_5 : (0 : ℝ) < Module.finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

theorem aux_sym_6339 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) finrank_lt_lem_5.le

@[simp] theorem aux_sym_2091 : ht (0 : F) = 0 := by simp [ht]

@[simp] theorem aux_sym_7452 : ht (1 : F) = 0 := by simp [ht]

@[simp] theorem aux_sym_1665 (x : F) : ht (-x) = ht x := by simp [ht, Height.logHeight₁_neg]

@[simp] theorem aux_lem_7544 (x : F) : ht x⁻¹ = ht x := by simp [ht, Height.logHeight₁_inv]

theorem aux_sym_8418 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) finrank_lt_lem_5.le

theorem aux_le_lem_992 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  have p := finrank_lt_lem_5 (F := F)
  rw [ht, ht, ht, div_le_iff₀ p]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem aux_le_lem_9477 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  simpa [div_eq_mul_inv] using aux_sym_8418 x y⁻¹

theorem aux_eq_lem_12976 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem sum_prod_le_of_finset_lem_9 {α : Type*} (s : Finset α) (x : α → F) : ht (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) := by
  simp only [ht, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_prod_le s x) finrank_lt_lem_5.le

theorem sum_le_of_finset_lem_83 {α : Type*} (s : Finset α) (x : α → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  have p := finrank_lt_lem_5 (F := F)
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ p]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem aux_sym_2843 (N : ℕ) : ht (N : F) ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have := sum_le_of_finset_lem_83 (F := F) (Finset.range N) fun _ => 1
    simpa using this

end aux_sym_5167.aux_sym_3096
