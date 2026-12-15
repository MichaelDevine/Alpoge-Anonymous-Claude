module
public import Proofs.MatrixLinear.ConvexMeasureNs62MatrixLinearEq
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart15

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma matrix_linear_eq_of_matrix_lem_606 (k : ℤ) (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    detMatrixDef_4 (k • X) τ = k * detMatrixDef_4 X τ := by
  unfold detMatrixDef_4
  rw [Matrix.det_smul]
  simp only [Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow]
  rw [show (k : ℂ) * X 1 0 * τ + k * X 1 1 = k * (X 1 0 * τ + X 1 1) by ring, mul_div_mul_comm, sq,
    mul_self_div_self]

private lemma matrix_linear_prop_of_matrix_lem_30 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : CoreArithmeticNs3616 X τ₁ τ₂) {k : ℤ}
    (hk : k ≠ 0) : CoreArithmeticNs3616 (k • X) τ₁ τ₂ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (by positivity) hX.1
  · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
    linear_combination (k : ℂ) * hX.2

private lemma combinatorics_graph_eq_lem_1160 (τ : ℍ) : CoreArithmeticNs3616 1 τ τ :=
  ⟨by simp, by simp⟩

theorem matrix_linear_eq_lem_10964 {τ₁ τ₂ : ℍ}
    (abs_eq_lem_1044 : ∀ α : ℂ, (∀ ω ∈ (abelianHeightsDef_192 τ₁).lattice, α * ω ∈ (abelianHeightsDef_192 τ₁).lattice) → ∃ n : ℤ, α = n)
    (h : ∃ X, CoreArithmeticNs3616 X τ₁ τ₂) :
    ∃ X₀, CoreArithmeticNs3616 X₀ τ₁ τ₂ ∧ ∀ X, CoreArithmeticNs3616 X τ₁ τ₂ → ∃ k : ℤ, X = k • X₀ := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨β₀, hβ₀, h_ne_zero_hyp_1132, hgen⟩ := core_arithmetic_eq_lem_22316 abs_eq_lem_1044
    (matrix_linear_mem_lem_2306 hX) (matrix_linear_ne_zero_lem_400 hX)
  obtain ⟨X₀, h_step_hyp_40824, hμ₀⟩ := matrix_linear_exists_lem_540 hβ₀ h_ne_zero_hyp_1132
  refine ⟨X₀, h_step_hyp_40824, fun Y hY ↦ ?_⟩
  obtain ⟨k, hk⟩ := hgen _ (matrix_linear_mem_lem_2306 hY)
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    exact matrix_linear_ne_zero_lem_400 hY (by simpa using hk)
  refine ⟨k, matrix_linear_eq_of_matrix_lem_816 hY (matrix_linear_prop_of_matrix_lem_30 h_step_hyp_40824 core_arithmetic_exists_lem_758) ?_⟩
  rw [matrix_linear_eq_of_matrix_lem_606, hμ₀, hk]

theorem matrix_linear_eq_of_matrix_lem_156 {τ : ℍ}
    (abs_eq_lem_1044 : ∀ α : ℂ, (∀ ω ∈ (abelianHeightsDef_192 τ).lattice, α * ω ∈ (abelianHeightsDef_192 τ).lattice) → ∃ n : ℤ, α = n)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : CoreArithmeticNs3616 X τ τ) : ∃ c : ℤ, X = c • 1 := by
  obtain ⟨c, hc⟩ := abs_eq_lem_1044 _ (matrix_linear_mem_lem_2306 hX)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact matrix_linear_ne_zero_lem_400 hX (by simpa using hc)
  refine ⟨c, matrix_linear_eq_of_matrix_lem_816 hX (matrix_linear_prop_of_matrix_lem_30 (combinatorics_graph_eq_lem_1160 τ) hc0) ?_⟩
  rw [matrix_linear_eq_of_matrix_lem_606, hc]
  simp [detMatrixDef_4]

end Corollaries.ConvexMeasureNs62
