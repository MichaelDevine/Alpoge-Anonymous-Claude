module
public import Proofs.NumberField.NumberFieldMatrixComplexEq2
public import Proofs.Complex.ComplexComapNeZero

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma eq_of_matrix_lem_388 (k : ℤ) (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    matrixDetComplexDef_48 (k • X) τ = k * matrixDetComplexDef_48 X τ := by
  unfold matrixDetComplexDef_48
  rw [Matrix.det_smul]
  simp only [Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow]
  rw [show (k : ℂ) * X 1 0 * τ + k * X 1 1 = k * (X 1 0 * τ + X 1 1) by ring, mul_div_mul_comm, sq,
    mul_self_div_self]

private lemma of_matrix_lem_49 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : aux_sym_9908 X τ₁ τ₂) {k : ℤ}
    (hk : k ≠ 0) : aux_sym_9908 (k • X) τ₁ τ₂ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (by positivity) hX.1
  · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
    linear_combination (k : ℂ) * hX.2

private lemma aux_lem_6886 (τ : ℍ) : aux_sym_9908 1 τ τ :=
  ⟨by simp, by simp⟩

theorem eq_of_complex_lem_865 {τ₁ τ₂ : ℍ}
    (aux_sym_7610 : ∀ α : ℂ, (∀ ω ∈ (aux_sym_2315 τ₁).lattice, α * ω ∈ (aux_sym_2315 τ₁).lattice) → ∃ n : ℤ, α = n)
    (h : ∃ X, aux_sym_9908 X τ₁ τ₂) :
    ∃ X₀, aux_sym_9908 X₀ τ₁ τ₂ ∧ ∀ X, aux_sym_9908 X τ₁ τ₂ → ∃ k : ℤ, X = k • X₀ := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨β₀, hβ₀, h_step_31154, hgen⟩ := ne_zero_of_complex_lem_86 aux_sym_7610
    (aux_mem_lem_2280 hX) (aux_ne_zero_lem_525 hX)
  obtain ⟨X₀, h_step_36059, hμ₀⟩ := eq_of_complex_lem_385 hβ₀ h_step_31154
  refine ⟨X₀, h_step_36059, fun Y hY ↦ ?_⟩
  obtain ⟨k, hk⟩ := hgen _ (aux_mem_lem_2280 hY)
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    exact aux_ne_zero_lem_525 hY (by simpa using hk)
  refine ⟨k, eq_of_matrix_lem_535 hY (of_matrix_lem_49 h_step_36059 aux_sym_6142) ?_⟩
  rw [eq_of_matrix_lem_388, hμ₀, hk]

theorem eq_of_matrix_complex_lem_28 {τ : ℍ}
    (aux_sym_7610 : ∀ α : ℂ, (∀ ω ∈ (aux_sym_2315 τ).lattice, α * ω ∈ (aux_sym_2315 τ).lattice) → ∃ n : ℤ, α = n)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : aux_sym_9908 X τ τ) : ∃ c : ℤ, X = c • 1 := by
  obtain ⟨c, hc⟩ := aux_sym_7610 _ (aux_mem_lem_2280 hX)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact aux_ne_zero_lem_525 hX (by simpa using hc)
  refine ⟨c, eq_of_matrix_lem_535 hX (of_matrix_lem_49 (aux_lem_6886 τ) hc0) ?_⟩
  rw [eq_of_matrix_lem_388, hc]
  simp [matrixDetComplexDef_48]

end AuxNs3019.AuxNs273
