module
public import Proofs.AbelianHeights.CorollariesMatrixMatrix236

@[expose] public section

namespace Corollaries

variable {p : ℕ} [Fact p.Prime]

private theorem core_arithmetic_iff_of_matrix_zmod_lem {N R : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : ZMod p} :
    R = a • 1 + b • N ↔ R 0 0 = a + b * N 0 0 ∧ R 0 1 = b * N 0 1 ∧ R 1 0 = b * N 1 0 ∧
      R 1 1 = a + b * N 1 1 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h_step_hyp_49946, matrix_linear_le_lem_662, h_step_hyp_48100, h_step_hyp_13094⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_step_hyp_49946, matrix_linear_le_lem_662, h_step_hyp_48100, h_step_hyp_13094]
theorem zmod_eq_of_matrix_lem_8 {N R : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hN : ∀ c : ZMod p, N ≠ c • 1) (h : Commute R N) : ∃ a b : ZMod p, R = a • 1 + b • N := by
  have e : ∀ i j, (R * N) i j = (N * R) i j := fun i j => by rw [h.eq]
  have matrix_linear_eq_lem_8896 := e 0 0
  have h_eq_hyp_6922 := e 0 1
  have artin_galois_ne_zero_lem_828 := e 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at matrix_linear_eq_lem_8896 h_eq_hyp_6922 artin_galois_ne_zero_lem_828
  by_cases matrix_linear_le_lem_662 : N 0 1 = 0
  · by_cases h_step_hyp_48100 : N 1 0 = 0
    · have hd : N 0 0 - N 1 1 ≠ 0 := by
        intro hd
        apply hN (N 0 0)
        have hN' : N = N 0 0 • 1 + (0 : ZMod p) • N :=
          core_arithmetic_iff_of_matrix_zmod_lem.2 ⟨by ring, by simp [matrix_linear_le_lem_662], by simp [h_step_hyp_48100], by linear_combination -hd⟩
        rwa [zero_smul, add_zero] at hN'
      have h_abs_lt_hyp_8 : R 0 1 * (N 0 0 - N 1 1) = 0 := by
        linear_combination -h_eq_hyp_6922 + (R 0 0 - R 1 1) * matrix_linear_le_lem_662
      have h_step_hyp_29400 : R 1 0 * (N 0 0 - N 1 1) = 0 := by
        linear_combination artin_galois_ne_zero_lem_828 - (R 1 1 - R 0 0) * h_step_hyp_48100
      refine ⟨R 0 0 - (R 0 0 - R 1 1) / (N 0 0 - N 1 1) * N 0 0,
        (R 0 0 - R 1 1) / (N 0 0 - N 1 1), core_arithmetic_iff_of_matrix_zmod_lem.2 ⟨by ring, ?_, ?_, ?_⟩⟩
      · rw [matrix_linear_le_lem_662, mul_zero]
        exact (mul_eq_zero.mp h_abs_lt_hyp_8).resolve_right hd
      · rw [h_step_hyp_48100, mul_zero]
        exact (mul_eq_zero.mp h_step_hyp_29400).resolve_right hd
      · field_simp
        ring
    · refine ⟨R 0 0 - R 1 0 / N 1 0 * N 0 0, R 1 0 / N 1 0,
        core_arithmetic_iff_of_matrix_zmod_lem.2 ⟨by ring, ?_, by field_simp, ?_⟩⟩
      · field_simp
        linear_combination matrix_linear_eq_lem_8896
      · field_simp
        linear_combination artin_galois_ne_zero_lem_828
  · refine ⟨R 0 0 - R 0 1 / N 0 1 * N 0 0, R 0 1 / N 0 1,
      core_arithmetic_iff_of_matrix_zmod_lem.2 ⟨by ring, by field_simp, ?_, ?_⟩⟩
    · field_simp
      linear_combination -matrix_linear_eq_lem_8896
    · field_simp
      linear_combination -h_eq_hyp_6922

theorem zmod_eq_of_matrix_lem_16 {N R X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hN : ∀ c : ZMod p, N ≠ c • 1) (h_mem_hyp_1210 : Commute R N) (h_le_hyp_5738 : Commute R X)
    (hX : ∀ a b : ZMod p, X ≠ a • 1 + b • N) : ∃ c : ZMod p, R = c • 1 := by
  obtain ⟨a, b, rfl⟩ := zmod_eq_of_matrix_lem_8 hN h_mem_hyp_1210
  by_cases hb : b = 0
  · exact ⟨a, by simp [hb]⟩
  · exfalso
    have hR : ∀ c : ZMod p, a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b • N ≠ c • 1 := by
      intro c hc
      apply hN (b⁻¹ * (c - a))
      have h_le_hyp_5800 : b • N = (c - a) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [sub_smul, ← hc]
        abel
      rw [mul_smul, ← h_le_hyp_5800, smul_smul, inv_mul_cancel₀ hb, one_smul]
    obtain ⟨a', b', hX'⟩ := zmod_eq_of_matrix_lem_8 hR h_le_hyp_5738.symm
    apply hX (a' + b' * a) (b' * b)
    rw [hX']
    module

end Corollaries
