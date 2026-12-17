module
public import Proofs.Weierstrass.WeierstrassRingHomComplex

@[expose] public section

namespace AuxNs3019

variable {p : ℕ} [Fact p.Prime]

private theorem iff_of_matrix_zmod_lem_2 {N R : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : ZMod p} :
    R = a • 1 + b • N ↔ R 0 0 = a + b * N 0 0 ∧ R 0 1 = b * N 0 1 ∧ R 1 0 = b * N 1 0 ∧
      R 1 1 = a + b * N 1 1 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h_step_44196, aux_sym_3145, h_step_42554, h_step_11541⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_step_44196, aux_sym_3145, h_step_42554, h_step_11541]
theorem zmod_eq_of_matrix_lem_5 {N R : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hN : ∀ c : ZMod p, N ≠ c • 1) (h : Commute R N) : ∃ a b : ZMod p, R = a • 1 + b • N := by
  have e : ∀ i j, (R * N) i j = (N * R) i j := fun i j => by rw [h.eq]
  have aux_sym_6981 := e 0 0
  have h_step_39727 := e 0 1
  have aux_sym_10327 := e 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at aux_sym_6981 h_step_39727 aux_sym_10327
  by_cases aux_sym_3145 : N 0 1 = 0
  · by_cases h_step_42554 : N 1 0 = 0
    · have hd : N 0 0 - N 1 1 ≠ 0 := by
        intro hd
        apply hN (N 0 0)
        have hN' : N = N 0 0 • 1 + (0 : ZMod p) • N :=
          iff_of_matrix_zmod_lem_2.2 ⟨by ring, by simp [aux_sym_3145], by simp [h_step_42554], by linear_combination -hd⟩
        rwa [zero_smul, add_zero] at hN'
      have h_step_12241 : R 0 1 * (N 0 0 - N 1 1) = 0 := by
        linear_combination -h_step_39727 + (R 0 0 - R 1 1) * aux_sym_3145
      have h_step_25970 : R 1 0 * (N 0 0 - N 1 1) = 0 := by
        linear_combination aux_sym_10327 - (R 1 1 - R 0 0) * h_step_42554
      refine ⟨R 0 0 - (R 0 0 - R 1 1) / (N 0 0 - N 1 1) * N 0 0,
        (R 0 0 - R 1 1) / (N 0 0 - N 1 1), iff_of_matrix_zmod_lem_2.2 ⟨by ring, ?_, ?_, ?_⟩⟩
      · rw [aux_sym_3145, mul_zero]
        exact (mul_eq_zero.mp h_step_12241).resolve_right hd
      · rw [h_step_42554, mul_zero]
        exact (mul_eq_zero.mp h_step_25970).resolve_right hd
      · field_simp
        ring
    · refine ⟨R 0 0 - R 1 0 / N 1 0 * N 0 0, R 1 0 / N 1 0,
        iff_of_matrix_zmod_lem_2.2 ⟨by ring, ?_, by field_simp, ?_⟩⟩
      · field_simp
        linear_combination aux_sym_6981
      · field_simp
        linear_combination aux_sym_10327
  · refine ⟨R 0 0 - R 0 1 / N 0 1 * N 0 0, R 0 1 / N 0 1,
      iff_of_matrix_zmod_lem_2.2 ⟨by ring, by field_simp, ?_, ?_⟩⟩
    · field_simp
      linear_combination -aux_sym_6981
    · field_simp
      linear_combination -h_step_39727

theorem zmod_eq_of_matrix_lem_8 {N R X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hN : ∀ c : ZMod p, N ≠ c • 1) (h_step_14946 : Commute R N) (h_step_20630 : Commute R X)
    (hX : ∀ a b : ZMod p, X ≠ a • 1 + b • N) : ∃ c : ZMod p, R = c • 1 := by
  obtain ⟨a, b, rfl⟩ := zmod_eq_of_matrix_lem_5 hN h_step_14946
  by_cases hb : b = 0
  · exact ⟨a, by simp [hb]⟩
  · exfalso
    have hR : ∀ c : ZMod p, a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b • N ≠ c • 1 := by
      intro c hc
      apply hN (b⁻¹ * (c - a))
      have h_step_20824 : b • N = (c - a) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [sub_smul, ← hc]
        abel
      rw [mul_smul, ← h_step_20824, smul_smul, inv_mul_cancel₀ hb, one_smul]
    obtain ⟨a', b', hX'⟩ := zmod_eq_of_matrix_lem_5 hR h_step_20630.symm
    apply hX (a' + b' * a) (b' * b)
    rw [hX']
    module

end AuxNs3019
