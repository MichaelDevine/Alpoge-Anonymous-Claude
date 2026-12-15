module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred54

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g : ℕ}

private def matrixDef_198 (p : matrixDef_580 g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def matrixSumMatrixDef_34 (p : matrixDef_580 g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  matrixDef_198 p * X p.1.1 p.1.2

private lemma matrix_linear_eq_of_matrix_sum_lem_10 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : matrixDef_580 g, matrixSumMatrixDef_34 p X • matrixDef_632 p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : matrixDef_580 g)]
  · simp only [Matrix.smul_apply, matrixDef_632, Matrix.add_apply, Matrix.single_apply,
      matrixSumMatrixDef_34, matrixDef_198, smul_eq_mul]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp; ring
    · simp [min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hX.apply a b]
  · rintro ⟨⟨j, k⟩, hjk⟩ _ coeff_ne_zero_of_val_lem
    simp only [Matrix.smul_apply, matrixDef_632, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul]
    have h1 : ¬ (j = a ∧ k = b) := by
      rintro ⟨rfl, rfl⟩; exact coeff_ne_zero_of_val_lem (Subtype.ext (by simp [min_eq_left hjk, max_eq_right hjk]))
    have h2 : ¬ (k = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩; exact coeff_ne_zero_of_val_lem (Subtype.ext (by simp [min_eq_right hjk, max_eq_left hjk]))
    simp [h1, h2]
  · simp

private lemma matrix_norm_le_lem_16 (p : matrixDef_580 g) : ‖matrixDef_198 p‖ ≤ 1 := by
  unfold matrixDef_198
  split_ifs <;> norm_num

private lemma norm_lt_of_matrix_lem_2 {X : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i j, ‖X i j‖ < ε) : ‖fun p : matrixDef_580 g => matrixSumMatrixDef_34 p X‖ < ε := by
  rw [pi_norm_lt_iff hε]
  intro p
  unfold matrixSumMatrixDef_34
  rw [norm_mul]
  calc ‖matrixDef_198 p‖ * ‖X p.1.1 p.1.2‖ ≤ 1 * ‖X p.1.1 p.1.2‖ := by
        gcongr
        exact matrix_norm_le_lem_16 p
    _ < ε := by rw [one_mul]; exact h _ _

private lemma polynomial_rings_eq_of_matrix_lem_38 {τ τ'' : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (h_step_hyp_51768 : τ''.IsSymm) : matrixSumMatrixDef_22 τ (fun p => matrixSumMatrixDef_34 p (τ'' - τ)) = τ'' := by
  unfold matrixSumMatrixDef_22
  rw [matrix_linear_eq_of_matrix_sum_lem_10 (h_step_hyp_51768.sub hτ)]
  abel

theorem polynomial_rings_eq_lem_4962 : IsCoreArithmeticEqPred1282 := by
  intro h_step_hyp_13994 h_step_hyp_26796 h_step_hyp_23014 g
  obtain ⟨M₁, hM₁, h_step_hyp_55176⟩ := h_step_hyp_13994 g
  obtain ⟨M₂, hM₂, h_step_hyp_23370⟩ := h_step_hyp_23014 g
  refine ⟨4 * M₁ * M₂, Nat.mul_pos (Nat.mul_pos (by norm_num) hM₁) hM₂,
    fun M hM hdvd τ z₀ hτ hz₀ U hU => ?_⟩
  have h1 : M₁ ∣ M := dvd_trans ⟨4 * M₂, by ring⟩ hdvd
  have h2 : M₂ ∣ M := dvd_trans (Dvd.intro_left _ rfl) hdvd
  have h4 : 4 ∣ M := dvd_trans ⟨M₁ * M₂, by ring⟩ hdvd
  obtain ⟨T, hT, h_ne_zero_hyp_318⟩ := h_step_hyp_26796 g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨O₂, h_step_hyp_32062, coreArithmeticDef_1500⟩ := h_step_hyp_23370 M hM h2 τ z₀ hτ ⟨c, hc⟩ ε hε
  let O₁ : Set (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ) :=
    {x | eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) ≠ 0} ∩ {x | x (Sum.inr c) ≠ 0}
  have h_step_hyp_29690 : IsOpen O₁ := by
    refine IsOpen.inter (isOpen_ne_fun ?_ continuous_const)
      (isOpen_ne_fun (continuous_apply _) continuous_const)
    exact (MvPolynomial.continuous_eval (mvpolyPolyProdDef_52 T)).comp
      (continuous_pi fun c => continuous_apply _)
  have hp₀ : matrixDef_232 M τ z₀ ∈ O₁ := ⟨h_ne_zero_hyp_318, hc⟩
  refine ⟨O₁ ∩ O₂, Filter.inter_mem (h_step_hyp_29690.mem_nhds hp₀) h_step_hyp_32062, ?_⟩
  rintro x ⟨h_step_hyp_54742, h_step_hyp_57960, h_step_hyp_2548⟩
  obtain ⟨τ', hτ', z, s, r, rfl⟩ := h_step_hyp_55176 M hM h1 x h_step_hyp_54742 ⟨T, hT, h_step_hyp_57960.1⟩ ⟨c, h_step_hyp_57960.2⟩
  obtain ⟨τ'', z', s', r', h_step_hyp_51768, heq, h_step_hyp_22758, h_lt_hyp_1324, h_norm_lt_hyp_12, hrε⟩ := coreArithmeticDef_1500 τ' z s r hτ' h_step_hyp_2548
  refine ⟨(fun p => matrixSumMatrixDef_34 p (τ'' - τ), z', s', r'), hball ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq,
      max_lt_iff, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero]
    refine ⟨norm_lt_of_matrix_lem_2 hε fun i j => ?_, (pi_norm_lt_iff hε).2 fun j => ?_, h_norm_lt_hyp_12, hrε⟩
    · simpa only [Matrix.sub_apply] using h_step_hyp_22758 i j
    · simpa only [Pi.sub_apply] using h_lt_hyp_1324 j
  · show matrixDef_34 M (matrixSumMatrixDef_22 τ _) z' s' r' = _
    rw [polynomial_rings_eq_of_matrix_lem_38 hτ.1 h_step_hyp_51768.1]
    exact heq

end Arithmetic2.AbelianHeights
