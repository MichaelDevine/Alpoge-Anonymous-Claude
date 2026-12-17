module

public import Proofs.MvPolynomial.MvpolyMatrixDet59

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial AuxNs6654

variable {g : ℕ}

private def complexDef_93 (p : auxDef_8359 g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def matrixComplexDef_47 (p : auxDef_8359 g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  complexDef_93 p * X p.1.1 p.1.2

private lemma sum_eq_of_matrix_complex_lem_30 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : auxDef_8359 g, matrixComplexDef_47 p X • matrixComplexDef_129 p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : auxDef_8359 g)]
  · simp only [Matrix.smul_apply, matrixComplexDef_129, Matrix.add_apply, Matrix.single_apply,
      matrixComplexDef_47, complexDef_93, smul_eq_mul]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp; ring
    · simp [min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hX.apply a b]
  · rintro ⟨⟨j, k⟩, hjk⟩ _ aux_sym_8036
    simp only [Matrix.smul_apply, matrixComplexDef_129, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul]
    have h1 : ¬ (j = a ∧ k = b) := by
      rintro ⟨rfl, rfl⟩; exact aux_sym_8036 (Subtype.ext (by simp [min_eq_left hjk, max_eq_right hjk]))
    have h2 : ¬ (k = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩; exact aux_sym_8036 (Subtype.ext (by simp [min_eq_right hjk, max_eq_left hjk]))
    simp [h1, h2]
  · simp

private lemma norm_le_lem_322 (p : auxDef_8359 g) : ‖complexDef_93 p‖ ≤ 1 := by
  unfold complexDef_93
  split_ifs <;> norm_num

private lemma norm_lt_of_matrix_complex_lem {X : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i j, ‖X i j‖ < ε) : ‖fun p : auxDef_8359 g => matrixComplexDef_47 p X‖ < ε := by
  rw [pi_norm_lt_iff hε]
  intro p
  unfold matrixComplexDef_47
  rw [norm_mul]
  calc ‖complexDef_93 p‖ * ‖X p.1.1 p.1.2‖ ≤ 1 * ‖X p.1.1 p.1.2‖ := by
        gcongr
        exact norm_le_lem_322 p
    _ < ε := by rw [one_mul]; exact h _ _

private lemma eq_of_matrix_complex_lem_85 {τ τ'' : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (h_step_45830 : τ''.IsSymm) : matrixComplexSumDef_16 τ (fun p => matrixComplexDef_47 p (τ'' - τ)) = τ'' := by
  unfold matrixComplexSumDef_16
  rw [sum_eq_of_matrix_complex_lem_30 (h_step_45830.sub hτ)]
  abel

theorem aux_lem_3986 : auxDef_944 := by
  intro h_step_23692 g M hM h4 h_step_48851 h_step_20691 τ z₀ hτ hz₀ U hU
  obtain ⟨T, hT, h_step_9666⟩ := h_step_23692 g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨O₂, h_step_28282, aux_sym_5649⟩ := h_step_20691 τ z₀ hτ ⟨c, hc⟩ ε hε
  let O₁ : Set (aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ) :=
    {x | eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) ≠ 0} ∩ {x | x (Sum.inr c) ≠ 0}
  have h_step_26234 : IsOpen O₁ := by
    refine IsOpen.inter (isOpen_ne_fun ?_ continuous_const)
      (isOpen_ne_fun (continuous_apply _) continuous_const)
    exact (MvPolynomial.continuous_eval (mvpolyComplexFinsetDef_19 T)).comp
      (continuous_pi fun c => continuous_apply _)
  have hp₀ : matrixComplexDef_45 M τ z₀ ∈ O₁ := ⟨h_step_9666, hc⟩
  refine ⟨O₁ ∩ O₂, Filter.inter_mem (h_step_26234.mem_nhds hp₀) h_step_28282, ?_⟩
  rintro x ⟨h_step_48475, h_step_51277, h_step_2195⟩
  obtain ⟨τ', hτ', z, s, r, rfl⟩ := h_step_48851 x h_step_48475 ⟨T, hT, h_step_51277.1⟩ ⟨c, h_step_51277.2⟩
  obtain ⟨τ'', z', s', r', h_step_45830, heq, h_step_20134, h_step_32627, h_step_11817, hrε⟩ := aux_sym_5649 τ' z s r hτ' h_step_2195
  refine ⟨(fun p => matrixComplexDef_47 p (τ'' - τ), z', s', r'), hball ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq,
      max_lt_iff, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero]
    refine ⟨norm_lt_of_matrix_complex_lem hε fun i j => ?_, (pi_norm_lt_iff hε).2 fun j => ?_, h_step_11817, hrε⟩
    · simpa only [Matrix.sub_apply] using h_step_20134 i j
    · simpa only [Pi.sub_apply] using h_step_32627 j
  · change aux_sym_534 M (matrixComplexSumDef_16 τ _) z' s' r' = _
    rw [eq_of_matrix_complex_lem_85 hτ.1 h_step_45830.1]
    exact heq

end aux_sym_5167.aux_sym_6953
