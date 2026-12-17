module

public import Proofs.MvPolynomial.MvpolyMatrixIdeal14

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g : ℕ}

private theorem complex_subset_lem_2 (g M : ℕ) :
    matrixComplexDef_86 g M ⊆ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem eq_of_matrix_complex_lem_141 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ) :
    matrixComplexDef_41 M τ (0, z₀, 1, 1) = matrixComplexDef_45 M τ z₀ := by
  have h0 : matrixComplexSumDef_16 τ 0 = τ := by simp [matrixComplexSumDef_16]
  simp only [matrixComplexDef_41, aux_sym_534, h0, one_smul]
  rfl

private theorem eval_of_complex_finset_lem {M : ℕ} (T : Finset (aux_sym_10374 g M)) (c : aux_sym_10374 g M)
    (x : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ) :
    eval x (rename Sum.inl (mvpolyComplexFinsetDef_19 T) * X (Sum.inr c)) =
      eval (fun c' => x (Sum.inl c')) (mvpolyComplexFinsetDef_19 T) * x (Sum.inr c) := by
  rw [eval_mul, eval_rename, eval_X]
  rfl

theorem aux_lem_22393 : auxDef_8033 := by
  intro h_step_23692 h_step_20964 h_step_877 h_step_8171 h_step_35302 g
  obtain ⟨M₁, hM₁, hI⟩ := h_step_877 g
  obtain ⟨M₂, hM₂, hC⟩ := h_step_8171 g
  refine ⟨4 * M₁ * M₂, by positivity, fun M hM hdvd τ z₀ hτ hz₀ => ?_⟩
  have h4 : 4 ∣ M := ((dvd_mul_right 4 M₁).mul_right M₂).trans hdvd
  have h1 : M₁ ∣ M := ((dvd_mul_left M₁ 4).mul_right M₂).trans hdvd
  have h2 : M₂ ∣ M := (dvd_mul_left M₂ (4 * M₁)).trans hdvd
  obtain ⟨T, hT, hχ⟩ := h_step_23692 g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  have hp : matrixComplexDef_45 M τ z₀ ∈ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M) := by
    refine complex_subset_lem_2 g M ⟨τ, hτ, z₀, 1, 1, ?_⟩
    simp only [one_smul]
    rfl
  have h_step_10293 : eval (matrixComplexDef_45 M τ z₀) (rename Sum.inl (mvpolyComplexFinsetDef_19 T) * X (Sum.inr c)) ≠ 0 := by
    rw [eval_of_complex_finset_lem]
    exact mul_ne_zero hχ hc
  obtain ⟨ε, hε, hS, hsmooth, hinj⟩ := hI M hM h1 τ z₀ hτ
  have hV : IsOpen (Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hw₀ : ((0, z₀, 1, 1) : (auxDef_8359 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) ∈
      Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)) :=
    ⟨Metric.mem_ball_self hε, trivial⟩
  have hmaps : ∀ w ∈ Metric.ball (0 : auxDef_8359 g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)),
      matrixComplexDef_41 M τ w ∈ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M) := fun w hw =>
    complex_subset_lem_2 g M
      ⟨matrixComplexSumDef_16 τ w.1, hS w.1 (mem_ball_zero_iff.1 hw.1), w.2.1, w.2.2.1, w.2.2.2, rfl⟩
  obtain ⟨d, 𝒢, h𝒢, hD⟩ := h_step_35302 _ (mvpolyIdealComplexDef_17 g M) (h_step_20964 g M hM)
    (rename Sum.inl (mvpolyComplexFinsetDef_19 T) * X (Sum.inr c)) (matrixComplexDef_45 M τ z₀) hp h_step_10293 _
    (matrixComplexDef_41 M τ) _ _ hV hw₀ hsmooth hinj (eq_of_matrix_complex_lem_141 M τ z₀) hmaps
    (hC M hM h2 τ z₀ hτ ⟨c, hc⟩)
  refine ⟨d, 𝒢, rename Sum.inl (mvpolyComplexFinsetDef_19 T) * X (Sum.inr c), h𝒢, fun x hx hxh => ?_, hD⟩
  rw [eval_of_complex_finset_lem] at hxh
  exact ⟨hx, ⟨T, hT, left_ne_zero_of_mul hxh⟩, ⟨c, right_ne_zero_of_mul hxh⟩⟩

end aux_sym_5167.aux_sym_6953
