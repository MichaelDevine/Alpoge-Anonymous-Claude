module

public import Proofs.PolynomialRings.AbelianHeightsMatrix220

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g : ℕ}

private theorem polynomial_rings_subset_lem_38 (g M : ℕ) :
    IsMvpolyPolyIdealExistsPred84 g M ⊆ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem polynomial_rings_eq_of_matrix_lem_80 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ) :
    matrixDef_220 M τ (0, z₀, 1, 1) = matrixDef_232 M τ z₀ := by
  have h0 : matrixSumMatrixDef_22 τ 0 = τ := by simp [matrixSumMatrixDef_22]
  simp only [matrixDef_220, matrixDef_34, h0, one_smul]
  rfl

private theorem polynomial_rings_eq_lem_1464 {M : ℕ} (T : Finset (CoreArithmeticNs3768 g M)) (c : CoreArithmeticNs3768 g M)
    (x : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ) :
    eval x (rename Sum.inl (mvpolyPolyProdDef_52 T) * X (Sum.inr c)) =
      eval (fun c' => x (Sum.inl c')) (mvpolyPolyProdDef_52 T) * x (Sum.inr c) := by
  rw [eval_mul, eval_rename, eval_X]
  rfl

theorem polynomial_rings_eq_lem_4996 : IsPolynomialRingsEqPred936 := by
  intro h_step_hyp_26796 h_step_hyp_23672 h_step_hyp_1060 h_step_hyp_9298 h_step_hyp_40010 g
  obtain ⟨M₁, hM₁, hI⟩ := h_step_hyp_1060 g
  obtain ⟨M₂, hM₂, hC⟩ := h_step_hyp_9298 g
  refine ⟨4 * M₁ * M₂, by positivity, fun M hM hdvd τ z₀ hτ hz₀ => ?_⟩
  have h4 : 4 ∣ M := ((dvd_mul_right 4 M₁).mul_right M₂).trans hdvd
  have h1 : M₁ ∣ M := ((dvd_mul_left M₁ 4).mul_right M₂).trans hdvd
  have h2 : M₂ ∣ M := (dvd_mul_left M₂ (4 * M₁)).trans hdvd
  obtain ⟨T, hT, hχ⟩ := h_step_hyp_26796 g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  have hp : matrixDef_232 M τ z₀ ∈ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M) := by
    refine polynomial_rings_subset_lem_38 g M ⟨τ, hτ, z₀, 1, 1, ?_⟩
    simp only [one_smul]
    rfl
  have h_step_hyp_11700 : eval (matrixDef_232 M τ z₀) (rename Sum.inl (mvpolyPolyProdDef_52 T) * X (Sum.inr c)) ≠ 0 := by
    rw [polynomial_rings_eq_lem_1464]
    exact mul_ne_zero hχ hc
  obtain ⟨ε, hε, hS, hsmooth, hinj⟩ := hI M hM h1 τ z₀ hτ
  have hV : IsOpen (Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hw₀ : ((0, z₀, 1, 1) : (matrixDef_580 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) ∈
      Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)) :=
    ⟨Metric.mem_ball_self hε, trivial⟩
  have hmaps : ∀ w ∈ Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)),
      matrixDef_220 M τ w ∈ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M) := fun w hw =>
    polynomial_rings_subset_lem_38 g M
      ⟨matrixSumMatrixDef_22 τ w.1, hS w.1 (mem_ball_zero_iff.1 hw.1), w.2.1, w.2.2.1, w.2.2.2, rfl⟩
  obtain ⟨d, 𝒢, h𝒢, hD⟩ := h_step_hyp_40010 _ (mvpolyPolyIdealDef_52 g M) (h_step_hyp_23672 g M hM)
    (rename Sum.inl (mvpolyPolyProdDef_52 T) * X (Sum.inr c)) (matrixDef_232 M τ z₀) hp h_step_hyp_11700 _
    (matrixDef_220 M τ) _ _ hV hw₀ hsmooth hinj (polynomial_rings_eq_of_matrix_lem_80 M τ z₀) hmaps
    (hC M hM h2 τ z₀ hτ ⟨c, hc⟩)
  refine ⟨d, 𝒢, rename Sum.inl (mvpolyPolyProdDef_52 T) * X (Sum.inr c), h𝒢, fun x hx hxh => ?_, hD⟩
  rw [polynomial_rings_eq_lem_1464] at hxh
  exact ⟨hx, ⟨T, hT, left_ne_zero_of_mul hxh⟩, ⟨c, right_ne_zero_of_mul hxh⟩⟩

end Arithmetic2.AbelianHeights
