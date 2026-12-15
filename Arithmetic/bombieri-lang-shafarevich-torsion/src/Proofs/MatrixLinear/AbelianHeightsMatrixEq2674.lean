module

public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdealPart4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

private theorem matrix_eq_lem_2674 (g : ℕ) : Siegel (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(Matrix.isSymm_one).smul I, ?_⟩
  have h : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h]
  exact Matrix.PosDef.one

private theorem matrix_linear_mem_of_matrix_lem_58 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) : matrixDef_196 M τ ∈ IsMvpolyPolyIdealExistsPred112 g M := by
  refine ⟨τ, hτ, 1, ?_⟩
  funext y
  cases y <;> simp [matrixDef_196]

private theorem matrix_linear_eq_lem_11796 {g M : ℕ} (T : Finset (CoreArithmeticNs3768 g M))
    (x : CoreArithmeticNs3768 g M ⊕ Frame g M → ℂ) :
    eval x (rename Sum.inl (mvpolyPolyProdDef_52 T)) = eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) := by
  rw [eval_rename]
  rfl

theorem matrix_linear_eq_lem_10112 : IsPolynomialRingsEqPred510 := by
  intro h_step_hyp_13994 h_step_hyp_26796 g
  obtain ⟨M₀, h_step_hyp_8892, hM⟩ := h_step_hyp_13994 g
  refine ⟨4 * M₀, by omega, fun M h_lt_hyp_2154 hdvd => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 M₀) hdvd
  have h_dvd_hyp_10 : M₀ ∣ M := dvd_trans (dvd_mul_left M₀ 4) hdvd
  obtain ⟨T, hT, h_ne_zero_hyp_318⟩ := h_step_hyp_26796 g M h_lt_hyp_2154 h4 _ (matrix_eq_lem_2674 g)
  refine ⟨rename Sum.inl (mvpolyPolyProdDef_52 T), ⟨_, matrix_eq_lem_2674 g, ?_⟩, fun x hx hxh => ?_⟩
  · rw [matrix_linear_eq_lem_11796]
    exact h_ne_zero_hyp_318
  · have hz : x ∈ zeroLocus ℂ (mvpolyPolyIdealDef_92 g M) := by
      intro p hp
      change eval x p = 0
      exact hx p fun τ hτ => hp _ (matrix_linear_mem_of_matrix_lem_58 (M := M) hτ)
    rw [matrix_linear_eq_lem_11796] at hxh
    obtain ⟨τ, hτ, s, hs⟩ := hM M h_lt_hyp_2154 h_dvd_hyp_10 x hz ⟨T, hT, hxh⟩
    exact ⟨τ, hτ, s, hs⟩

end Arithmetic2.AbelianHeights
