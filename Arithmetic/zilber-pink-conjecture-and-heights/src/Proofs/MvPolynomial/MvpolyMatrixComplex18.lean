module

public import Proofs.MvPolynomial.MvpolyMatrixIdeal18

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

private theorem matrix_complex_lem_41 (g : ℕ) : AuxNs1421 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(Matrix.isSymm_one).smul I, ?_⟩
  have h : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h]
  exact Matrix.PosDef.one

private theorem mem_of_matrix_complex_lem_11 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) : aux_sym_2204 M τ ∈ matrixComplexDef_120 g M := by
  refine ⟨τ, hτ, 1, ?_⟩
  funext y
  cases y <;> simp [aux_sym_2204]

private theorem eval_eq_of_complex_finset_lem {g M : ℕ} (T : Finset (aux_sym_10374 g M))
    (x : aux_sym_10374 g M ⊕ Frame g M → ℂ) :
    eval x (rename Sum.inl (mvpolyComplexFinsetDef_19 T)) = eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) := by
  rw [eval_rename]
  rfl

theorem aux_lem_23931 : auxDef_4727 := by
  intro h_step_12344 h_step_23692 g
  obtain ⟨M₀, h_step_7816, hM⟩ := h_step_12344 g
  refine ⟨4 * M₀, by omega, fun M h_step_52482 hdvd => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 M₀) hdvd
  have h_step_4008 : M₀ ∣ M := dvd_trans (dvd_mul_left M₀ 4) hdvd
  obtain ⟨T, hT, h_step_9666⟩ := h_step_23692 g M h_step_52482 h4 _ (matrix_complex_lem_41 g)
  refine ⟨rename Sum.inl (mvpolyComplexFinsetDef_19 T), ⟨_, matrix_complex_lem_41 g, ?_⟩, fun x hx hxh => ?_⟩
  · rw [eval_eq_of_complex_finset_lem]
    exact h_step_9666
  · have hz : x ∈ zeroLocus ℂ (mvpolyIdealComplexDef_25 g M) := by
      intro p hp
      change eval x p = 0
      exact hx p fun τ hτ => hp _ (mem_of_matrix_complex_lem_11 (M := M) hτ)
    rw [eval_eq_of_complex_finset_lem] at hxh
    obtain ⟨τ, hτ, s, hs⟩ := hM M h_step_52482 h_step_4008 x hz ⟨T, hT, hxh⟩
    exact ⟨τ, hτ, s, hs⟩

end aux_sym_5167.aux_sym_6953
