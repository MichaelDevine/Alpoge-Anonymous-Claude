module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule14

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private lemma eq_of_matrix_complex_lem_129 (M : ℕ) (τ : Matrix (Fin 0) (Fin 0) ℂ) (z : Fin 0 → ℂ)
    (c : aux_sym_10374 0 M) : aux_sym_3667 M τ z c = 1 := by
  simp [aux_sym_3667, tsum_fintype]

private lemma aux_eq_lem_4648 (M k : ℕ) (c : aux_sym_10374 0 M) :
    complexExpSumDef_5 M k c = 1 := by
  simp [complexExpSumDef_5]

theorem aux_lem_14810 : auxDef_1606 := by
  intro M hM φ k _ _ σ _ τ hτ
  refine ⟨τ, 1, hτ, ?_, fun P => ?_⟩
  · funext c
    simp [matrixComplexDef_138, eq_of_matrix_complex_lem_129, aux_eq_lem_4648]
  · simp only [eq_of_matrix_complex_lem_129, aux_eq_lem_4648, mul_one, eval_map]
    have h : eval₂ (φ : ℂ →+* ℂ) (fun _ => (1 : ℂ)) P = φ (eval (fun _ => 1) P) := by
      rw [show φ (eval (fun _ => 1) P) = (φ : ℂ →+* ℂ) (eval (fun _ => 1) P) from rfl,
        eval₂_comp]
      simp [Function.comp_def]
    rw [h, map_eq_zero_iff _ φ.injective]

end aux_sym_5167.aux_sym_6953
