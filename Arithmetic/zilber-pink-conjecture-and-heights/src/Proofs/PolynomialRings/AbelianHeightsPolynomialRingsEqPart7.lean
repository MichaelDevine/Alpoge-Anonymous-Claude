module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPoly190

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private lemma polynomial_rings_eq_of_matrix_lem_70 (M : ℕ) (τ : Matrix (Fin 0) (Fin 0) ℂ) (z : Fin 0 → ℂ)
    (c : CoreArithmeticNs3768 0 M) : matrixDef_362 M τ z c = 1 := by
  simp [matrixDef_362, tsum_fintype]

private lemma polynomial_rings_eq_lem_1986 (M k : ℕ) (c : CoreArithmeticNs3768 0 M) :
    IsSumLtPred22 M k c = 1 := by
  simp [IsSumLtPred22]

theorem polynomial_rings_eq_lem_3276 : IsMatrixLinearLtPred8 := by
  intro M hM φ k _ _ σ _ τ hτ
  refine ⟨τ, 1, hτ, ?_, fun P => ?_⟩
  · funext c
    simp [matrixDef_668, polynomial_rings_eq_of_matrix_lem_70, polynomial_rings_eq_lem_1986]
  · simp only [polynomial_rings_eq_of_matrix_lem_70, polynomial_rings_eq_lem_1986, mul_one, eval_map]
    have h : eval₂ (φ : ℂ →+* ℂ) (fun _ => (1 : ℂ)) P = φ (eval (fun _ => 1) P) := by
      rw [show φ (eval (fun _ => 1) P) = (φ : ℂ →+* ℂ) (eval (fun _ => 1) P) from rfl,
        eval₂_comp]
      simp [Function.comp_def]
    rw [h, map_eq_zero_iff _ φ.injective]

end Arithmetic2.AbelianHeights
