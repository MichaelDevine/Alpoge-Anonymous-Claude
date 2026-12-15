module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearStruct240

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private theorem matrix_iff_of_mvpoly_poly_lem {g M : ℕ} (hM : 0 < M)
    (hfin : IsMatrixAbsLtPred2 g M) (matrix_linear_eq_lem_5150 : IsMvpolyPolyMatrixLtPred18 g M)
    (huniq : IsMatrixHasSumNormNeZeroPred g) (h_step_hyp_7594 : IsMatrixNeZeroPred12 g M)
    (R : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) :
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), Siegel τ →
      eval (matrixDef_648 M τ z) R = 0) ↔ ∀ A v, mvpolyPolyDef_1262 R A v = 0 := by
  constructor
  · intro h A v
    have hc := huniq (M ^ 2) (fun MatrixLinearOneNs2 => mvpolyPolyDef_1262 R MatrixLinearOneNs2.1 MatrixLinearOneNs2.2) (pow_pos hM 2) ?_ ?_
    · exact congrFun hc (A, v)
    · rintro ⟨A', v'⟩ coeff_ne_zero_of_val_lem
      have hne' : ∑ m ∈ R.support, R.coeff m * matrixDef_918 m A' v' ≠ 0 := coeff_ne_zero_of_val_lem
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      exact (h_step_hyp_7594 hfin hM m A' v').2 (right_ne_zero_of_mul hm)
    · intro τ z hτ
      have hs := matrix_linear_eq_lem_5150 hM R τ z hτ
      rw [h τ z hτ] at hs
      exact hs
  · intro h τ z hτ
    obtain ⟨-, hs⟩ := matrix_linear_eq_lem_5150 hM R τ z hτ
    have h0 : HasSum (fun MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        mvpolyPolyDef_1262 R MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z) 0 := by
      simp [h]
    exact hs.unique h0

theorem polynomial_rings_eq_lem_3014 : IsMatrixLinearLtPred34 := by
  intro g M hM hcomp hfin matrix_linear_eq_lem_5150 huniq h_step_hyp_7594 h_step_hyp_40776 htc φ k hk hφ σ hσ P h_exists_hyp_426
  have key := fun R => matrix_iff_of_mvpoly_poly_lem hM hfin matrix_linear_eq_lem_5150 huniq h_step_hyp_7594 R
  calc P ∈ mvpolyPolyIdealDef_52 g M
      ↔ ∀ d e A v, mvpolyPolyDef_1262 (mvpolyPolyMvpolyDef_232 d e P) A v = 0 := by
        rw [hcomp]
        exact forall₂_congr fun d e => key _
    _ ↔ ∀ d e A v, mvpolyPolyDef_1262 (mvpolyPolyMvpolyDef_232 d e
          (mvpolyPolyDef_406 σ (IsSumLtPred22 M k) (P.map (φ : ℂ →+* ℂ)))) A v = 0 := by
        refine forall₄_congr fun d e A v => ?_
        rw [htc, h_step_hyp_40776 φ k hk hφ σ hσ, map_eq_zero_iff φ φ.injective]
    _ ↔ mvpolyPolyDef_406 σ (IsSumLtPred22 M k) (P.map (φ : ℂ →+* ℂ)) ∈ mvpolyPolyIdealDef_52 g M := by
        rw [hcomp]
        exact (forall₂_congr fun d e => key _).symm

end Arithmetic2.AbelianHeights

end
