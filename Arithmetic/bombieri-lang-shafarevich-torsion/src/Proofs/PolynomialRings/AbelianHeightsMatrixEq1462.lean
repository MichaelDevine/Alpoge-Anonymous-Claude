module

public import Proofs.MatrixLinear.AbelianHeightsMatrixAbs

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g : ℕ}

private theorem matrix_eq_lem_1462 (a : ℂ) :
    IsDiffMatrixMatrixMemPred (fun _ : Matrix (Fin g) (Fin g) ℂ => a) :=
  fun _ _ _ => differentiableAt_const a

private theorem polynomial_rings_eq_of_matrix_lem_150 {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : IsDiffMatrixMatrixMemPred F) (hG : IsDiffMatrixMatrixMemPred G) :
    IsDiffMatrixMatrixMemPred (fun τ => F τ + G τ) :=
  fun τ hτ D => (hF τ hτ D).add (hG τ hτ D)

private theorem polynomial_rings_eq_of_matrix_lem_74 {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : IsDiffMatrixMatrixMemPred F) (hG : IsDiffMatrixMatrixMemPred G) :
    IsDiffMatrixMatrixMemPred (fun τ => F τ * G τ) :=
  fun τ hτ D => (hF τ hτ D).mul (hG τ hτ D)

public theorem mvpoly_poly_abs_eq_lem_36 : IsMvpolyPolyContEqPred2 := by
  intro g σ F hF P
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨matrix_eq_lem_1462 _, continuousOn_const⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨polynomial_rings_eq_of_matrix_lem_150 hp.1 hq.1, hp.2.add hq.2⟩
  | mul_X p s hp =>
    simp only [map_mul, aeval_X]
    exact ⟨polynomial_rings_eq_of_matrix_lem_74 hp.1 (hF s).1, hp.2.mul (hF s).2⟩

end Arithmetic2.AbelianHeights
