module

public import Proofs.Convex.ConvexMvpolyPoly7

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g : ℕ}

private theorem matrix_complex_lem_18 (a : ℂ) :
    matrixComplexDerivDef_11 (fun _ : Matrix (Fin g) (Fin g) ℂ => a) :=
  fun _ _ _ => differentiableAt_const a

private theorem of_matrix_complex_lem_105 {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : matrixComplexDerivDef_11 F) (hG : matrixComplexDerivDef_11 G) :
    matrixComplexDerivDef_11 (fun τ => F τ + G τ) :=
  fun τ hτ D => (hF τ hτ D).add (hG τ hτ D)

private theorem of_matrix_complex_lem_56 {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : matrixComplexDerivDef_11 F) (hG : matrixComplexDerivDef_11 G) :
    matrixComplexDerivDef_11 (fun τ => F τ * G τ) :=
  fun τ hτ D => (hF τ hτ D).mul (hG τ hτ D)

public theorem aux_lem_17031 : mvpolyMatrixComplexDef_56 := by
  intro g σ F hF P
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨matrix_complex_lem_18 _, continuousOn_const⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨of_matrix_complex_lem_105 hp.1 hq.1, hp.2.add hq.2⟩
  | mul_X p s hp =>
    simp only [map_mul, aeval_X]
    exact ⟨of_matrix_complex_lem_56 hp.1 (hF s).1, hp.2.mul (hF s).2⟩

end aux_sym_5167.aux_sym_6953
