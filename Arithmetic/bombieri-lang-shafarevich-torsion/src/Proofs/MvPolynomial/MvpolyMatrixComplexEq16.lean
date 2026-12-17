module
public import Proofs.Convex.ConvexMvpolyPoly7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

variable {g : ℕ}

private lemma eq_of_matrix_complex_lem_250 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : aux_sym_10374 g M) : matrixComplexDef_138 M τ c = mvpolyMatrixComplexDef_55 M 1 τ c := by
  unfold matrixComplexDef_138 aux_sym_3667 mvpolyMatrixComplexDef_55
  refine tsum_congr fun n => ?_
  simp [mvpolyMatrixComplexDef_17]
  rfl

private lemma eq_of_mvpoly_matrix_lem_10 (M : ℕ) (a : ℂ) (Q : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M) :
    mvpolyMatrixComplexDef_55 M (C a * Q) τ c = a * mvpolyMatrixComplexDef_55 M Q τ c := by
  unfold mvpolyMatrixComplexDef_55
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [mvpolyMatrixComplexDef_17, eval_mul, eval_C, mul_assoc]

private lemma mvpoly_matrix_lem_3 (a b : Fin g) :
    ∑ i, ∑ j, C ((Matrix.single a b (1 : ℂ)) i j) * X i * X j =
      (X a * X b : MvPolynomial (Fin g) ℂ) := by
  simp only [Matrix.single_apply, ite_and, apply_ite C, map_one, map_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

private lemma aux_eq_lem_8018 (p : auxDef_8359 g) :
    complexDef_536 (matrixComplexDef_129 p) = C (2 * Real.pi * I) * (X p.1.1 * X p.1.2) := by
  simp only [complexDef_536, matrixComplexDef_129, Matrix.add_apply, map_add, add_mul,
    Finset.sum_add_distrib, mvpoly_matrix_lem_3, map_mul, map_ofNat]
  ring

theorem aux_lem_7975 : auxDef_9488 := by
  intro hreg g M τ c
  refine ⟨eq_of_matrix_complex_lem_250 M τ c, fun hτ p => ?_⟩
  have h_step_55675 : (fun t : ℂ => matrixComplexDef_138 M (τ + t • matrixComplexDef_129 p) c) =
      fun t : ℂ => mvpolyMatrixComplexDef_55 M 1 (τ + t • matrixComplexDef_129 p) c :=
    funext fun t => eq_of_matrix_complex_lem_250 M _ c
  have hd := (hreg g M 1 c).2.2.2 τ hτ (matrixComplexDef_129 p)
  have aux_sym_8036 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  unfold matrixComplexDerivDef_16
  rw [h_step_55675, hd.deriv, one_mul, aux_eq_lem_8018, eq_of_mvpoly_matrix_lem_10,
    mul_div_cancel_left₀ _ aux_sym_8036]

end aux_sym_5167.aux_sym_6953
