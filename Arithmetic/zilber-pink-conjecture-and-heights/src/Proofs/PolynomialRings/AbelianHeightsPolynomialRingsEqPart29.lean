module
public import Proofs.MatrixLinear.AbelianHeightsMatrixAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

private lemma polynomial_rings_eq_of_matrix_lem_158 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CoreArithmeticNs3768 g M) : matrixDef_668 M τ c = mvpolyPolyDef_1416 M 1 τ c := by
  unfold matrixDef_668 matrixDef_362 mvpolyPolyDef_1416
  refine tsum_congr fun n => ?_
  simp [mvpolyPolyDef_486]
  rfl

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_542 (M : ℕ) (a : ℂ) (Q : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M) :
    mvpolyPolyDef_1416 M (C a * Q) τ c = a * mvpolyPolyDef_1416 M Q τ c := by
  unfold mvpolyPolyDef_1416
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [mvpolyPolyDef_486, eval_mul, eval_C, mul_assoc]

private lemma mvpoly_poly_matrix_eq_lem_14 (a b : Fin g) :
    ∑ i, ∑ j, C ((Matrix.single a b (1 : ℂ)) i j) * X i * X j =
      (X a * X b : MvPolynomial (Fin g) ℂ) := by
  simp only [Matrix.single_apply, ite_and, apply_ite C, map_one, map_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

private lemma polynomial_rings_eq_lem_3586 (p : matrixDef_580 g) :
    matrixDef_804 (matrixDef_632 p) = C (2 * Real.pi * I) * (X p.1.1 * X p.1.2) := by
  simp only [matrixDef_804, matrixDef_632, Matrix.add_apply, map_add, add_mul,
    Finset.sum_add_distrib, mvpoly_poly_matrix_eq_lem_14, map_mul, map_ofNat]
  ring

theorem polynomial_rings_eq_lem_1700 : IsMatrixLinearEqPred1318 := by
  intro hreg g M τ c
  refine ⟨polynomial_rings_eq_of_matrix_lem_158 M τ c, fun hτ p => ?_⟩
  have h_eq_hyp_9734 : (fun t : ℂ => matrixDef_668 M (τ + t • matrixDef_632 p) c) =
      fun t : ℂ => mvpolyPolyDef_1416 M 1 (τ + t • matrixDef_632 p) c :=
    funext fun t => polynomial_rings_eq_of_matrix_lem_158 M _ c
  have hd := (hreg g M 1 c).2.2.2 τ hτ (matrixDef_632 p)
  have coeff_ne_zero_of_val_lem : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  unfold matrixDef_464
  rw [h_eq_hyp_9734, hd.deriv, one_mul, polynomial_rings_eq_lem_3586, polynomial_rings_eq_of_mvpoly_poly_lem_542,
    mul_div_cancel_left₀ _ coeff_ne_zero_of_val_lem]

end Arithmetic2.AbelianHeights
