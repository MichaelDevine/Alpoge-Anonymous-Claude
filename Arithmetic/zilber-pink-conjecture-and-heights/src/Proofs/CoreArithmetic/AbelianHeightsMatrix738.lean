module
public import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix128

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

private def matrixDef_738 {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g N) (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / N
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
    2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N))

private lemma sum_eq_of_matrix_lem_188 {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : CoreArithmeticNs3768 g N) :
    matrixDef_362 N τ z c = ∑' n, matrixDef_738 N τ z c n :=
  rfl

private lemma matrix_linear_eq_of_matrix_lem_204 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (x y : Fin g → ℂ) : x ⬝ᵥ τ *ᵥ y = y ⬝ᵥ τ *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma core_arithmetic_eq_of_matrix_lem_64 {g N : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) (c : CoreArithmeticNs3768 g N)
    (n : Fin g → ℤ) :
    matrixDef_738 N τ (z + matrixMatrixDef_236 τ p q) c n =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        matrixDef_738 N τ z c (n + p) := by
  set abelianHeightsDef_792 : Fin g → ℂ := fun j => (p j : ℂ)
  set mvpoly_poly_tot_deg_eq_lem_16 : Fin g → ℂ := fun j => (q j : ℂ)
  set matrix_linear_le_lem_2276 : Fin g → ℂ := fun j => (n j : ℂ)
  set α : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / N
  set w : Fin g → ℂ := fun j => z j + ((c.2 j : ℕ) : ℂ) / N
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = matrix_linear_le_lem_2276 + α := rfl
  have core_arithmetic_eq_lem_15176 : (fun j => ((n + p) j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = matrix_linear_le_lem_2276 + α + abelianHeightsDef_792 := by
    funext j
    simp only [Pi.add_apply, Int.cast_add, matrix_linear_le_lem_2276, α, abelianHeightsDef_792]
    ring
  have hz : (fun j => (z + matrixMatrixDef_236 τ p q) j + ((c.2 j : ℕ) : ℂ) / N) =
      w + τ *ᵥ abelianHeightsDef_792 + mvpoly_poly_tot_deg_eq_lem_16 := by
    funext j
    simp only [matrixMatrixDef_236, Pi.add_apply, w, abelianHeightsDef_792, mvpoly_poly_tot_deg_eq_lem_16]
    ring
  have hk : (((n ⬝ᵥ q : ℤ)) : ℂ) = matrix_linear_le_lem_2276 ⬝ᵥ mvpoly_poly_tot_deg_eq_lem_16 := by
    simp [dotProduct, matrix_linear_le_lem_2276, mvpoly_poly_tot_deg_eq_lem_16]
  simp only [matrixDef_738]
  rw [hu, core_arithmetic_eq_lem_15176, hz, show (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) = w from rfl]
  conv_rhs => rw [← mul_one (exp _ * exp _), ← exp_int_mul_two_pi_mul_I (n ⬝ᵥ q)]
  rw [← exp_add, ← exp_add, hk]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [matrix_linear_eq_of_matrix_lem_204 hτ abelianHeightsDef_792 matrix_linear_le_lem_2276, matrix_linear_eq_of_matrix_lem_204 hτ abelianHeightsDef_792 α]
  ring

end Arithmetic2.AbelianHeights

public section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

theorem core_arithmetic_eq_lem_23976 : IsMatrixEqPred70 := by
  intro g N τ z p q c hτ
  simp only [sum_eq_of_matrix_lem_188, core_arithmetic_eq_of_matrix_lem_64 hτ]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight p).tsum_eq (matrixDef_738 N τ z c)

end Arithmetic2.AbelianHeights

end
