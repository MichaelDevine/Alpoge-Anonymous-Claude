import Proofs.MatrixLinear.CoreArithmeticNs3214SuppCoeff

noncomputable section
open Matrix
open scoped InnerProductSpace
namespace SmoothHypersurfaces.CoreArithmeticNs3214
namespace MatrixLinearNs14
variable {r : ℕ} (Y Z : Matrix (Fin r) (Fin r) ℂ)
theorem matrixDef_726 : ‖suppCoeffDef Y‖ ^ 2 = ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl
theorem core_arithmetic_le_lem (β : Fin r → ℂ) : matrixNormSumDef (Y *ᵥ β) ≤ ‖suppCoeffDef Y‖ ^ 2 * matrixNormSumDef β := by
  rw [matrixDef_726, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun j _ => norm_mul_le (Y i j) (β j)) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
theorem suppSumDef : ‖suppCoeffDef (Y * Z)‖ ^ 2 = ∑ j, matrixNormSumDef (Y *ᵥ fun i => Z i j) := by
  rw [matrixDef_726, Finset.sum_comm]
  rfl
end MatrixLinearNs14
open MatrixLinearNs14

theorem euclid_matrix_eq_lem : IsMatrixBijNormLePred := fun r => by
  refine ⟨⟨fun Y Z e => Matrix.ext fun i j => congrArg (fun v : EuclideanSpace ℂ (Fin r × Fin r) => v (i, j)) e,
    fun v => ⟨Matrix.of fun i j => v (i, j), rfl⟩⟩, fun Y Z => ⟨?_, (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_,
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_, MatrixLinearNs14.suppSumDef Y Z, core_arithmetic_le_lem Y, fun a h => ?_⟩⟩
  · rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [MatrixLinearNs14.suppSumDef, mul_pow, matrixDef_726 Z, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => core_arithmetic_le_lem Y _
  · rw [matrixDef_726, matrixDef_726, Finset.sum_comm]
    simp
  rcases r.eq_zero_or_pos with rfl | p
  · simp [Subsingleton.elim Y 0]
  have a0 := (norm_nonneg _).trans (h ⟨0, p⟩ ⟨0, p⟩)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ((matrixDef_726 Y).trans_le ((Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2).trans_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end SmoothHypersurfaces.CoreArithmeticNs3214
