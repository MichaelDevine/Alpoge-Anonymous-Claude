import Proofs.MvPolynomial.MvpolyMatrixDet55

noncomputable section
open Matrix
open scoped InnerProductSpace
namespace aux_sym_4033.aux_sym_8701
namespace aux_sym_67
variable {r : ℕ} (Y Z : Matrix (Fin r) (Fin r) ℂ)
theorem aux_sym_8261 : ‖aux_sym_317 Y‖ ^ 2 = ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl
theorem aux_sym_13 (β : Fin r → ℂ) : aux_sym_1914 (Y *ᵥ β) ≤ ‖aux_sym_317 Y‖ ^ 2 * aux_sym_1914 β := by
  rw [aux_sym_8261, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun j _ => norm_mul_le (Y i j) (β j)) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
theorem aux_sym_139 : ‖aux_sym_317 (Y * Z)‖ ^ 2 = ∑ j, aux_sym_1914 (Y *ᵥ fun i => Z i j) := by
  rw [aux_sym_8261, Finset.sum_comm]
  rfl
end aux_sym_67
open aux_sym_67

theorem aux_lem_25620 : matrixTraceComplexDef := fun r => by
  refine ⟨⟨fun Y Z e => Matrix.ext fun i j => congrArg (fun v : EuclideanSpace ℂ (Fin r × Fin r) => v (i, j)) e,
    fun v => ⟨Matrix.of fun i j => v (i, j), rfl⟩⟩, fun Y Z => ⟨?_, (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_,
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_, aux_sym_67.aux_sym_139 Y Z, aux_sym_13 Y, fun a h => ?_⟩⟩
  · rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [aux_sym_67.aux_sym_139, mul_pow, aux_sym_8261 Z, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => aux_sym_13 Y _
  · rw [aux_sym_8261, aux_sym_8261, Finset.sum_comm]
    simp
  rcases r.eq_zero_or_pos with rfl | p
  · simp [Subsingleton.elim Y 0]
  have a0 := (norm_nonneg _).trans (h ⟨0, p⟩ ⟨0, p⟩)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ((aux_sym_8261 Y).trans_le ((Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2).trans_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end aux_sym_4033.aux_sym_8701
