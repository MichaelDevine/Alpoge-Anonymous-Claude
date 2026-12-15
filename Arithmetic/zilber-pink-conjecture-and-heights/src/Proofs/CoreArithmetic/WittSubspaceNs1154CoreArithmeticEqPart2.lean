import Proofs.WittSubspace.WittSubspaceNs1154WittSubspace1048
import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred238

namespace Arithmetic2.AbelianHeights.WittSubspaceNs1154

open Complex Matrix CoreArithmeticNs1168.K CoreArithmeticNs2522

variable {g : ℕ}

theorem core_arithmetic_eq_of_matrix_lem_766 (τ : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g))
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    convex_measure_exists_lem_240 τ (a + (2 : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) = convex_measure_exists_lem_240 τ a + (2 : ℂ) • Arithmetic2.AbelianHeights.matrixMatrixDef_236 τ l.1 l.2 := by
  funext i
  simp only [convex_measure_exists_lem_240, artinGaloisDef_132, polynomial_rings_ne_zero_of_matrix_abs_lem, Arithmetic2.AbelianHeights.matrixMatrixDef_236, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

theorem core_arithmetic_eq_lem_19734 : IsMatrixExistsPred238 := by
  intro g τ z z' hτ h_step_hyp_2004
  have h : MatrixLinearNs1282 τ := hτ
  obtain ⟨a, rfl⟩ := polynomial_rings_exists_lem_716 h z
  obtain ⟨a', rfl⟩ := polynomial_rings_exists_lem_716 h z'
  obtain ⟨κ, hκ, e⟩ := h_step_hyp_2004
  have det_eq_lem_278 (b : V (Fin g)) : suppCoeffDef 2 τ ((2 : ℝ)⁻¹ • b) = core_arithmetic_nonempty_lem 2 τ b := funext fun t => by
    rw [witt_subspace_ne_zero_lem_248 h, CoreArithmeticNs1168.K.suppCoeffDef, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  have key : suppCoeffDef 2 τ ((2 : ℝ)⁻¹ • a') = (ex (artinGaloisDef_132 a'.1 ⬝ᵥ convex_measure_exists_lem_240 τ a') * κ *
      (ex (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 τ a))⁻¹) • suppCoeffDef 2 τ ((2 : ℝ)⁻¹ • a) := by
    rw [det_eq_lem_278, det_eq_lem_278]
    funext c
    have e' := congrFun e c
    simp only [Arithmetic2.AbelianHeights.matrixMatrixDef_128, Pi.smul_apply, smul_eq_mul] at e' ⊢
    rw [matrix_linear_eq_lem_9638 h, matrix_linear_eq_lem_9638 h, e', sub_eq_add_neg, sub_eq_add_neg, matrix_linear_eq_lem_4958, matrix_linear_eq_lem_4958]
    field_simp [matrix_linear_ne_zero_lem_362]
  obtain ⟨l, hl⟩ := h.complex_analytic_exists_lem key
  refine ⟨l.1, l.2, ?_⟩
  have ha' : a' = a + (2 : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l := by
    have := congrArg (fun v : V (Fin g) => (2 : ℝ) • v) hl
    simpa only [smul_add, smul_inv_smul₀ (two_ne_zero' ℝ)] using this
  rw [ha', core_arithmetic_eq_of_matrix_lem_766]

end Arithmetic2.AbelianHeights.WittSubspaceNs1154
