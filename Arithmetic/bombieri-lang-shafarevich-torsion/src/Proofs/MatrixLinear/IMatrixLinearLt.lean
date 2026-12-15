import Mathlib
import Proofs.MatrixLinear.IMatrixLinear730

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.I

open scoped MatrixGroups

namespace MatrixLinearNs1636

theorem matrix_linear_lt_lem_426 : matrix_linear_le_of_matrix_lem_2 ![1, 0, 0] ![0, 0, 1] = (2 : ℚ) • ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_lt_lem_372 : matrix_linear_le_of_matrix_lem_2 ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_eq_lem_12756 (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (h_step_hyp_47926 : ∀ p r, θ (matrix_linear_le_of_matrix_lem_2 p r) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • cont_measurable_norm_eq_lem a c) (h2 : θ ![0, 0, 1] = mu • cont_measurable_norm_eq_lem a' c') :
    lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
      θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • matrixDef_328 a c a' c' := by
  have IsConvexMeasureExistsPred82 : θ ![0, 1, 0] = (lam * mu * (c * a' - a * c')) • matrixDef_328 a c a' c' := by
    have h_eq_hyp_4454 : (2 : ℚ) • θ ![0, 1, 0] = matrix_linear_le_of_matrix_lem_2 (lam • cont_measurable_norm_eq_lem a c) (mu • cont_measurable_norm_eq_lem a' c') := by
      rw [← map_smul, ← matrix_linear_lt_lem_426, h_step_hyp_47926, h1, h2]
    have e : θ ![0, 1, 0] = (1 / 2 : ℚ) • ((2 : ℚ) • θ ![0, 1, 0]) := by
      rw [smul_smul]; norm_num
    rw [e, h_eq_hyp_4454]
    ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2, cont_measurable_norm_eq_lem, matrixDef_328] <;> ring
  have h3 : θ ![1, 0, 0] = matrix_linear_le_of_matrix_lem_2 (θ ![1, 0, 0]) (θ ![0, 1, 0]) := by rw [← h_step_hyp_47926, matrix_linear_lt_lem_372]
  rw [IsConvexMeasureExistsPred82, h1] at h3
  have coeff_ne_zero_of_val_lem : θ ![1, 0, 0] ≠ 0 := by
    intro h
    have h' := θ.injective (h.trans (map_zero θ).symm)
    have := congrFun h' 0
    simp at this
  rw [h1] at coeff_ne_zero_of_val_lem
  have c0 := congrFun h3 0
  have c2 := congrFun h3 2
  simp only [matrix_linear_le_of_matrix_lem_2, cont_measurable_norm_eq_lem, matrixDef_328, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at c0 c2
  have hac : a ≠ 0 ∨ c ≠ 0 := by
    by_contra hh
    rw [not_or, not_not, not_not] at hh
    apply coeff_ne_zero_of_val_lem
    rw [hh.1, hh.2]
    ext j; fin_cases j <;> simp [cont_measurable_norm_eq_lem]
  have hW : lam * mu * (c * a' - a * c') ^ 2 = 1 := by
    rcases hac with ha | hc
    · have e : lam * a ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c0
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 ha)) e
      · linarith
    · have e : lam * c ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c2
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 hc)) e
      · linarith
  refine ⟨hW, ?_⟩
  rw [IsConvexMeasureExistsPred82]
  have h_prod_ne_zero_hyp_6 : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  congr 1
  field_simp
  linear_combination hW

end MatrixLinearNs1636

theorem matrix_eq_lem_2406 : IsMatrixLinearLtPred64 := by
  intro θ lam mu a c a' c' h_step_hyp_47926 hl _ h1 h2
  exact MatrixLinearNs1636.matrix_linear_eq_lem_12756 θ lam mu a c a' c' h_step_hyp_47926 hl h1 h2

end PolynomialRingsNs360.I

namespace PolynomialRingsNs360.I

open scoped MatrixGroups

namespace MatrixLinearNs1636

theorem matrix_linear_lt_lem_262 : (Pi.single 0 1 : Fin 3 → ℚ) = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp
theorem matrix_linear_lt_lem_40 : (Pi.single 1 1 : Fin 3 → ℚ) = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp
theorem matrix_linear_lt_lem_294 : (Pi.single 2 1 : Fin 3 → ℚ) = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

theorem matrix_linear_eq_lem_240 (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (h_step_hyp_47926 : ∀ p r, θ (matrix_linear_le_of_matrix_lem_2 p r) = matrix_linear_le_of_matrix_lem_2 (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • cont_measurable_norm_eq_lem a c) (h2 : θ ![0, 0, 1] = mu • cont_measurable_norm_eq_lem a' c') (z w : ℂ) :
    ArtinGaloisNs2456 θ z w =
      (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
        z * ((a : ℂ) - (c : ℂ) * w)) ^ 2 := by
  obtain ⟨hW, IsConvexMeasureExistsPred82⟩ := matrix_linear_eq_lem_12756 θ lam mu a c a' c' h_step_hyp_47926 hl h1 h2
  have h_prod_ne_zero_hyp_6 : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  have h_eq_hyp_9392 : mu = 1 / (lam * (c * a' - a * c') ^ 2) := by
    field_simp; linear_combination hW
  have h_cont_hyp_88 : ((c * a' - a * c' : ℚ) : ℂ) ≠ 0 := by exact_mod_cast h_prod_ne_zero_hyp_6
  have hlc : ((lam : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [ArtinGaloisNs2456, matrixLinearDef_212, sumDef_468, Fin.sum_univ_three, matrix_linear_lt_lem_262, matrix_linear_lt_lem_40, matrix_linear_lt_lem_294, h1, h2, IsConvexMeasureExistsPred82, h_eq_hyp_9392]
  simp only [cont_measurable_norm_eq_lem, matrixDef_328, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast at h_cont_hyp_88 hlc ⊢
  field_simp
  ring

theorem matrix_linear_eq_lem_2732 (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) :
    matrix_linear_le_of_matrix_lem_2 (push g p) (push g r) =
      ((g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ)) • push g (matrix_linear_le_of_matrix_lem_2 p r) := by
  ext j; fin_cases j <;> simp [matrix_linear_le_of_matrix_lem_2, push] <;> ring

theorem matrix_linear_eq_lem_6314 (g : SL(2, ℤ)) : (g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℚ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem matrix_lt_lem_58 (g h : SL(2, ℤ)) (p : Fin 3 → ℚ) : push (g * h) p = push g (push h p) := by
  ext j; fin_cases j <;> simp [push, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem matrix_linear_lt_lem_190 (p : Fin 3 → ℚ) : push 1 p = p := by
  ext j; fin_cases j <;> simp [push]

theorem matrix_linear_eq_lem_8338 {n : ℕ} (γ' γ : Fin n → SL(2, ℤ)) (P : ArtinGaloisNs1844 n) (S0 : Finset (Fin n)) (k : S0) :
    push (γ' k) (matrixLinearDef_296 γ P S0 k) = matrixLinearDef_296 (γ' * γ) P S0 k := by
  ext j; fin_cases j <;> simp [push, matrixLinearDef_296, cont_measurable_norm_eq_lem, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end MatrixLinearNs1636

theorem matrix_linear_eq_lem_10704 : IsMatrixLinearLtPred10 := by
  intro θ lam mu a c a' c' h_step_hyp_47926 hl _ h1 h2 z w
  exact MatrixLinearNs1636.matrix_linear_eq_lem_240 θ lam mu a c a' c' h_step_hyp_47926 hl h1 h2 z w

theorem matrix_linear_eq_lem_12870 : IsMatrixLinearEqPred1024 := by
  refine ⟨fun g p r => ?_, MatrixLinearNs1636.matrix_lt_lem_58, MatrixLinearNs1636.matrix_linear_lt_lem_190,
    fun n γ' γ P S0 k => MatrixLinearNs1636.matrix_linear_eq_lem_8338 γ' γ P S0 k⟩
  rw [MatrixLinearNs1636.matrix_linear_eq_lem_2732, MatrixLinearNs1636.matrix_linear_eq_lem_6314, one_smul]

end PolynomialRingsNs360.I
