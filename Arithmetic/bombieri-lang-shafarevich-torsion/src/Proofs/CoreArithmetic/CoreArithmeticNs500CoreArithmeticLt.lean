import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs2522IdealCardAbs

namespace CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs500

open CoreArithmeticNs1168.K

variable {g M N c : ℕ}

def IsCoreArithmeticLtPred70 (c₀ : 0 < c) (h : c * M = N) (b : MatrixLinearNs1568 (Fin g) M) : MatrixLinearNs1568 (Fin g) N :=
  (fun i => ⟨c * b.1 i, h ▸ Nat.mul_lt_mul_of_pos_left (b.1 i).2 c₀⟩,
    fun i => ⟨c * b.2 i, h ▸ Nat.mul_lt_mul_of_pos_left (b.2 i).2 c₀⟩)

theorem core_arithmetic_ne_zero_lem_154 (c₀ : 0 < c) (h : c * M = N) (b : MatrixLinearNs1568 (Fin g) M) : IsConvexMeasureExistsPred2 (IsCoreArithmeticLtPred70 c₀ h b) = IsConvexMeasureExistsPred2 b := by
  subst h
  have c₁ : (c : ℝ) ≠ 0 := by exact_mod_cast c₀.ne'
  ext i <;> simp only [IsConvexMeasureExistsPred2, IsCoreArithmeticLtPred70, Nat.cast_mul] <;> rw [mul_div_mul_left _ _ c₁]

theorem core_arithmetic_eq_of_matrix_lem_804 (c₀ : 0 < c) (h : c * M = N) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : MatrixLinearNs1568 (Fin g) M)
    (x : V (Fin g)) : matrixDef_834 M Ω b ((c : ℝ) • x) = matrixDef_834 N Ω (IsCoreArithmeticLtPred70 c₀ h b) x := by
  have e : (M : ℝ) • (c : ℝ) • x = (N : ℝ) • x := by rw [smul_smul, ← h]; push_cast; ring_nf
  simp only [matrixDef_834, core_arithmetic_nonempty_lem, matrixDef_10, Matrix.of_apply, core_arithmetic_ne_zero_lem_154, e]

theorem core_arithmetic_eq_of_matrix_lem_122 (c₀ : 0 < c) (h : c * 8 = N) {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : Ω.IsSymm)
    (b : MatrixLinearNs1568 (Fin g) 8) : matrixMatrixDef_44 8 Ω b = core_arithmetic_nonempty_lem N Ω 0 (IsCoreArithmeticLtPred70 c₀ h b) := by
  simp [matrixMatrixDef_44, core_arithmetic_nonempty_lem, matrixDef_10, core_arithmetic_ne_zero_lem_154, sym, matrix_linear_eq_lem_10374 h_step_hyp_61992, PolynomialRingsNs1402.torus_fourier_ne_zero_lem]

end CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs500
