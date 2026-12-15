import Proofs.ComplexAnalytic.CMatrixAbsExists
import Proofs.MatrixLinear.MNormLePred22

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.C.PolynomialRingsNs300
open MatrixLinearNs2372 Matrix Complex MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs630 CoreArithmeticNs1418 CoreArithmeticNs1418.P CoreArithmeticNs1418.P.M
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080)

theorem nz (sum_eq_lem_1098 : IsAbsSumLePred38) : PolynomialRingsNs300 := by
  intro g M hM v core_arithmetic_eq_lem_15176 z α hα hz h
  have hΛ : absDef_436 2 (g + 8) ≤ M / 2 := by
    have : 2 * absDef_436 2 (g + 8) ≤ M := (Nat.mul_le_pow (a := 2) (by norm_num) _).trans hM.1
    omega
  have h2 : (2 : ℝ) ≤ (M / 2 : ℕ) := by exact_mod_cast le_trans (by omega) ((core_arithmetic_le_lem_5336 2 (g + 8)).trans hΛ)
  obtain ⟨b, rfl⟩ : ∃ b : Fin g → ℝ, z = sym v *ᵥ IsNormLePred22 α + IsNormLePred22 b :=
    ⟨fun j => (z j).re - ((sym v).map re *ᵥ α) j, funext fun j => Complex.ext (by simp [mulVec, dotProduct])
      (by simpa [mulVec, dotProduct] using congrFun hz j)⟩
  have k := (sum_eq_lem_1098 g (M / 2) α b [] hΛ hα (by simp) v core_arithmetic_eq_lem_15176).2.1
  have t : ∀ F, CoreArithmeticNs1748 M 0 0 F v = matrix_linear_le_lem_2338 (M / 2) 0 0 F v := fun F => by
    unfold CoreArithmeticNs1748; congr <;> funext j <;> simp
  have e : matrix_linear_le_lem_2338 (M / 2) α b (fun _ => 1) v = ex (IsNormLePred22 α ⬝ᵥ sym v *ᵥ IsNormLePred22 α / 2 + IsNormLePred22 α ⬝ᵥ IsNormLePred22 b) *
      CoreArithmeticNs1748 M 0 0 (complexAnalyticDef_58 ((2 * Real.pi * I) • (sym v *ᵥ IsNormLePred22 α + IsNormLePred22 b))) v := by
    rw [t, sum_eq_lem_1492, sum_eq_lem_1492, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have c0 : IsNormLePred22 (0 : Fin g → ℝ) = 0 := funext fun _ => ofReal_zero
    rw [show IsNormLePred22 (sumDef_606 (M / 2) α n) = IsNormLePred22 α + IsNormLePred22 (sumDef_606 (M / 2) 0 n) from funext fun j => by simp [IsNormLePred22, sumDef_606], c0]
    generalize IsNormLePred22 (sumDef_606 (M / 2) 0 n) = w
    simp only [complexAnalyticDef_58, ex, norm_le_lem_1066, one_mul, ← exp_add, dotProduct_zero, dotProduct_smul, smul_eq_mul, add_dotProduct,
      dotProduct_add, mulVec_add, matrix_linear_eq_of_matrix_lem_204 (abs_eq_lem_972 v) (IsNormLePred22 α) w]
    congr 1; ring
  simp only [List.map_nil, List.prod_nil, if_true, e, h, mul_zero, zero_div, zero_sub, norm_neg, norm_one] at k
  rw [le_div_iff₀ (by linarith)] at k
  linarith

end ArtinGaloisNs298.C.PolynomialRingsNs300
