import Proofs.CoreArithmetic.CoreArithmeticNs2226MatrixLinearNs1594

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs3968

theorem matrix_eq_lem_2630 (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    matrixMatrixDef_262 K (matrixDef_212 ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [matrixDef_212, Matrix.one_apply, eq_comm]

theorem log_abs_le_lem_126 (m : ℕ) : m * Real.log 2 ≤ coreArithmeticDef_2634 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [coreArithmeticDef_2634]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end CoreArithmeticNs3968

open CoreArithmeticNs3968 in
theorem core_arithmetic_eq_lem_12810 : CoreArithmeticNs3968 := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := CoreArithmeticFieldNs48.matrix_linear_prop_lem_2 (matrixMatrixDef_262 A.F t) Λ
  have hX : A.B.toConvexMeasureNs210.ConvexMeasureNs104 X :=
    CoreArithmeticNs170.ConvexMeasureNs104.inf (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 (CoreArithmeticNs170.ConvexMeasureNs104.top ι) hΛ) (CoreArithmeticNs170.ConvexMeasureNs104.comap _ (CoreArithmeticNs170.ConvexMeasureNs104.bot κ))
  have cut := A.dg.cut X hX
  have mvpoly_poly_coeff_eq_lem_106 : X.map (matrixMatrixDef_262 A.F (matrixDef_212 ι κ)) = Λ.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) := by
    rw [matrix_eq_lem_2630]; exact CoreArithmeticFieldNs48.core_arithmetic_eq_lem_18762 _ _
  have hbot : A.dg.deg (X.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (matrixDef_774 ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (CoreArithmeticNs170.ConvexMeasureNs104.comap _ hX)
  have h_eq_hyp_2368 : 0 ≤ A.B.tau_2 (matrixDef_212 ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have ideal_iff_lem_88 := log_abs_le_lem_126 (Fintype.card ι + Fintype.card κ)
  rw [mvpoly_poly_coeff_eq_lem_106, Fintype.card_sum] at cut
  push_cast at ideal_iff_lem_88 cut
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
