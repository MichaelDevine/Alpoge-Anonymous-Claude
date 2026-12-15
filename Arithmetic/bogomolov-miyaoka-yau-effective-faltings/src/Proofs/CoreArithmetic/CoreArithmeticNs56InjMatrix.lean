import Proofs.WittSubspace.CoreArithmeticNs56CombinatoricsGraphLe

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Matrix

namespace CoreArithmeticNs2506

theorem inj_prop_of_matrix_lem {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec := fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem core_arithmetic_eq_of_matrix_lem_178 {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • matrixMatrixDef_262 F s) * matrixMatrixDef_262 F g = 1 := by
  have hmul : matrixMatrixDef_262 F s * matrixMatrixDef_262 F g = (c : F) • 1 := by
    calc matrixMatrixDef_262 F s * matrixMatrixDef_262 F g = matrixMatrixDef_262 F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]

end CoreArithmeticNs2506

theorem core_arithmetic_eq_lem_8188 (zero : CoreArithmeticNs3008) : CoreArithmeticNs2506 := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have h_step_hyp_6472 := A.dg.IsAbsExistsPred156 g S hS (CoreArithmeticNs2506.inj_prop_of_matrix_lem hc hs)
  have diff_on_diff_exists_lem_8 := mul_le_mul_of_nonneg_left (CombinatoricsGraphNs838.log_le_of_matrix_lem_4 hq) (ConvexMeasureNs826.matrix_le_lem_220 S)
  rw [combinatorics_graph_le_lem_16, CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_10 (CoreArithmeticNs2506.core_arithmetic_eq_of_matrix_lem_178 hc hs), inf_bot_eq, (zero A).1]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
