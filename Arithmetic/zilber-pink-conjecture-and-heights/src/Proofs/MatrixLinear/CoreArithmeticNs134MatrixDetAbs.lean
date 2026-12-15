import Proofs.CoreArithmetic.CoreArithmeticNs134MatrixLinearNs2770

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace MatrixLinearNs2770

theorem matrix_det_abs_le_lem_10 (N : ℤ) : (CoreArithmeticNs1622.coreArithmeticDef_22 N).det = 1 := by
  simp [CoreArithmeticNs1622.coreArithmeticDef_22, Matrix.det_fin_two_of]

theorem inj_abs_le_lem_4 {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) : matrixMatrixDef_2 (CoreArithmeticNs1622.coreArithmeticDef_22 N) ≤ H := by
  unfold matrixMatrixDef_2
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [CoreArithmeticNs1622.coreArithmeticDef_22]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem matrix_linear_ne_of_inj_lem {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) :
    Pairwise fun v w => matrixMatrixDef_262 F (CoreArithmeticNs1622.coreArithmeticDef_22 (N v)) 0 0 * matrixMatrixDef_262 F (CoreArithmeticNs1622.coreArithmeticDef_22 (N w)) 0 1 ≠
      matrixMatrixDef_262 F (CoreArithmeticNs1622.coreArithmeticDef_22 (N v)) 0 1 * matrixMatrixDef_262 F (CoreArithmeticNs1622.coreArithmeticDef_22 (N w)) 0 0 := by
  intro v w hvw h
  simp [CoreArithmeticNs1622.coreArithmeticDef_22, matrixMatrixDef_262] at h
  exact hvw (hN h).symm

end MatrixLinearNs2770

open MatrixLinearNs2770 in
theorem matrix_linear_eq_lem_1638 : MatrixLinearNs2770 := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => matrixMatrixDef_262 A.F (CoreArithmeticNs1622.coreArithmeticDef_22 (N v))
                  det := fun v => by rw [← Int.cast_det, matrix_det_abs_le_lem_10, Int.cast_one]; exact one_ne_zero
                  IsMatrixLePred24 := matrix_linear_ne_of_inj_lem hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  submoduleZmodDef_2 := fun v => CoreArithmeticNs1622.coreArithmeticDef_22 (N v)
                  cast := fun _ => rfl
                  one := fun v => matrix_det_abs_le_lem_10 (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => inj_abs_le_lem_4 (hle v) hH }
           submoduleZmodDef_2 := fun _ => rfl
           convexMeasureDef_462 := fun _ => rfl
           range := fun _ => rfl
           convex_measure_eq_lem_4866 := rfl
           inj := hN
           le := hle }⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
