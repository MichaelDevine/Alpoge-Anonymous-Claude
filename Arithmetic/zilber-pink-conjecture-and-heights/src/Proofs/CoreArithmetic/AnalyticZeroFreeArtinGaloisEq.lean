module

public import Proofs.CoreArithmetic.AnalyticZeroFreeArtinGalois416
public import Proofs.CoreArithmetic.AnalyticZeroFreeFrameCoreArithmeticIff

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370

theorem artin_galois_eq_of_galois_lem_6 {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (v : Fin k) (a : ℤ) (e : ℕ) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_328 (E.g v 0 0) (E.g v 0 1) e) (artinGaloisDef_416 E v (a + 1) (e + 1)) = artinGaloisDef_416 E v a e := by
  have hg := E.det v
  have hu : E.g v * (E.g v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg)
  have h_step_hyp_49946 : E.g v 0 0 * (E.g v)⁻¹ 0 0 + E.g v 0 1 * (E.g v)⁻¹ 1 0 = 1 := by
    have := congrFun (congrFun hu 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have matrix_linear_le_lem_662 : E.g v 0 0 * (E.g v)⁻¹ 0 1 + E.g v 0 1 * (E.g v)⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hu 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  show CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 _ (CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_736 (E.g v) (e + 1)) (IsCoreArithmeticIffPred90 (E.z v) (a + 1) (e + 1))) =
    CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_736 (E.g v) e) (IsCoreArithmeticIffPred90 (E.z v) a e)
  rw [core_arithmetic_eq_of_matrix_det_lem_44 hg, h_step_hyp_49946, matrix_linear_le_lem_662, core_arithmetic_eq_lem_2942]

theorem core_arithmetic_eq_lem_12148 {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (v : Fin k) (a : ℤ) (e : ℕ) {α β : ℚ}
    (h : α * E.g v 0 1 ≠ β * E.g v 0 0) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_328 α β e) (artinGaloisDef_416 E v a (e + 1)) = artinGaloisDef_416 E v a e := by
  have hg := E.det v
  have hb : α * (E.g v)⁻¹ 0 1 + β * (E.g v)⁻¹ 1 1 ≠ 0 := by
    have e1 : (E.g v)⁻¹ 0 1 = (E.g v).det⁻¹ * -E.g v 0 1 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    have e2 : (E.g v)⁻¹ 1 1 = (E.g v).det⁻¹ * E.g v 0 0 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    rw [e1, e2]
    have matrix_linear_eq_lem_9940 : α * ((E.g v).det⁻¹ * -E.g v 0 1) + β * ((E.g v).det⁻¹ * E.g v 0 0) =
        (E.g v).det⁻¹ * (β * E.g v 0 0 - α * E.g v 0 1) := by ring
    rw [matrix_linear_eq_lem_9940]
    exact mul_ne_zero (inv_ne_zero hg) (sub_ne_zero.mpr (Ne.symm h))
  show CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 _ (CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_736 (E.g v) (e + 1)) (IsCoreArithmeticIffPred90 (E.z v) a (e + 1))) =
    CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_736 (E.g v) e) (IsCoreArithmeticIffPred90 (E.z v) a e)
  rw [core_arithmetic_eq_of_matrix_det_lem_44 hg, core_arithmetic_eq_lem_21684 _ _ _ _ hb]

theorem artin_galois_le_of_galois_lem_4 {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (v : Fin k) (a : ℤ) (e : ℕ) (α β : ℚ) :
    CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_328 α β e) (artinGaloisDef_416 E v a e) ≤ artinGaloisDef_416 E v a (e + 1) := by
  have hg := E.det v
  rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18]
  show CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_736 (E.g v) e) (IsCoreArithmeticIffPred90 (E.z v) a e) ≤
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 _ (CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_736 (E.g v) (e + 1)) (IsCoreArithmeticIffPred90 (E.z v) a (e + 1)))
  rw [core_arithmetic_eq_of_matrix_det_lem_44 hg]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (core_arithmetic_le_lem_6420 _ _ _ _ _)

end AnalyticZeroFree
