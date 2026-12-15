module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart48

@[expose] public section

noncomputable section
namespace Corollaries.Curves

namespace MatrixLinearNs2888

variable {R : Type} [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R)

def matrixLinearDef_1324 : R →+* DualNumber R where
  toFun r := TrivSqZeroExt.inl r + TrivSqZeroExt.inr (D r)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext <;> simp

end MatrixLinearNs2888

theorem matrix_linear_eq_lem_9556 : MatrixLinearNs2888 := by
  intro R _ _ D ι _ _ Y Z h
  set incl := algebraMap R (DualNumber R)
  have IsConvexMeasureExistsPred82 : (MatrixLinearNs2888.matrixLinearDef_1324 D).mapMatrix Z =
      (1 + (DualNumber.eps : DualNumber R) • Y.map incl) * Z.map incl := by
    rw [add_mul, one_mul, Matrix.smul_mul, ← Matrix.map_mul, ← h]
    ext i j <;> simp [incl, TrivSqZeroExt.algebraMap_eq_inl, MatrixLinearNs2888.matrixLinearDef_1324]
  have mvpoly_poly_coeff_eq_lem_106 := (MatrixLinearNs2888.matrixLinearDef_1324 D).map_det Z
  have diff_det_eq_of_matrix_lem_6 : (Z.map incl).det = incl Z.det := (incl.map_det Z).symm
  have htrace : (Y.map incl).trace = incl Y.trace := (AddMonoidHom.map_trace incl.toAddMonoidHom Y).symm
  rw [IsConvexMeasureExistsPred82, Matrix.det_mul, Matrix.det_one_add_smul, pow_two, DualNumber.eps_mul_eps, mul_zero, add_zero,
    diff_det_eq_of_matrix_lem_6, htrace] at mvpoly_poly_coeff_eq_lem_106
  have hsnd := congrArg TrivSqZeroExt.snd mvpoly_poly_coeff_eq_lem_106
  simp [incl, TrivSqZeroExt.algebraMap_eq_inl, MatrixLinearNs2888.matrixLinearDef_1324] at hsnd
  exact hsnd

end Corollaries.Curves
