import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.PolynomialRings.CoreArithmeticNs3954MatrixExists224
import Proofs.ArtinGalois.ProjectiveVarietiesSuppCoeffEq
set_option autoImplicit false

namespace ProjectiveVarieties.D
attribute [local irreducible] IsMatrixSumEqPred sumDef_518 matrixSumMatrixDef_20 in
theorem core_arithmetic_eq_lem_7028 : CoreArithmeticStruct316 → IsMvpolyPolyEqZeroPred36 → IsMvpolyPolyMatrixIffPred12 := by
  intro o mvpoly_poly_det_exists_lem_2 s N c d
  obtain ⟨t, ψ, k⟩ := ArtinGaloisNs1378.elim o.matrixSumMatrixDef_20 o.val_fld_3862 s N c d
  obtain ⟨a, e, h⟩ := CoreArithmeticNs3954.IsAbsEqPred26 o.matrixSumMatrixDef_20 o.mvpoly_poly_log_height_le_lem_8 o.smooth o.move o.val_fld_6596 s N c d
  refine ⟨t, ψ, a, ⟨⟨e, fun K _ _ y => (h K y).1⟩, mvpoly_poly_det_exists_lem_2 N 1, fun K _ _ O y w g γ m => ?_⟩, fun K _ _ y => ⟨fun O => (k K O y).symm, fun γ => ((h K y).2 γ).1⟩⟩
  obtain ⟨u, hu⟩ := CoreArithmeticNs3954.matrix_exists_lem_224 O w m.1
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := CoreArithmeticNs3954.matrix_exists_lem_224 O w m.2
  exact (k K O _).1 (((h K y).2 _).2 O u v hu core_arithmetic_eq_lem_15176 ((k K O y).2 g))
end ProjectiveVarieties.D
