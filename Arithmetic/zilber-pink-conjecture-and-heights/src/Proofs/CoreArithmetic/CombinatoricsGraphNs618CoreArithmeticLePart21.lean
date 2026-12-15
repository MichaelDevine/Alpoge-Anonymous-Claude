module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceNs622
public import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs3460
open PlacedTensorLiouville

theorem core_arithmetic_le_of_matrix_det_lem_2 {A : MatrixLinearNs110} {ι : Type} [Fintype ι] [DecidableEq ι] (ℓ : Nat.Primes)
    {t : Matrix ι ι ℤ} (ht : (matrixMatrixDef_262 ℚ t).det ≠ 0) {X Y : A.M.Sub ι} (hXY : X ≤ Y)
    (hX : MatrixLinearNs110.IsAbsExistsPred156 t X = X) (hY : MatrixLinearNs110.IsAbsExistsPred156 t Y = Y) : A.matrixMatrixPrimeDef ℓ t X ≤ A.matrixMatrixPrimeDef ℓ t Y := by
  have hu : IsUnit (matrixMatrixDef_262 ℚ t).det := isUnit_iff_ne_zero.mpr ht
  have h1 : matrixMatrixDef_262 ℚ t * (matrixMatrixDef_262 ℚ t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h2 : (matrixMatrixDef_262 ℚ t)⁻¹ * matrixMatrixDef_262 ℚ t = 1 := Matrix.nonsing_inv_mul _ hu
  have hX' : X.map (matrixMatrixDef_262 ℚ t) = X := hX
  have hY' : Y.map (matrixMatrixDef_262 ℚ t) = Y := hY
  have hc : X.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) = X := by
    have e : X.map (matrixMatrixDef_262 ℚ t) = X.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t)⁻¹ := CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 h1 h2 X
    calc X.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) = (X.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t)⁻¹).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) := by rw [← e, hX']
      _ = X.tensorLiouvilleDef_10 ((matrixMatrixDef_262 ℚ t)⁻¹ * matrixMatrixDef_262 ℚ t) := CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem _ _ _
      _ = X := by rw [h2, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
  have hb : A.IsPolynomialRingsExistsPred102 ℓ X = A.IsPolynomialRingsExistsPred102 ℓ Y ⊓ (A.IsPolynomialRingsExistsPred102 ℓ X).tensorLiouvilleDef_10 t := by
    have h := A.core_arithmetic_eq_of_matrix_prime_lem_12 ℓ t Y X
    rwa [hc, inf_eq_right.mpr hXY] at h
  have hm : (A.IsPolynomialRingsExistsPred102 ℓ X).map t = (A.IsPolynomialRingsExistsPred102 ℓ Y).map t ⊓ A.IsPolynomialRingsExistsPred102 ℓ X := by
    conv_lhs => rw [hb]
    exact CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14 _ _ _
  unfold MatrixLinearNs110.matrixMatrixPrimeDef
  rw [hX', hY', hm]
  calc (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ X) ((A.IsPolynomialRingsExistsPred102 ℓ Y).map t ⊓ A.IsPolynomialRingsExistsPred102 ℓ X)
      = (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ X) ((A.IsPolynomialRingsExistsPred102 ℓ Y).map t) :=
        MatrixLinearNs938.matrix_linear_le_lem_34 _ (by rw [inf_comm _ (A.IsPolynomialRingsExistsPred102 ℓ X), ← inf_assoc, inf_idem])
    _ ≤ (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ Y) ((A.IsPolynomialRingsExistsPred102 ℓ Y).map t) :=
        MatrixLinearNs938.convex_measure_le_lem_2076 _ ((A.IsPolynomialRingsExistsPred102 ℓ).mono hXY) _

end AnalyticZeroFree.Field.CoreArithmeticNs3460
