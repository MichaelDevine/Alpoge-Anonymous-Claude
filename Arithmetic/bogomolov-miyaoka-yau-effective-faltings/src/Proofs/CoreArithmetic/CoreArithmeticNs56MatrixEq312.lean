import Proofs.WittSubspace.CoreArithmeticNs56CombinatoricsGraphLe

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs3654
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem matrix_eq_lem_312 (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    matrixMatrixDef_262 R (s * t) = matrixMatrixDef_262 R s * matrixMatrixDef_262 R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem matrix_linear_eq_lem_388 (A : ConvexMeasureReductionNs) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ)).map (matrixMatrixDef_262 A.F t) =
      S.map (matrixMatrixDef_262 A.F t) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F s) ⊥ := by
  rw [matrix_eq_lem_312, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14]

end CoreArithmeticNs3654

open CoreArithmeticNs3654 in
theorem core_arithmetic_eq_lem_18278 (IsPolynomialRingsExistsPred102 : CoreArithmeticNs3466) : CoreArithmeticNs3654 := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (IsPolynomialRingsExistsPred102 A ℓ t S).2.2.2
  have hK : A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 A.F t)) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 s ⊥ ⊓ (A.B.IsPolynomialRingsExistsPred102 ℓ S).map t =
      (A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (s * t) ⊥).map t := by
    rw [← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.matrixMatrixPrimeDef ℓ (s * t) S = A.B.matrixMatrixPrimeDef ℓ s (S.map (matrixMatrixDef_262 A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 A.F t))).map s) (((A.B.IsPolynomialRingsExistsPred102 ℓ S).map t).map s) := by
    rw [CoreArithmeticNs2482.matrixMatrixPrimeDef, matrix_eq_lem_312, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    exact (A.B.pl ℓ).T.rel_add (CoreArithmeticNs170.Sub.matrix_le_lem_6 s hXY) (IsPolynomialRingsExistsPred102 A ℓ s (S.map (matrixMatrixDef_262 A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.core_arithmetic_eq_of_matrix_lem_782 s hXY
  rw [← (A.B.pl ℓ).T.prop_fld_2318 (_ ⊓ _), hK] at h₂
  have h₃ : A.B.matrixMatrixPrimeDef ℓ t (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 A.F t)) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 s ⊥)
        ((A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (s * t) ⊥).map t) := by
    rw [CoreArithmeticNs2482.matrixMatrixPrimeDef, matrix_linear_eq_lem_388, (IsPolynomialRingsExistsPred102 A ℓ s (S.map (matrixMatrixDef_262 A.F t))).2.2.1, (IsPolynomialRingsExistsPred102 A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
