import Proofs.CoreArithmetic.AllDegreesFormPlanePart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

namespace CoreArithmeticNs3104

private theorem matrix_eq_lem_1142 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {ι κ ι' κ' : Type} [Fintype ι]
    [Fintype κ]
    [Fintype ι'] [Fintype κ'] (a : Matrix κ ι R) (a' : Matrix κ' ι' R) (X : M.Sub κ)
        (X' : M.Sub κ') :
    (X.tensorLiouvilleDef_10 a).convex_measure_eq_lem_4092 (X'.tensorLiouvilleDef_10 a') = CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromBlocks a 0 0 a') (X.convex_measure_eq_lem_4092 X') :=
  CoreArithmeticNs170.Sub.ext fun x => by
    simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_eq_lem_1444, matrix_eq_zero_lem_84, add_zero, zero_add]
    rfl

variable {A : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : CoreArithmeticNs2482 A F} (val_fld_4966 : FinrankStruct64 (ω := ω) B) (e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

def wittSubspaceDef_908 (S : B.M.Sub ι) : A.M.Sub (ι × Plane F) :=
  MatrixLinearNs110.IsAbsExistsPred156 (finrankMatrixDef ω e ι) (MatrixLinearNs110.matrix_linear_prop_lem_1388 (val_fld_4966.st.e ι S) (val_fld_4966.st.e ι S))

omit [Fintype κ] in
private theorem core_arithmetic_eq_lem_3140 :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (finrankMatrixDef ω e ι)) (⊥ : A.M.Sub (ι × Plane F)) = ⊥ := by
  classical
  exact CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_10 (by rw [← CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, matrix_abs_lt_lem_16, CombinatoricsGraphNs838.matrix_lt_lem_2])

omit [Fintype κ] in
private theorem core_arithmetic_eq_of_finrank_lem (Z : A.M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ (finrankMatrixDef ω e ι)) Z =
        CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (finrankMatrixDef_2 ω e ι)) Z := by
  classical
  exact CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (by rw [← CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, matrix_eq_lem_3010, CombinatoricsGraphNs838.matrix_lt_lem_2])
    (by rw [← CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, matrix_abs_lt_lem_16, CombinatoricsGraphNs838.matrix_lt_lem_2]) Z

private theorem matrix_eq_lem_1890 {n : Type} [Fintype n] (t : Matrix κ (ι × n) ℤ) (X : A.M.Sub (ι × n)) :
    MatrixLinearNs110.matrix_linear_prop_lem_1388 (MatrixLinearNs110.IsAbsExistsPred156 t X) (MatrixLinearNs110.IsAbsExistsPred156 t X) =
        MatrixLinearNs110.IsAbsExistsPred156 (Matrix.fromBlocks t 0 0 t) (MatrixLinearNs110.matrix_linear_prop_lem_1388 X X) := by
  dsimp only [MatrixLinearNs110.matrix_linear_prop_lem_1388, MatrixLinearNs110.IsAbsExistsPred156]
  rw [CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1402, CoreArithmeticNs170.Sub.matrix_eq_lem_878]

theorem core_arithmetic_eq_of_matrix_lem_550 (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    wittSubspaceDef_908 val_fld_4966 e (S.map (matrixLinearDef_18 t) : B.M.Sub κ) =
        MatrixLinearNs110.IsAbsExistsPred156 (finrankMatrixSumDef e t) (wittSubspaceDef_908 val_fld_4966 e S) := by
  unfold wittSubspaceDef_908
  rw [val_fld_4966.st.map, MatrixLinearRegularNs4.core_arithmetic_eq_of_finrank_matrix_lem ω val_fld_4966.b_eq, ← CombinatoricsGraphNs838.witt_subspace_eq_of_matrix_lem_54,
      ← matrix_eq_lem_138,
    CombinatoricsGraphNs838.witt_subspace_eq_of_matrix_lem_54]
  exact congrArg _ (matrix_eq_lem_1890 _ _)

theorem core_arithmetic_eq_of_matrix_lem_408 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    wittSubspaceDef_908 val_fld_4966 e (S.map (matrixMatrixDef_262 F t) : B.M.Sub κ) =
        MatrixLinearNs110.IsAbsExistsPred156 (matrixMatrixDef_176 (Plane F) t) (wittSubspaceDef_908 val_fld_4966 e S) := by
  have h : (matrixMatrixDef_262 F t : Matrix κ ι F) = matrixLinearDef_18 (matrixMatrixDef_262 (𝓞 F) t) := by ext; simp [matrixLinearDef_18, matrixMatrixDef_262]
  rw [h, core_arithmetic_eq_of_matrix_lem_550, matrix_inj_lt_lem_6]

theorem core_arithmetic_eq_lem_15482 (f : ι ≃ κ) (S : B.M.Sub ι) :
    wittSubspaceDef_908 val_fld_4966 e (S.map (matrixDef_274 F f) : B.M.Sub κ) =
      MatrixLinearNs110.combinatoricsGraphDef_24 (f.prodCongr (Equiv.refl (Plane F))) (wittSubspaceDef_908 val_fld_4966 e S) := by
  rw [← MatrixLinearRegularNs4.matrix_linear_eq_lem_12564, core_arithmetic_eq_of_matrix_lem_408, MatrixLinearRegularNs4.matrix_lt_lem_134, MatrixLinearNs110.IsAbsExistsPred156,
    MatrixLinearRegularNs4.matrix_linear_eq_lem_12564]

theorem core_arithmetic_eq_of_matrix_lem_134 (t : Matrix κ ι ℤ) (S : B.M.Sub κ) :
    wittSubspaceDef_908 val_fld_4966 e (S.tensorLiouvilleDef_10 (matrixMatrixDef_262 F t) : B.M.Sub ι) =
      CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixMatrixDef_176 (Plane F) t)) (wittSubspaceDef_908 val_fld_4966 e S) := by
  classical
  have hV := matrix_eq_lem_138 ω e (matrixMatrixDef_262 (𝓞 F) t)
  rw [finrank_matrix_lt_lem_2, matrix_inj_lt_lem_6] at hV
  have hN : Matrix.fromBlocks (matrixMatrixDef_176 (Fin (finrank ℚ F)) t) 0 0 (matrixMatrixDef_176 (Fin (finrank ℚ F)) t) *
      finrankMatrixDef_2 ω e ι = finrankMatrixDef_2 ω e κ * matrixMatrixDef_176 (Plane F) t := by
    calc _ = finrankMatrixDef_2 ω e κ * (finrankMatrixDef ω e κ * Matrix.fromBlocks
          (matrixMatrixDef_176 (Fin (finrank ℚ F)) t) 0 0
            (matrixMatrixDef_176 (Fin (finrank ℚ F)) t)) * finrankMatrixDef_2 ω e ι := by
          rw [← Matrix.mul_assoc, matrix_abs_lt_lem_16, Matrix.one_mul]
      _ = finrankMatrixDef_2 ω e κ * matrixMatrixDef_176 (Plane F) t := by
          rw [hV, Matrix.mul_assoc, Matrix.mul_assoc, matrix_eq_lem_3010,
              Matrix.mul_one]
  unfold wittSubspaceDef_908
  dsimp only [MatrixLinearNs110.matrix_linear_prop_lem_1388, MatrixLinearNs110.IsAbsExistsPred156]
  rw [val_fld_4966.st.comap, MatrixLinearRegularNs4.core_arithmetic_eq_of_matrix_lem_664, matrix_eq_lem_1142, ← CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1402,
      core_arithmetic_eq_of_finrank_lem,
    core_arithmetic_eq_of_finrank_lem, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, ← CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, ← CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, hN]

theorem core_arithmetic_eq_of_matrix_lem_626 (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) :
    wittSubspaceDef_908 val_fld_4966 e (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 t) (⊥ : B.M.Sub κ)) =
      MatrixLinearNs110.card_eq_lem_12 (finrankMatrixSumDef e t) (wittSubspaceDef_908 val_fld_4966 e S) := by
  have hX : val_fld_4966.st.e ι (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixLinearDef_18 t) (⊥ : B.M.Sub κ)) =
      MatrixLinearNs110.card_eq_lem_12 (lin_indep_eq_lem ω t) (val_fld_4966.st.e ι S) := by
    rw [map_inf, val_fld_4966.st.comap, map_bot, MatrixLinearRegularNs4.core_arithmetic_eq_of_finrank_matrix_lem ω val_fld_4966.b_eq]
    rfl
  have IsConvexMeasureExistsPred82 : MatrixLinearNs110.matrix_linear_prop_lem_1388 (MatrixLinearNs110.card_eq_lem_12 (lin_indep_eq_lem ω t) (val_fld_4966.st.e ι S))
      (MatrixLinearNs110.card_eq_lem_12 (lin_indep_eq_lem ω t) (val_fld_4966.st.e ι S)) =
      MatrixLinearNs110.card_eq_lem_12 (finrankMatrixDef ω e κ * Matrix.fromBlocks (lin_indep_eq_lem ω t) 0 0 (lin_indep_eq_lem ω t))
        (MatrixLinearNs110.matrix_linear_prop_lem_1388 (val_fld_4966.st.e ι S) (val_fld_4966.st.e ι S)) := by
    dsimp only [MatrixLinearNs110.matrix_linear_prop_lem_1388, MatrixLinearNs110.card_eq_lem_12]
    rw [CombinatoricsGraphNs838.core_arithmetic_eq_of_matrix_lem, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, core_arithmetic_eq_lem_3140,
      CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_1402, CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_828]
  unfold wittSubspaceDef_908
  rw [hX, IsConvexMeasureExistsPred82, matrix_eq_lem_138, CombinatoricsGraphNs838.matrix_linear_eq_of_matrix_lem_384]

theorem finrank_eq_lem_146 (S : B.M.Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 (wittSubspaceDef_908 val_fld_4966 e S) =
    2 * (finrank ℚ F : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S := by
  have h := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_262 ℚ (finrankMatrixDef ω e ι)) (MatrixLinearNs110.matrix_linear_prop_lem_1388 (val_fld_4966.st.e ι S) (val_fld_4966.st.e ι S))
  rw [core_arithmetic_eq_lem_3140, inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero, ConvexMeasureNs826.convex_measure_eq_lem_204, val_fld_4966.st.matrixLinearDef_900,
    Fintype.card_fin] at h
  rw [wittSubspaceDef_908, MatrixLinearNs110.IsAbsExistsPred156, ← h]
  ring

theorem core_arithmetic_eq_lem_10778 {S : B.M.Sub ι} (hS : B.ConvexMeasureNs104 S) : A.ConvexMeasureNs104 (wittSubspaceDef_908 val_fld_4966 e S) :=
  MatrixLinearNs110.matrix_eq_lem_2464 _ (MatrixLinearNs110.convex_measure_eq_lem_7706 (val_fld_4966.word ι S hS) (val_fld_4966.word ι S hS))

end CoreArithmeticNs3104

end Arithmetic2.AllDegreesForm
