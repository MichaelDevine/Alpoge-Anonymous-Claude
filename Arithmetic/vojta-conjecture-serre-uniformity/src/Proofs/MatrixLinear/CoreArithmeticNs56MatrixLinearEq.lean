import Proofs.WittSubspace.CoreArithmeticNs56CombinatoricsGraphLe

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace MatrixLinearNs2576

theorem matrix_linear_eq_lem_3966 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : arithmeticAction W (matrixMatrixDef_262 R (matrixDef_212 ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [matrix_sum_iff_lem_12, matrixMatrixDef_262, matrixDef_212]

theorem matrix_linear_eq_lem_12358 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype κ]
    (x : κ → W) : arithmeticAction W (matrixMatrixDef_262 R (matrixDef_774 ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [matrix_sum_iff_lem_12, matrixMatrixDef_262, matrixDef_774]

theorem matrix_linear_eq_lem_9290 (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (matrixDef_212 ι κ)) (⊥ : A.M.Sub ι) =
      CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 (⊥ : A.M.Sub ι) (X.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (matrixDef_774 ι κ))) := by
  ext x
  simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_eq_lem_10,
    Submodule.mem_bot, matrix_linear_eq_lem_3966, matrix_linear_eq_lem_12358]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x := fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩

end MatrixLinearNs2576

open MatrixLinearNs2576 in
theorem matrix_linear_eq_lem_9620 : ∀ (_ : CoreArithmeticNs3008), MatrixLinearNs2576 := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have det_exists_lem_30 := A.dg.convex_measure_eq_lem_4092 (⊥ : A.M.Sub ι) (X.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (matrixDef_774 ι κ))) (CoreArithmeticNs170.ConvexMeasureNs104.bot ι) (CoreArithmeticNs170.ConvexMeasureNs104.comap _ hX)
  rw [(zero A).1] at det_exists_lem_30
  rw [combinatorics_graph_le_lem_16, matrix_linear_eq_lem_9290, det_exists_lem_30]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
