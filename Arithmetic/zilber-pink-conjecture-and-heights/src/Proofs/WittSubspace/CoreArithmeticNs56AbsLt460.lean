import Proofs.WittSubspace.CoreArithmeticNs56CombinatoricsGraphLe

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

variable {A : ConvexMeasureReductionNs} {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
private theorem abs_lt_lem_460 (x : ι → A.M.W) :
    arithmeticAction A.M.W (matrixMatrixDef_262 A.F (matrixDef_774 κ ι)) x = Sum.elim (0 : κ → A.M.W) x := by
  classical
  ext (k | i) <;> simp [matrix_sum_iff_lem_12, matrixDef_774]

private theorem matrix_abs_eq_lem_2 (K : A.M.Sub ι) : K.map (matrixMatrixDef_262 A.F (matrixDef_774 κ ι)) = (⊥ : A.M.Sub κ).convex_measure_eq_lem_4092 K :=
  CoreArithmeticNs170.Sub.submodule_iff_lem_212 fun y => by
    simp only [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.submodule_iff_lem_2, abs_lt_lem_460]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨e, h⟩
      refine ⟨_, h, funext fun j => ?_⟩
      rcases j with k | i
      · exact (congrFun e k).symm
      · rfl

omit [Fintype ι] [Fintype κ] in
private theorem matrix_eq_lem_2046 (q : ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 A.F (q • t) = (q : A.F) • matrixMatrixDef_262 A.F t := by
  ext
  simp

private theorem matrix_eq_lem_2510 [DecidableEq ι] :
    Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * matrixDef_774 κ ι = 1 := by
  ext i j
  simp [Matrix.mul_apply, matrixDef_774, Matrix.one_apply]

private theorem witt_subspace_eq_lem_3522 {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    K ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (q • matrixDef_774 κ ι)) (⊥ : A.M.Sub (κ ⊕ ι)) = ⊥ := by
  refine le_bot_iff.1 fun x hx => CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 ?_
  have h := CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 hx.2)
  rw [matrix_eq_lem_2046, convex_measure_eq_lem_5700, abs_lt_lem_460] at h
  funext i
  simpa [Int.cast_ne_zero.2 hq] using congrFun h (.inr i)

private theorem log_abs_eq_lem_36 (smul : WittSubspaceNs236) (split : IsMatrixPrimeEqZeroPred) {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    A.B.tau_2 (q • matrixDef_774 κ ι) K = ConvexMeasureNs826.matrixLinearDef_900 K * Real.log |(q : ℝ)| := by
  classical
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 (K.map (matrixMatrixDef_262 A.F (matrixDef_774 κ ι))) = ConvexMeasureNs826.matrixLinearDef_900 K := by
    rw [matrix_abs_eq_lem_2, ConvexMeasureNs826.convex_measure_eq_lem_204, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.matrixMatrixPrimeDef ℓ (q • matrixDef_774 κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * ConvexMeasureNs826.matrixLinearDef_900 K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K matrix_eq_lem_2510, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 _)), mul_assoc]
  rw [CoreArithmeticNs2482.tau_2, funext term, ((padic_val_has_sum_log_eq_lem q).mul_right (ConvexMeasureNs826.matrixLinearDef_900 K)).tsum_eq, mul_comm]

theorem witt_subspace_eq_lem_2690 (smul : WittSubspaceNs236) (split : IsMatrixPrimeEqZeroPred) (zero : CoreArithmeticNs3008) : IsLogAbsNeZeroPred2 := by
  intro A ι κ _ _ K q hK hq
  rw [combinatorics_graph_le_lem_16, witt_subspace_eq_lem_3522 hq, matrix_eq_lem_2046, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 (Int.cast_ne_zero.2 hq).isUnit,
    log_abs_eq_lem_36 smul split hq, matrix_abs_eq_lem_2, A.dg.convex_measure_eq_lem_4092 _ _ (CoreArithmeticNs170.ConvexMeasureNs104.bot κ) hK, (zero A).1,
    (zero A).1]
  ring

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
