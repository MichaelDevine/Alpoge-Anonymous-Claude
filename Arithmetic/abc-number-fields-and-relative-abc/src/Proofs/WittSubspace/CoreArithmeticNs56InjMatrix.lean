import Proofs.WittSubspace.CoreArithmeticNs56CombinatoricsGraphLePart2

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Matrix

namespace CoreArithmeticNs2506

theorem inj_prop_of_matrix_lem {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec :=
        fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this

theorem core_arithmetic_eq_of_matrix_lem_178 {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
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

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace MatrixLinearNs2576

theorem matrix_linear_eq_lem_3966 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : arithmeticAction W (matrixMatrixDef_262 R (matrixDef_212 ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [matrix_sum_iff_lem_12, matrixMatrixDef_262, matrixDef_212]

theorem matrix_linear_eq_lem_12358 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype κ]
    (x : κ → W) : arithmeticAction W (matrixMatrixDef_262 R (matrixDef_774 ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [matrix_sum_iff_lem_12, matrixMatrixDef_262, matrixDef_774]

theorem matrix_linear_eq_lem_9290 (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (matrixDef_212 ι κ)) (⊥ : A.M.Sub ι) =
      CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 (⊥ : A.M.Sub ι) (X.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (matrixDef_774 ι κ))) := by
  ext x
  simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, CoreArithmeticNs170.Sub.matrix_eq_lem_10,
    Submodule.mem_bot, matrix_linear_eq_lem_3966, matrix_linear_eq_lem_12358]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x :=
      fun h => by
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
  have det_exists_lem_30 := A.dg.convex_measure_eq_lem_4092 (⊥ : A.M.Sub ι) (X.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (matrixDef_774 ι κ))) (CoreArithmeticNs170.ConvexMeasureNs104.bot ι)
      (CoreArithmeticNs170.ConvexMeasureNs104.comap _ hX)
  rw [(zero A).1] at det_exists_lem_30
  rw [combinatorics_graph_le_lem_16, matrix_linear_eq_lem_9290, det_exists_lem_30]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56

end

end

section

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

private theorem matrix_abs_eq_lem_2 (K : A.M.Sub ι) : K.map (matrixMatrixDef_262 A.F (matrixDef_774 κ ι)) =
    (⊥ : A.M.Sub κ).convex_measure_eq_lem_4092 K :=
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
private theorem matrix_eq_lem_2046 (q : ℤ) (t : Matrix κ ι ℤ) : matrixMatrixDef_262 A.F (q • t) =
    (q : A.F) • matrixMatrixDef_262 A.F t := by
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

private theorem log_abs_eq_lem_36 (smul : WittSubspaceNs236) (split : IsMatrixPrimeEqZeroPred) {q : ℤ} (hq : q ≠ 0)
    (K : A.M.Sub ι) :
    A.B.tau_2 (q • matrixDef_774 κ ι) K = ConvexMeasureNs826.matrixLinearDef_900 K * Real.log |(q : ℝ)| := by
  classical
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 (K.map (matrixMatrixDef_262 A.F (matrixDef_774 κ ι))) = ConvexMeasureNs826.matrixLinearDef_900 K := by
    rw [matrix_abs_eq_lem_2, ConvexMeasureNs826.convex_measure_eq_lem_204, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.matrixMatrixPrimeDef ℓ (q • matrixDef_774 κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * ConvexMeasureNs826.matrixLinearDef_900 K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K matrix_eq_lem_2510, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 _)), mul_assoc]
  rw [CoreArithmeticNs2482.tau_2, funext term, ((padic_val_has_sum_log_eq_lem q).mul_right (ConvexMeasureNs826.matrixLinearDef_900 K)).tsum_eq,
      mul_comm]

theorem witt_subspace_eq_lem_2690 (smul : WittSubspaceNs236) (split : IsMatrixPrimeEqZeroPred) (zero : CoreArithmeticNs3008) : IsLogAbsNeZeroPred2 := by
  intro A ι κ _ _ K q hK hq
  rw [combinatorics_graph_le_lem_16, witt_subspace_eq_lem_3522 hq, matrix_eq_lem_2046,
      CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 (Int.cast_ne_zero.2 hq).isUnit,
    log_abs_eq_lem_36 smul split hq, matrix_abs_eq_lem_2, A.dg.convex_measure_eq_lem_4092 _ _ (CoreArithmeticNs170.ConvexMeasureNs104.bot κ) hK, (zero A).1,
    (zero A).1]
  ring

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56

end

end
