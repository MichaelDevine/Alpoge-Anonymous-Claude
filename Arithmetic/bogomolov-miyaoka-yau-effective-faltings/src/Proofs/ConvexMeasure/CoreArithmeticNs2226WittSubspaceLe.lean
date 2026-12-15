import Proofs.CoreArithmetic.CoreArithmeticNs2226CoreArithmeticNs2960

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace ConvexMeasureNs710
variable {A : ConvexMeasureReductionNs}

theorem witt_subspace_le_of_matrix_lem_26 (π : A.CoreArithmeticInjNs2) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoreArithmeticNs16) (S : A.M.Sub κ) :
    A.B.red π (S.tensorLiouvilleDef_10 (matrixLinearDef_18 t)) ≤ (A.B.red π S).tensorLiouvilleDef_10 (t.map π.tensor_liouville_le_lem_2) := by
  rw [← CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_4]
  exact (A.B.matrix_fld_2 π t _).trans ((A.B.red π).monotone (CoreArithmeticNs170.Sub.matrix_le_lem_4 _ _))

theorem convex_measure_le_lem_2174 (π : A.CoreArithmeticInjNs2) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (CoreArithmeticFieldNs48.lam z R) ≤ CoreArithmeticFieldNs48.lam (fun v => A.primeDef_126 π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := witt_subspace_le_of_matrix_lem_26 π (fun (_ : Unit) i => if i = j then (1 : A.CoreArithmeticNs16) else 0) ((z j.1).step (R j.1 - j.2))
  have e₁ : matrixLinearDef_18 (fun (_ : Unit) i => if i = j then (1 : A.CoreArithmeticNs16) else 0) = fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [matrixLinearDef_18, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.CoreArithmeticNs16) else 0) π.tensor_liouville_le_lem_2 =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem core_arithmetic_le_of_prime_lem_86 {k : ℕ} (E : A.B.WittSubspaceNs624 k) {π : A.CoreArithmeticInjNs2} {E' : ConvexMeasureNs2026.Data2 (A.tensor_liouville_le_lem_2 π).M k} (h : E.ArtinGaloisNs1788 π E') (e : ℕ) :
    A.B.red π (E.polynomialRingsDef_1168 e) ≤ E'.polynomialRingsDef_1168 e := by
  rw [CoreArithmeticFieldNs48.core_arithmetic_eq_of_det_lem_14 E.toData2 E.cast E.one, CoreArithmeticFieldNs48.core_arithmetic_eq_of_det_lem_14 E' h.1 E.one, h.2.2, funext h.2.1]
  have h₁ := witt_subspace_le_of_matrix_lem_26 π (matrixMatrixDef_262 A.CoreArithmeticNs16 (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e)) (CoreArithmeticFieldNs48.lam E.z E.R)
  have e₁ : matrixLinearDef_18 (matrixMatrixDef_262 A.CoreArithmeticNs16 (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e)) = matrixMatrixDef_262 A.F (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e) := by
    ext i j
    simp [matrixLinearDef_18, matrixMatrixDef_262]
  have e₂ : (matrixMatrixDef_262 A.CoreArithmeticNs16 (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e)).map π.tensor_liouville_le_lem_2 = matrixMatrixDef_262 _ (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e) := by
    ext i j
    simp [matrixMatrixDef_262]
  rw [e₁, e₂] at h₁
  exact h₁.trans (CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (convex_measure_le_lem_2174 π E.z E.R))

theorem padic_val_le_lem_10 {k : ℕ} (E : A.B.WittSubspaceNs624 k) {π : A.CoreArithmeticInjNs2} {E' : ConvexMeasureNs2026.Data2 (A.tensor_liouville_le_lem_2 π).M k} (h : E.ArtinGaloisNs1788 π E') (s : A.CoreArithmeticNs16)
    (e : ℕ) :
    ConvexMeasureNs2062.rel ((E'.polynomialRingsDef_1168 e).map (matrixDef_770 (π.tensor_liouville_le_lem_2 s, 1) e) : (A.tensor_liouville_le_lem_2 π).M.Sub Unit)
      (A.zmodZmodDef π ((E.polynomialRingsDef_1168 e).map (matrixDef_770 ((s : A.F), 1) e))) ≤ ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) := by
  have low := A.B.matrix_fld_2 π (matrixDef_770 (s, 1) e) (E.polynomialRingsDef_1168 e)
  rw [ConvexMeasureNs2026.matrix_linear_eq_lem_11462, matrixLinearDef_18, ConvexMeasureNs2026.matrix_linear_eq_lem_11462, map_one, map_one] at low
  refine (ConvexMeasureNs2062.convex_measure_le_lem_3936 _ low).trans ?_
  rw [← ConvexMeasureNs826.core_arithmetic_eq_lem_10086, ← A.B.convex_measure_eq_lem_6836 π (E.polynomialRingsDef_1168 e), ← ConvexMeasureNs826.core_arithmetic_le_lem_3296 (core_arithmetic_le_of_prime_lem_86 E h e)]
  exact ENNReal.toReal_mono (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) (CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _ _)

theorem IsTensorLiouvilleLtPred {k : ℕ} (E : A.B.WittSubspaceNs624 k) {π : A.CoreArithmeticInjNs2} {E' : ConvexMeasureNs2026.Data2 (A.tensor_liouville_le_lem_2 π).M k} (h : E.ArtinGaloisNs1788 π E') {s : A.CoreArithmeticNs16}
    (hs : E'.MatrixLinearNs2764 (π.tensor_liouville_le_lem_2 s, 1)) : E.MatrixLinearNs2764 ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.submoduleZmodDef_2 v 0 0 : A.CoreArithmeticNs16) * s + (E.submoduleZmodDef_2 v 0 1 : A.CoreArithmeticNs16) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast v, matrixMatrixDef_262] using h₀
  simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h.1 v, matrixMatrixDef_262] using congrArg π.tensor_liouville_le_lem_2 int

end ConvexMeasureNs710

open ConvexMeasureNs710 in
theorem sum_le_lem_498 : ConvexMeasureNs710 := by
  intro A k E π E' s h hs'
  have hp := IsTensorLiouvilleLtPred E h hs'
  have h_eq_hyp_1778 : E'.PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := by rw [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, h.2.2, ConvexMeasureNs2026.Data2.PolynomialRingsNs1248]
  have hx : ConvexMeasureNs1194 (E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, 1)) 1 E.PolynomialRingsNs1248 :=
    convex_measure_iff_lem_166.2 (h_eq_hyp_1778 ▸ E'.convex_measure_ne_zero_lem_170 hs' ▸ E'.convex_measure_eq_lem_882 hs'.1)
  have hy : ConvexMeasureNs1194 (A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), 1))) 1 E.PolynomialRingsNs1248 :=
    convex_measure_iff_lem_166.2 (ConvexMeasureReductionNs.convex_measure_eq_lem_2164 π (E.convex_measure_ne_zero_lem_170 hp ▸ E.convex_measure_eq_lem_882 hp.1))
  have mean : (E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, 1)).integrable_integral_eq_of_tendsto_lem = (A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), 1))).integrable_integral_eq_of_tendsto_lem := by
    rw [ConvexMeasureReductionNs.convex_measure_eq_lem_1674, ← E.convex_measure_ne_zero_lem_170 hp, ← E'.convex_measure_ne_zero_lem_170 hs', E.sum_eq_lem_2154 hp.1, E'.sum_eq_lem_2154 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact ConvexMeasureReductionNs.convex_measure_eq_lem_1674 π (E.z v)
  have l1 : ∫ a, ConvexMeasureNs2062.rel ((E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, 1)).step a) ((A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 (E'.polynomialRingsDef_1168 (j + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (j + 1))) := by
    rw [sum_integral_mem_lem_2 one_pos (r := E.PolynomialRingsNs1248) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hy.computable_exists_lem_38.low a (mul_one (E.PolynomialRingsNs1248 : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (by rw [hx.2.2 a (mul_one (E.PolynomialRingsNs1248 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [CoreArithmeticFieldNs48.sum_mem_lem_2178 _
      fun a => ConvexMeasureNs2062.rel ((E'.convex_measure_eq_lem_120 (π.tensor_liouville_le_lem_2 s, 1)).step a) ((A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [ConvexMeasureReductionNs.convex_measure_eq_lem_2754, CoreArithmeticFieldNs48.convex_measure_eq_lem_3294 E.toData2 hp, ← h_eq_hyp_1778, CoreArithmeticFieldNs48.convex_measure_eq_lem_3294 E' hs']
    exact padic_val_le_lem_10 E h s _
  have law := (FilteredRingGrading.abs_integral_le_lem_4 hx.computable_exists_lem_38 hy.computable_exists_lem_38).1
  rw [FilteredRingGrading.abs_integral_eq_lem_4 mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.PolynomialRingsNs1248.cast_nonneg (α := ℝ))]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
