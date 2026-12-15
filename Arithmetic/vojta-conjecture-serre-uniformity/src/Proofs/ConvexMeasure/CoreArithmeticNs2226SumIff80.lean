import Proofs.CoreArithmetic.CoreArithmeticNs2226CoreArithmeticNs606

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace ConvexMeasureNs1180

theorem sum_iff_lem_80 {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ = (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

theorem sum_mem_lem_1376 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) {p : A.F × A.F} (hp : E.MatrixLinearNs2764 p) (a : ℝ) :
    A.deg_ne_lem ((E.convex_measure_eq_lem_120 p).step a) = ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248),
      (Set.Ioc ((E.PolynomialRingsNs1248 : ℝ) - j - 1) (E.PolynomialRingsNs1248 - j)).indicator
        (fun _ => A.deg_ne_lem ((E.polynomialRingsDef_1168 (j + 1)).map (matrixDef_770 p (j + 1)))) a := by
  rw [E.matrix_linear_eq_lem_7882 hp]
  simp only [Set.indicator_apply, sum_iff_lem_80]
  have hidx : E.IsArtinGaloisLtPred2 a = ((E.PolynomialRingsNs1248 : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.IsArtinGaloisLtPred2 a = e at hidx ⊢
  by_cases h1 : (E.PolynomialRingsNs1248 : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 (E.polynomialRingsDef_1168 0) ⊥, CoreArithmeticNs170.Sub.matrix_eq_lem_58,
      A.matrix_linear_eq_zero_lem_1686]
  by_cases h2 : ⌈a⌉ ≤ -(E.PolynomialRingsNs1248 : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega), E.sum_eq_lem_690 hp (by omega), A.matrix_log_prime_eq_zero_lem]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega), ite_eq_left (by omega)]

end ConvexMeasureNs1180

open ConvexMeasureNs1180 in
theorem convex_measure_eq_lem_3268 : ConvexMeasureNs1180 := by
  intro A k E p hp
  rw [ConvexMeasureReductionNs.D, funext (sum_mem_lem_1376 A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
