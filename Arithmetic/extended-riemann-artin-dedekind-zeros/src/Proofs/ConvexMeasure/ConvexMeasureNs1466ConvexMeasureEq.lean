module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1466
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ} {n r : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0}

omit [Fact p.Prime] in
private lemma convex_measure_eq_lem_5566 (hUI : U ⊆ matrix_linear_eq_lem_80 p) {f : ℝ → ℝ≥0} (hf : ∀ μ ∉ U, f μ = 0) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p f = f := by
  funext μ
  unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p
  · exact Set.indicator_of_mem h f
  · rw [Set.indicator_of_notMem h, hf μ fun hu => h (hUI hu)]

omit [Fact p.Prime] in
private lemma convex_measure_eq_zero_lem_1072 (x : ℝ≥0) : ∀ μ ∉ U, (x • artinGaloisDef_1432 U) μ = 0 := by
  intro μ hμ
  simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]

private lemma convex_measure_eq_lem_7598 (hUI : U ⊆ matrix_linear_eq_lem_80 p) (a b : ℝ≥0) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a • artinGaloisDef_1432 U)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b • artinGaloisDef_1432 U)) =
      (a : ℝ) * b * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  rw [convex_measure_eq_lem_5566 hUI (convex_measure_eq_zero_lem_1072 a), convex_measure_eq_lem_5566 hUI (convex_measure_eq_zero_lem_1072 b), primeIntegralPrimeDef, primeIntegralPrimeDef,
    ← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private lemma convex_measure_eq_lem_3134 (hUI : U ⊆ matrix_linear_eq_lem_80 p) (b : ℝ≥0) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b • artinGaloisDef_1432 U)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => μ.toNNReal) =
      (b : ℝ) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  rw [convex_measure_eq_lem_5566 hUI (convex_measure_eq_zero_lem_1072 b), primeIntegralPrimeDef, primeIntegralPrimeDef, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ U
  · have hI : μ ∈ matrix_linear_eq_lem_80 p := hUI hμ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hI, artinGaloisDef_1432,
      Set.indicator_of_mem hμ]
    ring
  · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]

theorem convex_measure_eq_of_measurable_lem_14 (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (hc : IsConvexMeasureEqZeroPred4 n c) :
    primeSumPrimeDef p n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) (convexMeasureDef_830 c U) -
        primeSumPrimeDef p n (fun i : Fin (r + 1) => (i : ℕ) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (artinGaloisDef_1432 U)) (convexMeasureDef_830 c U) =
      sumPrimeDef_10 p n (convexMeasureDef_830 c U) := by
  set I : ℝ := primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) with hI
  unfold primeSumPrimeDef AnalyticZeroFree.Cone.matrixMatrixDef_4 convexMeasureDef_56 convexMeasureDef_830 sumPrimeDef_10
  have h1 : ∀ (k : ℕ) (i : Fin (r + 1)), ∑ j ∈ Finset.range n,
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((k • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (artinGaloisDef_1432 U)) j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i j • artinGaloisDef_1432 U)) =
        (k : ℝ) * ∑ j ∈ Finset.range n, ((c i j : ℝ) * I) := by
    intro k i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hk : (k • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (artinGaloisDef_1432 U)) j = (k : ℝ≥0) • artinGaloisDef_1432 U := by
      simp [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, hjn, Nat.cast_smul_eq_nsmul]
    rw [hk, convex_measure_eq_lem_7598 hUI]
    push_cast
    ring
  have h2 : ∀ i : Fin (r + 1), ∑ j ∈ Finset.range n,
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i j • artinGaloisDef_1432 U)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => μ.toNNReal) =
        ∑ j ∈ Finset.range n, ((c i j : ℝ) * I) := by
    intro i
    exact Finset.sum_congr rfl fun j _ => convex_measure_eq_lem_3134 hUI (c i j)
  simp only [h1, h2]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hir : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.is_lt
  rw [Nat.cast_sub hir, rho]
  ring

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1466
