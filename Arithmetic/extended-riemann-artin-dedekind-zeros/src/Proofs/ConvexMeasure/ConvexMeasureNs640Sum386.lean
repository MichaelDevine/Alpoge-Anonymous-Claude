module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.AnalyticZeroFreeDisjointSum
public import Proofs.CoreArithmetic.AnalyticZeroFreeTrunc

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs640

open AnalyticZeroFree AnalyticZeroFree.ConvexMeasureNs130

abbrev sumDef_386 (g : CoreArithmeticNs2422) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n fun μ => ∑ i ∈ Finset.range g.K, (g.absDef_114 i).indicator 1 μ

theorem sum_mem_lem_1026 (g : CoreArithmeticNs2422) (μ : ℝ) :
    ((∑ i ∈ Finset.range g.K, (g.absDef_114 i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) = disjointSumDef g (fun _ => 1) μ := by
  unfold disjointSumDef
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [convex_measure_eq_lem_878, one_mul]

theorem convex_measure_eq_lem_3916 (g : CoreArithmeticNs2422) (μ : ℝ) :
    disjointSumDef g (fun _ => 1) μ * disjointSumDef g (fun _ => 1) μ = disjointSumDef g (fun _ => 1) μ := by
  unfold disjointSumDef
  by_cases h : ∃ j ∈ Finset.range g.K, μ ∈ g.absDef_114 j
  · obtain ⟨j, hj, hμ⟩ := h
    have h1 : ∑ i ∈ Finset.range g.K, (1 : ℝ) * (g.absDef_114 i).indicator 1 μ = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [hμ]
      · intro i _ hij
        have : μ ∉ g.absDef_114 i := Set.disjoint_left.1 (disjoint_le_lem_14 g (Ne.symm hij)) hμ
        simp [this]
      · intro hj'; exact absurd hj hj'
    rw [h1]; ring
  · push_neg at h
    have h0 : ∑ i ∈ Finset.range g.K, (1 : ℝ) * (g.absDef_114 i).indicator 1 μ = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [h i hi]
    rw [h0]; ring

theorem convex_measure_eq_lem_2724 (g : CoreArithmeticNs2422) (n : ℕ) :
    sumIntegralDef n (sumDef_386 g n) (sumDef_386 g n) = n * (g.K * g.η) := by
  unfold sumIntegralDef
  have h : ∀ m ∈ Finset.range n,
      ∫ μ in Set.Ioi (0 : ℝ), ((sumDef_386 g n m μ : ℝ≥0) : ℝ) * sumDef_386 g n m μ / μ = g.K * g.η := by
    intro m hm
    have hm' : m < n := Finset.mem_range.1 hm
    have e : (fun μ => ((sumDef_386 g n m μ : ℝ≥0) : ℝ) * sumDef_386 g n m μ / μ) =
        fun μ => disjointSumDef g (fun _ => 1) μ / μ := by
      funext μ
      simp only [sumDef_386, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, if_pos hm']
      rw [sum_mem_lem_1026, convex_measure_eq_lem_3916]
    rw [e, sum_integral_mem_lem_36]
    simp [mul_comm]
  rw [Finset.sum_congr rfl h]
  simp

theorem integral_mem_lem_8 (g : CoreArithmeticNs2422) (n : ℕ) : IsPrimeSumIntegralNeZeroPred n (sumDef_386 g n) = n * (g.K * g.η) := by
  unfold IsPrimeSumIntegralNeZeroPred
  have h : ∀ m ∈ Finset.range n,
      ∫ μ in Set.Ioi (0 : ℝ), ((sumDef_386 g n m μ : ℝ≥0) : ℝ) / μ = g.K * g.η := by
    intro m hm
    have hm' : m < n := Finset.mem_range.1 hm
    have e : (fun μ => ((sumDef_386 g n m μ : ℝ≥0) : ℝ) / μ) = fun μ => disjointSumDef g (fun _ => 1) μ / μ := by
      funext μ
      simp only [sumDef_386, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, if_pos hm']
      rw [sum_mem_lem_1026]
    rw [e, sum_integral_mem_lem_36]
    simp [mul_comm]
  rw [Finset.sum_congr rfl h]
  simp

def convexMeasureDef_294 (g : CoreArithmeticNs2422) (n : ℕ) : TowerConstants g g.K where
  scheme_eq_lem_284 := fun i => if i < g.K then n else 0
  anti := by
    intro i j hij
    try dsimp only
    split_ifs <;> omega
  flat := by
    intro i hi
    try dsimp only
    split_ifs <;> omega
  zero := by
    intro i hi
    try dsimp only
    rw [if_neg (by omega)]

theorem convex_measure_le_lem_94 (g : CoreArithmeticNs2422) (n : ℕ) : (convexMeasureDef_294 g n).n ≤ n := by
  unfold TowerConstants.n convexMeasureDef_294
  try dsimp only
  split_ifs <;> omega

theorem convex_measure_eq_lem_6440 (g : CoreArithmeticNs2422) (n : ℕ) {i : ℕ} (hi : i < g.K) :
    ((convexMeasureDef_294 g n).trunc (convexMeasureDef_294 g n).n).f i = n := by
  have hK : 0 < g.K := by omega
  show min (if i < g.K then n else 0) (if 0 < g.K then n else 0) -
    min (if i + g.K < g.K then n else 0) (if 0 < g.K then n else 0) = n
  rw [if_pos hi, if_pos hK, if_neg (by omega)]
  simp

theorem convex_measure_eq_lem_1006 (g : CoreArithmeticNs2422) (n : ℕ) :
    ((convexMeasureDef_294 g n).trunc (convexMeasureDef_294 g n).n).convex_measure_eq_lem_2594 = sumDef_386 g n := by
  funext m μ
  rw [show ((convexMeasureDef_294 g n).trunc (convexMeasureDef_294 g n).n).convex_measure_eq_lem_2594 m μ = ∑ i ∈ Finset.range g.K,
      if m < ((convexMeasureDef_294 g n).trunc (convexMeasureDef_294 g n).n).f i then 1 * (g.absDef_114 i).indicator 1 μ else 0 from rfl]
  by_cases hmn : m < n
  · simp only [sumDef_386, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, if_pos hmn]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [convex_measure_eq_lem_6440 g n (Finset.mem_range.1 hi), if_pos hmn, one_mul]
  · simp only [sumDef_386, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, if_neg hmn, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [convex_measure_eq_lem_6440 g n (Finset.mem_range.1 hi), if_neg hmn]

end ArtinDedekindLSeries.Filter.ConvexMeasureNs640
