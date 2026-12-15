module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart57
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureDvd

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1286
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

theorem measurable_le_lem_24 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (artinGaloisDef_1432 U) :=
  measurable_real_toNNReal.indicator hU

theorem measurable_eq_zero_lem_6 {U : Set ℝ} {lo hi : ℝ} (h_subset_hyp_240 : U ⊆ Set.Icc lo hi) (μ : ℝ) : artinGaloisDef_1432 U μ ≤ hi.toNNReal := by
  unfold artinGaloisDef_1432
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal (h_subset_hyp_240 h).2
  · rw [Set.indicator_of_notMem h]
    positivity

theorem convex_measure_eq_of_measurable_lem_44 {U : Set ℝ} (hU : MeasurableSet U) {lo hi : ℝ} (h_subset_hyp_240 : U ⊆ Set.Icc lo hi)
    {f : ℕ → ℝ≥0} (hf1 : ∀ i, f i ≤ 1) (matrix_eq_lem_2288 : ∀ i, f (i + 1) ≤ f i) (core_arithmetic_eq_zero_lem_46 : ∀ i, n ≤ i → f i = 0) :
    ConvexMeasureNs1910 n fun i => f i • artinGaloisDef_1432 U := by
  refine ⟨fun i => (measurable_le_lem_24 hU).const_smul _, ⟨hi.toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc f i * artinGaloisDef_1432 U μ ≤ 1 * artinGaloisDef_1432 U μ := mul_le_mul_of_nonneg_right (hf1 i) (by positivity)
      _ ≤ hi.toNNReal := by rw [one_mul]; exact measurable_eq_zero_lem_6 h_subset_hyp_240 μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (matrix_eq_lem_2288 i) (by positivity)
  · funext μ
    simp [core_arithmetic_eq_zero_lem_46 i hi']

theorem sum_mem_lem_2202 {m n : ℕ} (hm : m < n) (F : ℕ → ℝ) (A B : ℝ)
    (hF : ∀ i, F i = if i < m then A else if i = m then B else 0) :
    ∑ i ∈ Finset.range n, F i = m * A + B := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge m n with h | h
    · rw [ih h, hF n]
      simp [show ¬n < m by omega, show n ≠ m by omega]
    · obtain rfl : m = n := by omega
      have hs : ∑ i ∈ Finset.range m, F i = m * A := by
        rw [Finset.sum_congr rfl (g := fun _ => A) fun i hi => by simp [hF i, Finset.mem_range.1 hi]]
        simp
      rw [hs, hF m]
      simp

omit [Fact p.Prime] in
theorem measurable_le_lem_42 [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : primeIntegralPrimeDef p γ γ' = primeIntegralPrimeDef p γ' γ := by
  unfold primeIntegralPrimeDef
  simp only [mul_comm]

theorem convex_measure_eq_lem_7328 {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (i : ℕ) : ConvexMeasureNs1140 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨(ha.1 i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; positivity

theorem convex_measure_eq_lem_6114 {x y z : ℕ → ℝ → ℝ≥0} (hx : ConvexMeasureNs1910 n x) (hy : ConvexMeasureNs1910 n y) (hz : ConvexMeasureNs1910 n z)
    (θ : ℝ≥0) : matrixMatrixDef_4 p n (θ • x + y) z = θ * matrixMatrixDef_4 p n x z + matrixMatrixDef_4 p n y z := by
  unfold matrixMatrixDef_4
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((θ • x + y) i) = θ • AnalyticZeroFree.core_arithmetic_prop_lem_2 p (x i) + AnalyticZeroFree.core_arithmetic_prop_lem_2 p (y i) := by
    unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
    funext μ
    by_cases h : μ ∈ matrix_linear_eq_lem_80 p <;> simp [h]
  have h_le_hyp_8698 : ConvexMeasureNs1140 p (θ • AnalyticZeroFree.core_arithmetic_prop_lem_2 p (x i)) := by
    obtain ⟨h1, B, hB⟩ := convex_measure_eq_lem_7328 (p := p) hx i
    refine ⟨h1.const_smul θ, θ * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) (by positivity)
  rw [hc, measurable_le_lem_42, convex_measure_eq_lem_2398 h_le_hyp_8698 (convex_measure_eq_lem_7328 hy i) (convex_measure_eq_lem_7328 hz i), measurable_le_lem_42,
    measurable_le_lem_42 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (z i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (y i))]
  congr 1
  unfold primeIntegralPrimeDef
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

end AnalyticZeroFree.ConvexMeasureNs1286
