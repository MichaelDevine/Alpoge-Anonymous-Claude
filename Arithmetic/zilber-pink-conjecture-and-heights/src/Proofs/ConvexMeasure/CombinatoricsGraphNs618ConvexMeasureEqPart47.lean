module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

theorem convex_measure_eq_lem_238 (hW : IsConvexMeasureIffPred8) {p : ℕ} {γ : ℝ → ℝ≥0} (hs : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < p) :
    core_arithmetic_prop_lem_2 p γ = γ := by
  funext μ
  unfold core_arithmetic_prop_lem_2
  rw [hW.1 p]
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · exact Set.indicator_of_mem hμ γ
  · rw [Set.indicator_of_notMem hμ]
    by_contra h
    exact hμ (hs μ (Ne.symm h))

theorem integral_eq_of_prime_lem_12 {p : ℕ} [Fact p.Prime] (g : ℝ → ℝ) :
    ∫ μ, g μ ∂MatrixLinearNs370.zmodDef_38 p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : MatrixLinearNs370.zmodDef_38 p = (MeasureTheory.volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

theorem integral_eq_lem_102 {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ico,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem (Set.Ioo_subset_Ico_self hμ),
      Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from lt_trans one_pos hμ.1), div_eq_inv_mul]
  · simp only [Set.indicator, hf μ hμ, mul_zero, zero_div, ite_self]

theorem integral_eq_lem_222 {p : ℕ} {f : ℝ → ℝ} (hf : ∀ μ, μ ∉ Set.Ioo (1 : ℝ) p → f μ = 0) :
    ∫ μ in Set.Ioo (1 : ℝ) p, f μ = ∫ μ in Set.Ioi (0 : ℝ), f μ := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  congr 1
  funext μ
  by_cases hμ : μ ∈ Set.Ioo (1 : ℝ) p
  · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem (show μ ∈ Set.Ioi (0 : ℝ) from lt_trans one_pos hμ.1)]
  · simp only [Set.indicator, hf μ hμ, ite_self]

theorem convex_measure_eq_of_prime_lem_50 (hW : IsConvexMeasureIffPred8) {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]
    (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (hs : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p) :
    sumPrimeSpectrumDef_2 p n b = sumDef_546 n b ∧ sumPrimeDef_6 p n b = sumDef_352 n b := by
  have hc : ∀ α m, core_arithmetic_prop_lem_2 p (b α m) = b α m := fun α m => convex_measure_eq_lem_238 hW (hs α m)
  have hz : ∀ α m μ, μ ∉ Set.Ioo (1 : ℝ) p → b α m μ = 0 := by
    intro α m μ hμ
    by_contra h
    exact hμ (hs α m μ h)
  refine ⟨?_, ?_⟩
  · unfold sumPrimeSpectrumDef_2 sumDef_546 Cone.matrixMatrixDef_4 sumIntegralDef
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hc, PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef, integral_eq_of_prime_lem_12]
    refine integral_eq_lem_102 fun μ hμ => ?_
    simp [hz α m μ hμ]
  · unfold sumPrimeDef_6 sumDef_352 Cone.mass_2 IsPrimeSumIntegralNeZeroPred
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hc, PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef_2, integral_eq_of_prime_lem_12]
    refine integral_eq_lem_102 fun μ hμ => ?_
    simp [hz α m μ hμ]

theorem convex_measure_eq_of_prime_lem_32 (hW : IsConvexMeasureIffPred8) {p n : ℕ} [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) (ha : ConvexMeasureNs1910 n a)
    (hc : ConvexMeasureNs1910 n c) (convex_measure_prop_lem_1812 : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < p) :
    sumIntegralDef_4 p n a c = sumIntegralDef_2 n a c := by
  unfold sumIntegralDef_4 sumIntegralDef_2
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hW.1 p]
  refine integral_eq_lem_222 fun μ hμ => ?_
  have h1 : a m μ = 0 := by
    by_contra h
    exact hμ (convex_measure_prop_lem_1812 m μ h)
  have h2 : c m μ = 0 := by
    by_contra h
    exact hμ (hcs m μ h)
  simp [h1, h2]

end AnalyticZeroFree
