module

public import Proofs.ConvexMeasure.ConvexMeasureNs316ArtinGaloisPred116

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs316

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.MatrixLinearNs760 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Filter.ConvexMeasureNs198

private theorem convex_measure_lt_lem_190 {r : ℕ} (f : ℝ → ℝ≥0) (i : Fin (r + 1)) (m : ℕ) (μ : ℝ) :
    convexMeasureDef_56 r r f i m μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (if m < r then f μ else 0) := by
  simp only [convexMeasureDef_56, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> simp

private theorem convex_measure_prop_of_measurable_lem_24 {r n : ℕ} (hrn : r ≤ n) {f : ℝ → ℝ≥0} (hf : Measurable f) (a : ℝ≥0)
    (matrix_eq_lem_2288 : ∀ μ, f μ ≤ a) : IsConvexMeasureEqPred56 n (convexMeasureDef_56 r r f) := by
  intro i
  refine ⟨fun m => ?_, ⟨r * a, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · rw [show convexMeasureDef_56 r r f i m = fun μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * (if m < r then f μ else 0) from
      funext (convex_measure_lt_lem_190 f i m)]
    by_cases h : m < r
    · simp only [h, ↓reduceIte]
      exact measurable_const.mul hf
    · simp only [h, ↓reduceIte]
      exact measurable_const
  · rw [convex_measure_lt_lem_190]
    refine mul_le_mul' (by exact_mod_cast Nat.sub_le r i) ?_
    split_ifs
    · exact matrix_eq_lem_2288 μ
    · exact zero_le
  · rw [convex_measure_lt_lem_190, convex_measure_lt_lem_190]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · funext μ
    rw [convex_measure_lt_lem_190]
    have h : ¬ m < r := by omega
    simp [h]

private theorem measurable_prime_le_lem_6 (p : ℕ) {r : ℕ} (f : ℝ → ℝ≥0) : ConvexMeasureNs1216 p (convexMeasureDef_56 r r f) := by
  intro i j μ _
  rw [convex_measure_lt_lem_190, convex_measure_lt_lem_190]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  exact_mod_cast (by simp only [Fin.val_succ, Fin.coe_castSucc]; omega :
    r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ))

theorem convex_measure_eq_zero_of_measurable_prime_lem {p : ℕ} [Fact p.Prime] {r n : ℕ} (hrn : r ≤ n) {𝒥 : Set ℝ} (h_measurable_hyp_16 : MeasurableSet 𝒥)
    (a : ℝ≥0) (k : ℕ) :
    IsConvexMeasureEqPred56 n (convexMeasureDef_56 r r (convexMeasureDef_360 a k 𝒥)) ∧ ConvexMeasureNs1216 p (convexMeasureDef_56 r r (convexMeasureDef_360 a k 𝒥)) ∧
      IsConvexMeasureEqPred56 n (convexMeasureDef_56 r r (convexMeasureDef_730 a k 𝒥)) ∧ ConvexMeasureNs1216 p (convexMeasureDef_56 r r (convexMeasureDef_730 a k 𝒥)) ∧
      IsPrimeLePred16 p (fun μ => ((k : ℝ) * μ).toNNReal) (convexMeasureDef_56 r r (convexMeasureDef_360 a k 𝒥)) ∧
      (k = 0 → convexMeasureDef_56 r r (convexMeasureDef_360 a k 𝒥) = 0) ∧
      convexMeasureDef_56 r r (convexMeasureDef_360 a k 𝒥) + convexMeasureDef_56 r r (convexMeasureDef_730 a k 𝒥) = a • convexMeasureDef_56 r r (𝒥.indicator fun _ => (1 : ℝ≥0)) ∧
      Measurable (convexMeasureDef_360 a k 𝒥) ∧ Measurable (convexMeasureDef_730 a k 𝒥) := by
  classical
  have abs_eq_lem_1044 : Measurable (convexMeasureDef_360 a k 𝒥) :=
    (measurable_const.min (measurable_const.mul measurable_id).real_toNNReal).indicator h_measurable_hyp_16
  have hrm : Measurable (convexMeasureDef_730 a k 𝒥) :=
    (measurable_const.sub (measurable_const.mul measurable_id).real_toNNReal).indicator h_measurable_hyp_16
  have hca : ∀ μ, convexMeasureDef_360 a k 𝒥 μ ≤ a := by
    intro μ
    rw [convexMeasureDef_360, Set.indicator_apply]
    split_ifs
    · exact min_le_left _ _
    · exact zero_le
  have h_eq_hyp_9468 : ∀ μ, convexMeasureDef_360 a k 𝒥 μ ≤ ((k : ℝ) * μ).toNNReal := by
    intro μ
    rw [convexMeasureDef_360, Set.indicator_apply]
    split_ifs
    · exact min_le_right _ _
    · exact zero_le
  have hra : ∀ μ, convexMeasureDef_730 a k 𝒥 μ ≤ a := by
    intro μ
    rw [convexMeasureDef_730, Set.indicator_apply]
    split_ifs
    · exact tsub_le_self
    · exact zero_le
  refine ⟨convex_measure_prop_of_measurable_lem_24 hrn abs_eq_lem_1044 a hca, measurable_prime_le_lem_6 p _, convex_measure_prop_of_measurable_lem_24 hrn hrm a hra, measurable_prime_le_lem_6 p _, ?_, ?_, ?_,
    abs_eq_lem_1044, hrm⟩
  · intro i j μ _
    rw [convex_measure_lt_lem_190, convex_measure_lt_lem_190]
    have hi : r - ((i.castSucc : Fin (r + 1)) : ℕ) = r - ((i.succ : Fin (r + 1)) : ℕ) + 1 := by
      have := i.isLt
      simp only [Fin.val_succ, Fin.coe_castSucc]
      omega
    rw [hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine add_le_add le_rfl ?_
    split_ifs
    · exact h_eq_hyp_9468 μ
    · exact zero_le
  · rintro rfl
    funext i j μ
    rw [convex_measure_lt_lem_190]
    simp [convexMeasureDef_360, min_eq_right (zero_le : (0 : ℝ≥0) ≤ a)]
  · funext i j μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [convex_measure_lt_lem_190, convex_measure_lt_lem_190, convex_measure_lt_lem_190]
    have key : convexMeasureDef_360 a k 𝒥 μ + convexMeasureDef_730 a k 𝒥 μ = a * 𝒥.indicator (fun _ => (1 : ℝ≥0)) μ := by
      by_cases h : μ ∈ 𝒥
      · simp only [convexMeasureDef_360, convexMeasureDef_730, Set.indicator_of_mem h, mul_one]
        rw [add_comm]
        exact tsub_add_min
      · simp [convexMeasureDef_360, convexMeasureDef_730, h]
    split_ifs
    · rw [← mul_add, key]
      ring
    · simp

end ArtinDedekindLSeries.Filter.ConvexMeasureNs316
