module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod194
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2218
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq68

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs2072
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 AnalyticZeroFree.Cone

variable {p n : ℕ} {A C : ℕ → ℝ → ℝ≥0}

theorem convex_measure_le_lem_2358 {u τ t δ μ B P : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (matrix_linear_exists_lem_1318 : 0 ≤ t) (h_step_hyp_47372 : t ≤ τ)
    (he : τ - t ≤ δ * μ) (prop_fld_1244 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hμ : μ ≤ P) (hμ0 : 0 ≤ μ) (h_eq_hyp_1930 : τ ≤ B) :
    (t - u * t - τ) ^ 2 + (u * t) ^ 2 ≤ 2 * u ^ 2 * τ ^ 2 + δ * (2 * P * B + P ^ 2) := by
  have he0 : 0 ≤ τ - t := by linarith
  have hut : u * t ≤ u * τ := mul_le_mul_of_nonneg_left h_step_hyp_47372 hu
  have h_le_hyp_8538 : 0 ≤ u * t := mul_nonneg hu matrix_linear_exists_lem_1318
  have h_le_hyp_8702 : 0 ≤ τ := by linarith
  have h1 : (t - u * t - τ) ^ 2 ≤ ((τ - t) + u * τ) ^ 2 := by
    have e : (t - u * t - τ) ^ 2 = ((τ - t) + u * t) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (u * t) ^ 2 ≤ (u * τ) ^ 2 := pow_le_pow_left₀ h_le_hyp_8538 hut 2
  have hP0 : 0 ≤ P := by linarith
  have h_mem_hyp_4246 : τ - t ≤ δ * P := he.trans (mul_le_mul_of_nonneg_left hμ prop_fld_1244)
  have h3 : (τ - t) ^ 2 ≤ δ * P ^ 2 := by
    have h : (τ - t) ^ 2 ≤ (δ * P) ^ 2 := pow_le_pow_left₀ he0 h_mem_hyp_4246 2
    have h' : δ * δ ≤ δ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg P)]
  have huB : u * τ ≤ B := by nlinarith
  have h4 : (τ - t) * (u * τ) ≤ (δ * P) * B := mul_le_mul h_mem_hyp_4246 huB (by positivity) (by positivity)
  nlinarith [h1, h2, h3, h4]

theorem convex_measure_eq_lem_1988 {f : ℝ → ℝ} (hf : ConvexMeasureNs444.ConvexMeasureNs2218 f) : ConvexMeasureNs444.ConvexMeasureNs2218 (fun μ => f μ ^ 2) := by
  obtain ⟨hm, B, hB⟩ := hf
  refine ⟨hm.pow_const 2, B ^ 2, fun μ => ?_⟩
  calc |f μ ^ 2| = |f μ| ^ 2 := abs_pow _ _
    _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hB μ) 2

theorem convex_measure_eq_of_measurable_lem_94 (hA : ConvexMeasureNs1910 n A) (hC : ConvexMeasureNs1910 n C)
    (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {t : ℕ → ℝ → ℝ≥0} (htm : ∀ m, Measurable (t m))
    (h_norm_le_hyp_118 : ∀ m μ, t m μ ≤ A m μ - C m μ) (h_step_hyp_49988 : ∀ m μ, μ ∉ matrix_linear_eq_lem_80 p → t m μ = 0) (core_arithmetic_eq_lem_4152 : ∀ m, n ≤ m → t m = 0)
    {s : ℝ≥0} (hs : s ≤ 1) : ConvexMeasureNs1910 n (fun m μ => C m μ + s * t m μ) := by
  obtain ⟨prop_fld_2190, ⟨IsMatrixPrimeNormExistsPred4, hBC⟩, h_mem_hyp_3354, h_eq_hyp_5310⟩ := hC
  obtain ⟨-, ⟨core_arithmetic_mem_lem_582, hBA⟩, -, -⟩ := hA
  refine ⟨fun m => (prop_fld_2190 m).add (measurable_const.mul (htm m)), ⟨IsMatrixPrimeNormExistsPred4 + core_arithmetic_mem_lem_582, fun m μ => ?_⟩, fun m μ => ?_,
    fun m hm => ?_⟩
  · exact add_le_add (hBC m μ)
      ((mul_le_of_le_one_left zero_le hs).trans ((h_norm_le_hyp_118 m μ).trans (tsub_le_self.trans (hBA m μ))))
  · by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · calc C (m + 1) μ + s * t (m + 1) μ ≤ C (m + 1) μ + t (m + 1) μ :=
            add_le_add le_rfl (mul_le_of_le_one_left zero_le hs)
        _ ≤ C (m + 1) μ + (A (m + 1) μ - C (m + 1) μ) := add_le_add le_rfl (h_norm_le_hyp_118 _ _)
        _ = A (m + 1) μ := add_tsub_cancel_of_le (hAC (m + 1) μ hμ).1
        _ ≤ C m μ := (hAC m μ hμ).2
        _ ≤ C m μ + s * t m μ := le_self_add
    · simp only [h_step_hyp_49988 _ _ hμ, mul_zero, add_zero]
      exact h_mem_hyp_3354 m μ
  · funext μ
    simp [h_eq_hyp_5310 m hm, core_arithmetic_eq_lem_4152 m hm]

theorem convex_measure_prop_of_measurable_lem_60 {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {b : ℝ≥0}
    (hb : ∀ μ, γ μ ≤ b) : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 j γ) := by
  refine ⟨fun i => ?_, ⟨b, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold IsPrimeZmodLtPred4
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold IsPrimeZmodLtPred4
    split_ifs
    · exact hb μ
    · simp
  · unfold IsPrimeZmodLtPred4
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · simp
    · simp
  · unfold IsPrimeZmodLtPred4
    simp [show ¬ i < j by omega]

theorem convex_measure_eq_lem_7328 [Fact p.Prime] {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (i : ℕ) : ConvexMeasureNs1140 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator AnalyticZeroFree.Cone.measurable_eq_lem_68, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, hB i μ]
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

end AnalyticZeroFree.ConvexMeasureNs2072
