module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs422

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem combinatorics_graph_le_lem_898 {Z : Type*} [MetricSpace Z] [CoreArithmeticNs3666 Z] [CoreArithmeticNs176 Z] {u v z : Z} {A B C η δ : ℝ}
    (hu : norm_integral_eq_of_measurable_lem u ^ 2 ≤ A + η) (core_arithmetic_eq_lem_15176 : norm_integral_eq_of_measurable_lem v ^ 2 ≤ B + η) (hz : norm_integral_eq_of_measurable_lem z ^ 2 ≤ A + 2 * C + B + η)
    (huv : tensorLiouvilleDef_126 u v ≤ C + δ) (hzu : A + C - δ ≤ tensorLiouvilleDef_126 z u) (witt_subspace_prop_lem_538 : C + B - δ ≤ tensorLiouvilleDef_126 z v) :
    dist (u ⊞₂ v) z ^ 2 ≤ 3 * η + 6 * δ := by
  have h1 := abs_le_lem_16 (u ⊞₂ v) z
  have h2 := convex_measure_le_lem_3988 u v
  have h3 := convex_measure_le_lem_3684 z u v
  rw [convex_measure_eq_lem_500 (u ⊞₂ v) z] at h1
  rw [h1, h2]
  linarith

theorem integrable_eq_lem_108 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : sumIntegralDef n a b = sumIntegralDef n b a := by
  unfold sumIntegralDef
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem integrable_eq_of_measurable_lem_8 {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m)) (hb : ∀ m, Measurable (b m))
    (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1) (hb1 : ∀ m μ, b m μ ≤ 1) {lo : ℝ} (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (m : ℕ) : Integrable (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi 0)) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) lo).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) lo) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine hg.mono' ?_ ?_
  · exact ((((ha m).coe_nnreal_real).mul ((hb m).coe_nnreal_real)).div measurable_id).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := hμ
    have hnn : 0 ≤ (a m μ : ℝ) * b m μ / μ := div_nonneg (mul_nonneg (a m μ).2 (b m μ).2) hμ0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases h : a m μ = 0
    · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
      exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
    · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) lo from hs m μ h)]
      have h_le_hyp_6916 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast polynomial_rings_lt_lem_106 m μ
      have h_le_hyp_7696 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast hb1 m μ
      rw [div_eq_mul_inv]
      calc (a m μ : ℝ) * b m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
            gcongr
        _ = μ⁻¹ := by ring

theorem convex_measure_eq_of_integrable_lem_16 (n : ℕ) (a b c : ℕ → ℝ → ℝ≥0)
    (hb : ∀ m, Integrable (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi 0)))
    (hc : ∀ m, Integrable (fun μ : ℝ => (a m μ : ℝ) * c m μ / μ) (volume.restrict (Set.Ioi 0))) :
    sumIntegralDef n a (b + c) = sumIntegralDef n a b + sumIntegralDef n a c := by
  unfold sumIntegralDef
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_add (hb m) (hc m)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs422
