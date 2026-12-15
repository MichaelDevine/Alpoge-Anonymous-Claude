module
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs422CombinatoricsGraphLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs518

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

theorem convex_measure_eq_lem_6192 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a) (θ : ℝ≥0) :
    zmodDef_336 sc.n a (fun m μ => min (a m μ) θ) =
      sumIntegralDef sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) := by
  have hm : ∀ m, Measurable (a m) := J.convex_measure_eq_lem_2594.1
  have h1 := J.le_one
  have hs := J.supp
  have hmb : ∀ m, Measurable fun μ => min (a m μ) θ := fun m => (hm m).min measurable_const
  have hb1 : ∀ m μ, min (a m μ) θ ≤ 1 := fun m μ => (min_le_left _ _).trans (h1 m μ)
  have hbs : ∀ m μ, min (a m μ) θ ≠ 0 → 1 < μ ∧ μ < sc.lo := fun m μ h =>
    hs m μ fun h0 => h (by simp [h0])
  unfold zmodDef_336 sumIntegralDef
  beta_reduce
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h_eq_hyp_1640 := ConvexMeasureNs422.integrable_eq_of_measurable_lem_8 hm hm h1 h1 hs m
  have h_eq_hyp_4316 := ConvexMeasureNs422.integrable_eq_of_measurable_lem_8 hmb hmb hb1 hb1 hbs m
  have h_eq_hyp_8566 := ConvexMeasureNs422.integrable_eq_of_measurable_lem_8 hm hmb h1 hb1 hs m
  have core_arithmetic_le_lem_2850 : Integrable (fun μ : ℝ => (a m μ : ℝ) * a m μ / μ + ((min (a m μ) θ : ℝ≥0) : ℝ) * (min (a m μ) θ : ℝ≥0) / μ)
      (volume.restrict (Set.Ioi 0)) := h_eq_hyp_1640.add h_eq_hyp_4316
  have core_arithmetic_le_lem_3670 : Integrable (fun μ : ℝ => 2 * ((a m μ : ℝ) * (min (a m μ) θ : ℝ≥0) / μ))
      (volume.restrict (Set.Ioi 0)) := h_eq_hyp_8566.const_mul 2
  rw [← integral_add h_eq_hyp_1640 h_eq_hyp_4316, ← integral_const_mul, ← integral_sub core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  rcases le_total (a m μ) θ with h | h
  · simp only [min_eq_left h, tsub_eq_zero_of_le h, NNReal.coe_zero]
    ring
  · simp only [min_eq_right h, NNReal.coe_sub h]
    ring

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs518
