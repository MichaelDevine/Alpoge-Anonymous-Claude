module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeSumLeLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1202

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem log_sum_le_of_card_lem (w : CombinatoricsGraphNs232) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (p : ι → w.A.M.F)
    (hp0 : ∀ i ∈ s, (p i).integrable_integral_eq_of_tendsto_lem = 0) {R δ : ℝ} (B e : ι → ℝ) (hp : ∀ i ∈ s, w.ConvexMeasureNs14 (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (ν : MatrixLinearNs110.ConvexMeasureNs w.A) :
    ∑ i ∈ s, zmodDef_96 ν (p i) - ∑ i ∈ s, B i - N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) -
        2 * (∑ i ∈ s, e i + 4 * N * δ) * logSumDef_12 ν ≤ zmodDef_96 ν (core_arithmetic_prop_lem_1546 s p) := by
  classical
  obtain ⟨v, core_arithmetic_eq_lem_15176, hdist, h_step_hyp_59662⟩ := sum_le_of_log_card_lem w s hs p hp0 B e hp hδ hδ1 hR rfl rfl
  have hD : 0 ≤ w.d.D v := w.d.convex_measure_eq_zero_lem_348 core_arithmetic_eq_lem_15176.fin
  have h1 := h_step_hyp_59662 ν
  rw [artin_galois_eq_lem_7050, Finset.sum_sub_distrib] at h1
  have primeSpectrumIdealPrimeDef := artin_galois_le_lem_3294 ν
  have h2 := (abs_le.mp (abs_le_lem_2020 ν v (core_arithmetic_prop_lem_1546 s p))).2
  have h3 := mul_le_mul_of_nonneg_right hdist primeSpectrumIdealPrimeDef
  have h_step_hyp_4904 : 0 ≤ ∑ i ∈ s, e i + 4 * N * δ := le_trans dist_nonneg hdist
  have h4 := mul_nonneg h_step_hyp_4904 primeSpectrumIdealPrimeDef
  nlinarith

end ArtinDedekindLSeries.ConvexMeasureNs1202

end
