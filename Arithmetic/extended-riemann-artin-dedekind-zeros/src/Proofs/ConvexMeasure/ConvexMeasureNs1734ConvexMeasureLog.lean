module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure578
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasure428

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem convex_measure_prop_of_log_inj_lem_30 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {k : ℕ} (hk : 0 < k) {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {t : ℝ≥0} (ht : 1 ≤ t) {R' : ℕ} {y : ConvexMeasureNs1988 w (Box q)} {R D o z S S₁ h_step_hyp_30626 : ℝ}
    (hr : PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626) (hq : ∀ α, Real.log (q α) ≤ z) (hz : 1 ≤ z)
    (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hR : R ≤ S₁ / 2) (hD : D ≤ S / 10 ^ 10) (h : WittSubspaceNs42 y R D o)
    (hR' : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * h_step_hyp_30626) + 4 ≤ R')
    (X₀ : towerBound → Box q) (h_step_hyp_40824 : MatrixLinearNs1134 X₀) :
    ∃ (hasDerivDef_8 : Fin k → w.A.M.F) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (hasDerivDef_8 v) R'), (∀ v, w.A.ConvexMeasureReductionNs2 (hasDerivDef_8 v)) ∧
      (∀ v, w.d.D (hasDerivDef_8 v) ≤ t * (D + S₁ ^ 6 * Real.log S)) ∧
      (∀ v, dist (hasDerivDef_8 v) (t • (e.IsLogNeZeroPred (ν v) y).Y X₀) ≤ t * (o + 3 * h_step_hyp_30626) + 4) ∧
      ∀ pt : ℤ × ℤ, IsInjNeZeroPred ν pt →
        WittSubspaceNs42 (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R' fun v => e.IsLogNeZeroPred (ν v) y) (R' / t + o + 3 * h_step_hyp_30626 + 5 / t)
          (w.d.D ((injDef_72 hν hasDerivDef_8 R' hz).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) / (k * t)) (o + 3 * h_step_hyp_30626 + 10 / t) := by
  obtain ⟨hasDerivDef_8, hzI, hfin, h_step_hyp_24056, hdist, h_mem_hyp_2010⟩ := convex_measure_prop_of_inj_lem_6 hk hν ht (R₀ := R')
    (z := fun v => e.IsLogNeZeroPred (ν v) y) (fun v => log_sqrt_card_prop_lem e (ν v) hr hq hz hM hR hD h)
    (le_of_eq_of_le (by ring) hR') X₀ h_step_hyp_40824
  refine ⟨hasDerivDef_8, hzI, hfin, h_step_hyp_24056, hdist, fun pt matrix_linear_exists_lem_288 => ?_⟩
  have e1 : (R' : ℝ) / t + o + 3 * h_step_hyp_30626 + 5 / t = R' / t + (o + 3 * h_step_hyp_30626) + 5 / t := by ring
  rw [e1]
  exact h_mem_hyp_2010 pt matrix_linear_exists_lem_288

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734
