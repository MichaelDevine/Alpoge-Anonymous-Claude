module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem convex_measure_prop_of_log_inj_lem_28 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)]
    (ha : e.MatrixLinearNs364 a q) (matrix_linear_eq_lem_2406 : a ≤ 2) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (wi : ℤ) {t : ℝ≥0}
    {R' : ℕ} {y : ConvexMeasureNs1988 w (Box q)} {R₁ D₁ h_step_hyp_28310 z S S₁ h_step_hyp_30626 : ℝ} (hr : PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626)
    (hqa : ∀ α, Real.log (e.matrix_linear_prop_lem_860 a q α) ≤ z) (hz : 1 ≤ z) (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hσ1 : 1 ≤ Fintype.card σ)
    (hR : R₁ + 300 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁) (hD : D₁ + 10 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9)
    (h : WittSubspaceNs42 (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => e.IsLogNeZeroPred (ν v) y) R₁ D₁ h_step_hyp_28310) :
    WittSubspaceNs42 (e.injDef_16 hν wi t R' ha y) (R₁ + 300 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D₁ + 10 * S₁ ^ 6 * Real.log S) (h_step_hyp_28310 + 20 * h_step_hyp_30626) := by
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.prop_fld_2148
  have h_le_hyp_12680 : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS₁
  have h_le_hyp_11772 : 1 ≤ S₁ * h_step_hyp_30626 := by
    have := hr.prop_fld_1112
    rw [div_le_iff₀ h_le_hyp_12680] at this
    linarith
  have prop_fld_1244 : 0 < h_step_hyp_30626 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have h_log_hyp_372 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.prop_fld_1016])
  have h_log_le_hyp_826 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_le_hyp_12680]
    linarith [Real.exp_one_lt_d9]
  set sg := Real.sqrt (Fintype.card σ * z) with hsg
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ1
  have h_card_le_hyp_332 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  have hsq : sg ^ 2 = (Fintype.card σ : ℝ) * z := Real.sq_sqrt (by linarith)
  have h_le_hyp_14300 : 1 ≤ sg := Real.one_le_sqrt.mpr h_card_le_hyp_332
  have h_le_hyp_10846 : sg ≤ S₁ := by nlinarith
  have diff_on_diff_exists_lem_8 : Real.log (sg / h_step_hyp_30626) ≤ 2 * Real.log S₁ := by
    have h1 : sg / h_step_hyp_30626 ≤ S₁ * S₁ := by
      rw [div_le_iff₀ prop_fld_1244]
      nlinarith
    calc Real.log (sg / h_step_hyp_30626) ≤ Real.log (S₁ * S₁) :=
          Real.log_le_log (div_pos (by linarith) prop_fld_1244) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_mul h_le_hyp_12680.ne' h_le_hyp_12680.ne']; ring
  have hg : 20 * ((1 : ℝ≥0) : ℝ) * sg * (1 + Real.log (sg / h_step_hyp_30626)) + 1 ≤ 60 * sg * Real.log S₁ + 1 := by
    rw [NNReal.coe_one, mul_one]
    nlinarith
  have polynomial_rings_eq_lem_5442 : 1 ≤ sg * Real.log S₁ := by nlinarith
  have hcard : Real.log (Fintype.card (Box (e.matrix_linear_prop_lem_860 a q))) ≤ sg ^ 2 := by
    rw [hsq, Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_prod fun α _ => by exact_mod_cast (NeZero.ne (e.matrix_linear_prop_lem_860 a q α))]
    calc ∑ α, Real.log (e.matrix_linear_prop_lem_860 a q α : ℝ) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hqa α
      _ = (Fintype.card σ : ℝ) * z := by simp [Finset.sum_const, Finset.card_univ]
  have h_step_hyp_1538 : ∀ {Φ : Type} [Fintype Φ] (φ : Box (e.matrix_linear_prop_lem_860 a q) → Φ) (X : towerBound → Box (e.matrix_linear_prop_lem_860 a q)), MatrixLinearNs1134 X →
      H (fun o => φ (X o)) ≤ sg ^ 2 := fun φ X hX =>
    (PlacedTensorLiouville.MatrixLinearNs370.log_card_sum_le_lem_82 hX.1 fun ω ω' h => by rw [h]).trans
      ((AnalyticZeroFree.log_card_sum_le_lem_20 hX.1).trans hcard)
  have hρ : ((1 : ℝ≥0) : ℝ) ≤ S₁ := by rw [NNReal.coe_one]; linarith
  set g := 20 * ((1 : ℝ≥0) : ℝ) * sg * (1 + Real.log (sg / h_step_hyp_30626)) + 1 with h_step_hyp_50890
  have h_log_le_hyp_1052 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h1 := convex_measure_prop_lem_496 (e.convex_measure_prop_lem_310 ha wi) h
  have h2 := log_prop_lem_42 hr 1 hρ (e.convexMeasureDef_816 a wi) h_le_hyp_14300 h_le_hyp_10846 (h_step_hyp_1538 _) (by linarith) (by linarith) h1
  have h3 := log_prop_lem_42 hr 1 hρ e.convexMeasureDef_64 h_le_hyp_14300 h_le_hyp_10846 (h_step_hyp_1538 _) (by linarith) (by linarith) h2
  have h4 := log_prop_lem_42 hr 1 hρ e.polynomialRingsDef_204 h_le_hyp_14300 h_le_hyp_10846 (h_step_hyp_1538 _) (by linarith) (by linarith) h3
  have h5 := log_prop_of_card_lem_4 hr 1 hρ h_le_hyp_14300 h_le_hyp_10846 hcard (by linarith) (by linarith) (by linarith) h4
  refine witt_subspace_prop_lem_1006 h5 (by linarith) (by linarith) ?_
  rw [NNReal.coe_one]
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734
