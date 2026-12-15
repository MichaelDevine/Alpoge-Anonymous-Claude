module
public import Proofs.ConvexMeasure.ConvexMeasureNs756ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem log_le_lem_1360 {X : towerBound → Bool} (hX : Loc X) {p : ℝ} (hp : card_abs_prod_le_lem (fun o => X o = true) ≤ p) (hp2 : p ≤ 1 / 2) :
    H X ≤ p * Real.log (1 / p) + 2 * p := by
  have polynomial_rings_eq_lem_1442 : 0 ≤ card_abs_prod_le_lem (fun o => X o = true) := CombinatoricsGraphNs104.convex_measure_le_lem_3616 _
  have hp0 : 0 ≤ p := polynomial_rings_eq_lem_1442.trans hp
  have hf := log_card_ne_lem_2 hX false
  have hcg : (card_abs_prod_le_lem fun ω => X ω ≠ false) = card_abs_prod_le_lem (fun o => X o = true) := CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => by simp
  rw [hcg] at hf
  simp only [Fintype.card_bool, Nat.cast_ofNat] at hf
  have hmono : Real.binEntropy (card_abs_prod_le_lem fun o => X o = true) ≤ Real.binEntropy p :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨polynomial_rings_eq_lem_1442, by linarith⟩ ⟨hp0, by linarith⟩ hp
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_lt_d9
  have h_log_lt_hyp_18 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_ne_hyp_374 : 0 < 1 - p := by linarith
  have h_step_hyp_27254 : Real.binEntropy p ≤ p * Real.log (1 / p) + p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h1 := Real.negMulLog_le_one_sub_self h_ne_hyp_374.le
    have h2 : Real.negMulLog p = p * Real.log (1 / p) := by
      simp only [Real.negMulLog_def, one_div, Real.log_inv]; ring
    linarith
  have norm_le_lem_540 : (card_abs_prod_le_lem fun o => X o = true) * Real.log 2 ≤ p := by
    nlinarith [mul_le_mul_of_nonneg_right hp h_log_lt_hyp_18.le, mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170.le hp0]
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756
