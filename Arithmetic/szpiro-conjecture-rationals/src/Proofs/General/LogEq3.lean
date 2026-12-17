module
public import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly7
public import Proofs.Analytic.ComplexAnalyticFilter3
public import Proofs.General.LogLe34
public import Proofs.PowerSeries.PowerSeriesComplexCoeff3
public import Proofs.Polynomial.PolyComplexAnalyticMem
public import Proofs.Matrix.MatrixComplexFinsetNeZero2
public import Proofs.Measure.MeasurableMeasureIntegralLe25
public import Proofs.PowerSeries.PowerSeriesComplexNormEq

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real

private lemma log_eq_lem_39 : Nat.log 2 auxDef_763 = 47 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num [auxDef_763]

private lemma aux_eq_lem_12796 : logDef_40 auxDef_763 = 186 := by
  rw [logDef_40, log_eq_lem_39]

theorem aux_lem_821 : complexLogDef_4 := by
  have hC : 1 ≤ auxDef_763 := by norm_num [auxDef_763]
  have h_step_27016 : complexLogDef_6 (logDef_40 auxDef_763) :=
    aux_lem_8793 auxDef_763 hC aux_lem_33516 aux_lem_4421
      aux_lem_30435 aux_lem_16813 aux_lem_25274 aux_lem_22263
  intro M w hM hw hinv m γ hγ
  have h := h_step_27016 M w hM hw hinv m γ hγ
  rw [aux_eq_lem_12796] at h
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have aux_sym_5417 : 0 ≤ log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ (M : ℝ) ^ 2 * log (2 * M) := mul_nonneg (by positivity) aux_sym_5417
  have : ((186 : ℕ) : ℝ) * (M : ℝ) ^ 2 * log (2 * M) ≤ 200 * (M : ℝ) ^ 2 * log (2 * M) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hsq
  linarith

end AuxNs3019
