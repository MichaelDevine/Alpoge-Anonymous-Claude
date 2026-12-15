module

public import Proofs.CoreArithmetic.ConductorCountCoprimeEqZero

@[expose] public section

namespace Corollaries.ConductorCount

open Real

private theorem core_arithmetic_le_lem_1776 (f : ℕ → ℤ → ℤ → ℕ) : wittSubspaceDef_632 f 1 = 1 := by
  simp [wittSubspaceDef_632, sumDef_338, wittSubspaceDef_884, wittSubspaceDef_886]

private theorem core_arithmetic_le_lem_1892 {x : ℝ} (hx : 2 ≤ x) : x ^ (-(5 : ℝ) / 36) ≤ 23 / 25 := by
  have hx0 : 0 < x := by linarith
  refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 36 ≠ 0)).1 ?_
  rw [← rpow_mul_natCast hx0.le]
  norm_num
  exact (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 5)).trans (by norm_num)

theorem core_arithmetic_eq_lem_23092 : IsCoreArithmeticEqPred1732 := by
  intro hc f p hp
  obtain ⟨hc1, hk, hb, h0⟩ := hc f p hp
  have hp2 : (2 : ℝ) ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hp1 : (1 : ℝ) < p := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hsum : Summable (wittSubspaceDef_638 f p) := by
    refine .of_nonneg_of_le (fun k ↦ (hb k).1) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity)
        (rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num : -(1 : ℝ) / 6 < 0))).mul_left
        ((p : ℝ) ^ 12))
    rw [← rpow_mul_natCast hp0.le]
    convert (hb k).2 using 3
    ring
  refine ⟨?_, hsum.tsum_pos (fun k ↦ (hb k).1) 0 h0, fun E ↦ ?_⟩
  · rw [← hasSum_nat_add_iff' 2]
    simpa [Finset.sum_range_succ, core_arithmetic_le_lem_1776, hc1, hk, sumDef_318] using hsum.hasSum
  set r : ℝ := (p : ℝ) ^ (-(5 : ℝ) / 36) with hr
  have deriv_coeff_nat_deg_le_lem_6 (e : ℕ) : ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) = p ^ ((e : ℝ) / 36) := by
    rw [← rpow_natCast, ← rpow_mul hp0.le]
    ring_nf
  have core_arithmetic_eq_of_has_deriv_lem_2 (e : ℕ) : (p : ℝ) ^ 13 * r ^ e = p ^ (13 - 5 * (e : ℝ) / 36) := by
    rw [hr, ← rpow_mul_natCast hp0.le, ← rpow_natCast, ← rpow_add hp0]
    ring_nf
  have h_abs_hyp_36 (e : ℕ) :
      |wittSubspaceDef_632 f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤ p ^ 13 * r ^ e := by
    rw [deriv_coeff_nat_deg_le_lem_6, core_arithmetic_eq_of_has_deriv_lem_2]
    match e with
    | 0 =>
      rw [pow_zero, core_arithmetic_le_lem_1776, abs_one, one_mul]
      exact rpow_le_rpow_of_exponent_le hp1.le (by norm_num)
    | 1 =>
      rw [pow_one, hc1, abs_neg, abs_one, one_mul]
      exact rpow_le_rpow_of_exponent_le hp1.le (by norm_num)
    | k + 2 =>
      rw [hk, abs_of_nonneg (hb k).1]
      calc wittSubspaceDef_638 f p k * (p : ℝ) ^ (((k + 2 : ℕ) : ℝ) / 36)
          ≤ p ^ 12 * p ^ (-(k : ℝ) / 6) * p ^ (((k + 2 : ℕ) : ℝ) / 36) := by
            gcongr
            exact (hb k).2
        _ = p ^ (12 + -(k : ℝ) / 6 + ((k + 2 : ℕ) : ℝ) / 36) := by
            rw [rpow_add hp0, rpow_add hp0, rpow_ofNat]
        _ ≤ p ^ (13 - 5 * ((k + 2 : ℕ) : ℝ) / 36) :=
            rpow_le_rpow_of_exponent_le hp1.le (by push_cast; linarith)
  calc ∑ e ∈ Finset.range E, |wittSubspaceDef_632 f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36)
      ≤ ∑ e ∈ Finset.range E, (p : ℝ) ^ 13 * r ^ e := Finset.sum_le_sum fun e _ ↦ h_abs_hyp_36 e
    _ = p ^ 13 * ∑ e ∈ Finset.Ico 0 E, r ^ e := by rw [← Finset.mul_sum, Finset.range_eq_Ico]
    _ ≤ p ^ 13 * (r ^ 0 / (1 - r)) := by
      gcongr
      exact geom_sum_Ico_le_of_lt_one (by positivity) (by linarith [core_arithmetic_le_lem_1892 hp2])
    _ ≤ p ^ 13 * (25 / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [pow_zero, div_le_iff₀ (by linarith [core_arithmetic_le_lem_1892 hp2])]
      linarith [core_arithmetic_le_lem_1892 hp2]
    _ ≤ p ^ 17 := by rcases hp with rfl | rfl <;> norm_num

end Corollaries.ConductorCount
