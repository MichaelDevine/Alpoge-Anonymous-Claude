module

public import Proofs.WittSubspace.CoreArithmeticNs134LogPrimeLe

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

theorem log_le_lem_1558 {C : ℝ} (hC : 920 ≤ C) (k R H : ℕ) (hH : 1 ≤ k * R → 1 ≤ H) :
    200 * (((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) +
      720 * (((k : ℝ) * R) ^ 2 * Real.log (2 * H * ((k : ℝ) * R))) +
      10 * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ logDef_2 C k R H := by
  unfold logDef_2
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := log_le_lem_1010 H
  rcases Nat.eq_zero_or_pos (k * R) with h0 | hpos
  · have h_deriv_hyp_28 : (k : ℝ) * R = 0 := by exact_mod_cast h0
    have h3 : (k : ℝ) ^ 3 * R ^ 2 = k     * ((k : ℝ) * R) ^ 2 := by ring
    have hz : (k : ℝ) ^ 3 * R ^ 2 = 0     := by rw [h3, h_deriv_hyp_28]; ring
    have e : C * (k : ℝ) ^ 3 * R ^ 2 *    Real.log (2 * H) = C * ((k : ℝ) ^ 3 * R ^ 2) * Real.log (2 * H) := by ring
    rw [e, hz, h_deriv_hyp_28]
    simp
  · have h_le_hyp_14672 : (1 : ℝ) ≤ (k : ℝ) * R := by exact_mod_cast hpos
    have h_le_hyp_1782 : (1 : ℝ) ≤ H := by exact_mod_cast hH hpos
    have hk : (1 : ℝ) ≤ k := by
      have : 1 ≤ k := Nat.pos_of_ne_zero fun    h => by simp [h] at hpos
      exact_mod_cast this
    have val_fld_5822 : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have hsplit : Real.log (2 * H * ((k : ℝ)    * R)) = Real.log (2 * H) + Real.log ((k : ℝ) * R) :=
      Real.log_mul (by positivity) (by positivity)
    have hle : Real.log ((k : ℝ) * R) ≤ Real.log (2 * ((k : ℝ) * R)) :=
      Real.log_le_log (by positivity) (by linarith)
    have core_arithmetic_eq_lem_1694 : ((k : ℝ) * R) ^ 2 * Real.log (2 * H) ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
      have : ((k : ℝ) * R) ^ 2 = k ^ 2 * R ^    2 := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ hL
      have : (0 : ℝ) ≤ k ^ 2 * R ^ 2 := by positivity
      nlinarith
    have val_fld_5644 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by positivity
    have val_fld_6406 : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * ((k : ℝ) * R)) ≤
        ((k : ℝ) * R) ^ 2 * Real.log (2 * H)    + ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) := by
      rw [hsplit, mul_add]
      have := mul_le_mul_of_nonneg_left hle     (by positivity : (0 : ℝ) ≤ ((k : ℝ) * R) ^ 2)
      linarith
    have e1 : 920 * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ C * ((k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H)) :=
      mul_le_mul_of_nonneg_right hC val_fld_5644
    have e2 : 920 * (((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) ≤
        C * (((k : ℝ) * R) ^ 2 * Real.log (2    * ((k : ℝ) * R))) := mul_le_mul_of_nonneg_right hC val_fld_5822
    have matrix_linear_eq_lem_9940 : (2 * (k : ℝ) * R) = 2 * ((k : ℝ) * R) := by ring
    rw [matrix_linear_eq_lem_9940]
    nlinarith

end AnalyticZeroFree.CoreArithmeticNs134
