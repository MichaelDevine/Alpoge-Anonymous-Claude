module
public import Proofs.AbelianHeights.CorollariesCoprimeSeparableCoeff

@[expose] public section

namespace Corollaries

open Real WeierstrassCurve

private theorem log_le_lem_234 (A B : ℤ) : Real.log 2 ≤ logAbsDef A B :=
  Real.log_le_log (by norm_num) (le_max_right _ _)

private theorem inf_place_log_prop_of_sum_lem (S : Finset ℕ) : 0 ≤ ∑ p ∈ S, Real.log p :=
  Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p

private theorem log_sum_le_lem_206 {c : ℝ}
    (hc : IsLogHeightLogSumNeZeroPred c) {A B : ℤ} (hd : wittSubspaceDef_222 A B ≠ 0) (S : Finset ℕ)
    (Q : WittSubspaceStruct44 A B) (hQ : IsAbsPropPred28 S Q) :
    Q.naiveHeight ≤ c * (1 + logAbsDef A B + ∑ p ∈ S, Real.log p) := by
  cases Q with
  | zero => exact hQ.elim
  | some x y h =>
    have h_zmod_eq_hyp_14 : y ^ 2 = x ^ 3 + A * x + B := by
      have h1 := (Affine.equation_iff x y).mp h.1
      simpa [abelianHeightsDef_798] using h1
    rw [Affine.Point.naiveHeight_eq_logHeight₁]
    simpa [Affine.Point.xRep] using hc A B hd S x y h_zmod_eq_hyp_14 hQ

theorem abelian_heights_eq_lem_2322 : IsAbelianHeightsEqPred114 := by
  intro c D hH h_step_hyp_44120 hSup h_step_hyp_40504 A B hd hR P hP S n hn
  obtain ⟨hD0, hL⟩ := h_step_hyp_40504
  have hD : (0 : ℝ) < D := one_div_pos.mp hD0
  set J := logAbsDef A B
  set s := ∑ p ∈ S, Real.log p
  have h_coeff_eq_hyp_4 : Real.log 2 ≤ J := log_le_lem_234 A B
  have diff_on_diff_exists_lem_8 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h_lt_hyp_1246 : (2 : ℝ) / 3 < J := lt_of_lt_of_le diff_on_diff_exists_lem_8 h_coeff_eq_hyp_4
  have matrix_eq_zero_lem_168 : 0 < J := by linarith
  have hs : 0 ≤ s := inf_place_log_prop_of_sum_lem S
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hX : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have h_dvd_hyp_98 : ((abelianHeightsDef_22 : ℕ) : ℝ) = 8 := by norm_num [abelianHeightsDef_22]
  have h_step_hyp_34564 : logHeightDef_4 (n • P) = (n : ℝ) ^ 2 * logHeightDef_4 P := hH.2.1 A B hd P n
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 1 / (D : ℝ) * J ≤ logHeightDef_4 P := hL A B hd hR P hP
  have h_eq_hyp_3334 : logHeightDef_4 (n • P) ≤ (n • P).naiveHeight + 8 * J := by
    have := (abs_le.mp (h_step_hyp_44120 A B hd (n • P))).2
    rw [h_dvd_hyp_98] at this
    linarith
  have h_eq_hyp_6652 := log_sum_le_lem_206 hSup hd S (n • P) hn
  have h3 : (n : ℝ) ^ 2 * (1 / (D : ℝ) * J) ≤ (n : ℝ) ^ 2 * logHeightDef_4 P :=
    mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 hX
  have h_eq_hyp_1326 : (n : ℝ) ^ 2 * J ≤ D * (2 * c * (1 + J + s) + 8 * J) := by
    have he : (n : ℝ) ^ 2 * (1 / (D : ℝ) * J) = (n : ℝ) ^ 2 * J / D := by
      field_simp
    rw [he, div_le_iff₀ hD] at h3
    nlinarith
  have h_eq_hyp_322 : 2 * c * (1 + J + s) + 8 * J ≤ (7 * c + 8) * (J + s) := by
    nlinarith [mul_nonneg hc hs, mul_le_mul_of_nonneg_left h_lt_hyp_1246.le hc]
  have hgoal : ((7 * c + 8 : ℝ)) * D * (1 + s / J) = (7 * c + 8) * D * (J + s) / J := by
    field_simp
  push_cast
  rw [h_dvd_hyp_98, hgoal, le_div_iff₀ matrix_eq_zero_lem_168]
  nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_322 hD.le]

end Corollaries
