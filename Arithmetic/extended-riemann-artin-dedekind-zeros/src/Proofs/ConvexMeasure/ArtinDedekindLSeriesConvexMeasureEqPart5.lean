module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesNormLe286
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureCard
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart6
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogLe988

@[expose] public section

namespace ArtinDedekindLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem convex_measure_eq_lem_5516 (h_coeff_eq_hyp_48 : AnalyticZeroFree.ConvexMeasureNs2038 sh) (hD : Nonempty (ConvexMeasureNs50 sh)) : ArtinGaloisNs2122 sh := by
  obtain ⟨D⟩ := hD
  intro K0
  obtain ⟨C1, val_fld_5610⟩ := has_sum_log_abs_le_lem h_coeff_eq_hyp_48 K0
  obtain ⟨ArtinGaloisNs674, val_fld_1540⟩ := D.norm_le_of_integral_lem
  refine ⟨120 * |C1| + |ArtinGaloisNs674| + 1, fun σ ξ hξ => ?_⟩
  have h_ne_zero_hyp_416 : 0 < ξ := by linarith
  set h : ℝ := ξ ^ (17 / 20 : ℝ) with h_step_hyp_23056
  have h_step_hyp_14892 : 1 ≤ h := Real.one_le_rpow hξ (by norm_num)
  have hh : 0 < h := by linarith
  have h_le_hyp_8678 : h ≤ ξ := by
    calc h ≤ ξ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
      _ = ξ := Real.rpow_one ξ
  set z : ℂ := 1 / (2 * Real.pi) * ∫ t : ℝ, D.cardSumDef_6 σ ξ h (2 + t * I) with hz
  set J : ℂ := 1 / (2 * Real.pi) * ∫ t : ℝ, D.cardSumDef_6 σ ξ h (3 / 5 + t * I) with matrix_eq_zero_lem_168
  have hP := D.has_sum_integral_eq_lem h_coeff_eq_hyp_48 σ h_ne_zero_hyp_416 hh
  have hP' : HasSum (fun pj : ℕ × ℕ => IsLogPrimeSumLePred10 sh σ pj * complexAnalyticDef_142 ξ h ((pj.1 : ℝ) ^ pj.2))
      z.re := by
    have := Complex.reCLM.hasSum hP
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at this
    exact this
  have hzJ : z = complexAnalyticDef_84 ξ h 1 / Fintype.card G + J := D.convex_measure_prop_of_card_integral_lem σ h_ne_zero_hyp_416 hh
  have h_le_hyp_302 : z.re = (ξ + h / 2) / Fintype.card G + J.re := by
    have e : complexAnalyticDef_84 ξ h 1 / (Fintype.card G : ℂ) =
        (((ξ + h / 2) / Fintype.card G : ℝ) : ℂ) := by
      rw [convex_measure_ne_zero_lem_146 hh.ne']
      push_cast
      ring
    rw [hzJ, Complex.add_re, e, Complex.ofReal_re]
  have hc := val_fld_5610 σ ξ h z.re hξ hh h_le_hyp_8678 hP'
  have hl := val_fld_1540 σ ξ h hξ hh h_le_hyp_8678
  have hG : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h5 : 0 ≤ ξ ^ (1 / 20 : ℝ) := Real.rpow_nonneg h_ne_zero_hyp_416.le _
  have diff_on_diff_exists_lem_8 : Real.log (2 + ξ) ≤ 60 * ξ ^ (1 / 20 : ℝ) := by
    have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 2 + ξ) (by norm_num : (0 : ℝ) < 1 / 20)
    have h2 : (2 + ξ) ^ (1 / 20 : ℝ) ≤ (3 * ξ) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h3 : (3 * ξ) ^ (1 / 20 : ℝ) = (3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ) :=
      Real.mul_rpow (by norm_num) h_ne_zero_hyp_416.le
    have h4 : (3 : ℝ) ^ (1 / 20 : ℝ) ≤ 3 := by
      calc (3 : ℝ) ^ (1 / 20 : ℝ) ≤ 3 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    have core_arithmetic_eq_lem_23628 : (3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ) / (1 / 20) =
        20 * ((3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ)) := by ring
    calc Real.log (2 + ξ) ≤ (2 + ξ) ^ (1 / 20 : ℝ) / (1 / 20) := h1
      _ ≤ (3 * ξ) ^ (1 / 20 : ℝ) / (1 / 20) := (div_le_div_iff_of_pos_right (by norm_num)).2 h2
      _ ≤ 60 * ξ ^ (1 / 20 : ℝ) := by
          rw [h3, core_arithmetic_eq_lem_23628]
          nlinarith [mul_le_mul_of_nonneg_right h4 h5]
  have e1 : h * ξ ^ (1 / 20 : ℝ) = ξ ^ (9 / 10 : ℝ) := by
    rw [h_step_hyp_23056, ← Real.rpow_add h_ne_zero_hyp_416]
    norm_num
  have e2 : ξ ^ (8 / 5 : ℝ) / h = ξ ^ (3 / 4 : ℝ) := by
    rw [h_step_hyp_23056, ← Real.rpow_sub h_ne_zero_hyp_416]
    norm_num
  have matrix_linear_eq_lem_9940 : ξ ^ (3 / 4 : ℝ) ≤ ξ ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
  have matrix_linear_eq_lem_662 : h ≤ ξ ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
  have hX : 0 ≤ ξ ^ (8 / 5 : ℝ) := Real.rpow_nonneg h_ne_zero_hyp_416.le _
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 + ξ) := Real.log_nonneg (by linarith)
  have mvpoly_poly_eq_lem_1986 : |IsLogPrimeSumLePred4 sh K0 σ ξ - z.re| ≤ 120 * |C1| * ξ ^ (9 / 10 : ℝ) := by
    calc |IsLogPrimeSumLePred4 sh K0 σ ξ - z.re| ≤ C1 * (h + 1) * Real.log (2 + ξ) := hc
      _ ≤ |C1| * (h + 1) * Real.log (2 + ξ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) (by linarith))
            h_log_le_hyp_998
      _ ≤ |C1| * (2 * h) * (60 * ξ ^ (1 / 20 : ℝ)) := by
          gcongr
          linarith
      _ = 120 * |C1| * ξ ^ (9 / 10 : ℝ) := by
          rw [← e1]
          ring
  have polynomial_rings_eq_lem_4406 : |z.re - ξ / Fintype.card G| ≤ ξ ^ (9 / 10 : ℝ) + |ArtinGaloisNs674| * ξ ^ (9 / 10 : ℝ) := by
    have matrix_linear_eq_lem_8308 : z.re - ξ / Fintype.card G = h / 2 / Fintype.card G + J.re := by
      rw [h_le_hyp_302]
      ring
    have core_arithmetic_eq_lem_18972 : |h / 2 / Fintype.card G| ≤ h := by
      rw [abs_of_nonneg (by positivity)]
      calc h / 2 / Fintype.card G ≤ h / 2 := div_le_self (by positivity) hG
        _ ≤ h := by linarith
    have h_eq_hyp_5750 : |J.re| ≤ |ArtinGaloisNs674| * ξ ^ (9 / 10 : ℝ) := by
      calc |J.re| ≤ ‖J‖ := Complex.abs_re_le_norm J
        _ ≤ ArtinGaloisNs674 * ξ ^ (8 / 5 : ℝ) / h := hl
        _ ≤ |ArtinGaloisNs674| * ξ ^ (8 / 5 : ℝ) / h :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self ArtinGaloisNs674) hX) hh.le
        _ = |ArtinGaloisNs674| * ξ ^ (3 / 4 : ℝ) := by rw [mul_div_assoc, e2]
        _ ≤ |ArtinGaloisNs674| * ξ ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 (abs_nonneg ArtinGaloisNs674)
    rw [matrix_linear_eq_lem_8308]
    calc |h / 2 / Fintype.card G + J.re| ≤ |h / 2 / Fintype.card G| + |J.re| := abs_add_le _ _
      _ ≤ ξ ^ (9 / 10 : ℝ) + |ArtinGaloisNs674| * ξ ^ (9 / 10 : ℝ) := add_le_add (core_arithmetic_eq_lem_18972.trans matrix_linear_eq_lem_662) h_eq_hyp_5750
  calc |IsLogPrimeSumLePred4 sh K0 σ ξ - ξ / Fintype.card G|
      ≤ |IsLogPrimeSumLePred4 sh K0 σ ξ - z.re| + |z.re - ξ / Fintype.card G| := abs_sub_le _ _ _
    _ ≤ 120 * |C1| * ξ ^ (9 / 10 : ℝ) + (ξ ^ (9 / 10 : ℝ) + |ArtinGaloisNs674| * ξ ^ (9 / 10 : ℝ)) :=
        add_le_add mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    _ = (120 * |C1| + |ArtinGaloisNs674| + 1) * ξ ^ (9 / 10 : ℝ) := by ring

end ArtinDedekindLSeries
