module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
namespace CoreArithmeticNs1298

theorem norm_le_of_poly_log_height_lem {c R PolynomialRingsNs748 N : ℝ} {d Ω t q CoreArithmeticNs3878 : ℕ} (hc : 1 ≤ c) (hd : (d : ℝ) ≤ c) (hR : 1 ≤ R) (h_le_hyp_3060 : 1 ≤ PolynomialRingsNs748)
    (hN : 0 < N) (ht : c * PolynomialRingsNs748 ≤ t) (ht' : (t : ℝ) < c * PolynomialRingsNs748 + 1) (h_card_eq_hyp_62 : 2 * t < Ω) (hq : 0 < q)
    (h_exists_hyp_264 : 0 < CoreArithmeticNs3878) :
    (d : ℝ) * ⌊c ^ 3 * R * CoreArithmeticNs3878⌋₊ / q + 2 * c ^ 4 * R * (Ω + t + 1) / CoreArithmeticNs3878 +
        (1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N)) ≤
      10 * c ^ 5 * (R * CoreArithmeticNs3878 / q + R * ((Ω : ℝ) + PolynomialRingsNs748) / CoreArithmeticNs3878 + PolynomialRingsNs748 / Ω) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have h_step_hyp_14068 : (0 : ℝ) < R := by linarith
  have h_le_hyp_5574 : (0 : ℝ) < PolynomialRingsNs748 := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h_eq_hyp_1918 : (0 : ℝ) < CoreArithmeticNs3878 := by exact_mod_cast h_exists_hyp_264
  have h_lt_hyp_642 : (2 : ℝ) * t < Ω := by exact_mod_cast h_card_eq_hyp_62
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h_ne_zero_hyp_572 : (0 : ℝ) < Ω := by linarith
  have h_eq_hyp_1426 : c ^ 4 ≤ c ^ 5 := pow_le_pow_right₀ hc (by norm_num)
  have norm_le_lem_26 : c ^ 2 ≤ c ^ 5 := pow_le_pow_right₀ hc (by norm_num)
  have h_eq_hyp_3754 : (0 : ℝ) < c ^ 5 := pow_pos hc0 5
  have h_le_hyp_200 : 1 ≤ c * PolynomialRingsNs748 := by nlinarith
  have h1 : (d : ℝ) * ⌊c ^ 3 * R * CoreArithmeticNs3878⌋₊ / q ≤ 10 * c ^ 5 * (R * CoreArithmeticNs3878 / q) := by
    rw [show 10 * c ^ 5 * (R * CoreArithmeticNs3878 / q) = 10 * c ^ 5 * (R * CoreArithmeticNs3878) / q by ring]
    gcongr ?_ / _
    have hfl : (⌊c ^ 3 * R * CoreArithmeticNs3878⌋₊ : ℝ) ≤ c ^ 3 * R * CoreArithmeticNs3878 := Nat.floor_le (by positivity)
    have h_step_hyp_34740 : (0 : ℝ) < R * CoreArithmeticNs3878 := mul_pos h_step_hyp_14068 h_eq_hyp_1918
    calc (d : ℝ) * ⌊c ^ 3 * R * CoreArithmeticNs3878⌋₊ ≤ c * (c ^ 3 * R * CoreArithmeticNs3878) :=
          mul_le_mul hd hfl (Nat.cast_nonneg _) hc0.le
      _ = c ^ 4 * (R * CoreArithmeticNs3878) := by ring
      _ ≤ 10 * c ^ 5 * (R * CoreArithmeticNs3878) := mul_le_mul_of_nonneg_right (by linarith) h_step_hyp_34740.le
  have h2 : 2 * c ^ 4 * R * (Ω + t + 1) / CoreArithmeticNs3878 ≤ 10 * c ^ 5 * (R * ((Ω : ℝ) + PolynomialRingsNs748) / CoreArithmeticNs3878) := by
    rw [show 10 * c ^ 5 * (R * ((Ω : ℝ) + PolynomialRingsNs748) / CoreArithmeticNs3878) = 10 * c ^ 5 * R * ((Ω : ℝ) + PolynomialRingsNs748) / CoreArithmeticNs3878 by ring]
    gcongr ?_ / _
    have hA : (Ω : ℝ) + t + 1 ≤ c * (Ω + 3 * PolynomialRingsNs748) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) h_ne_zero_hyp_572.le]
    have hB : (0 : ℝ) ≤ c ^ 5 * R * (8 * Ω + 4 * PolynomialRingsNs748) := by positivity
    calc 2 * c ^ 4 * R * ((Ω : ℝ) + t + 1) ≤ 2 * c ^ 4 * R * (c * (Ω + 3 * PolynomialRingsNs748)) := by gcongr
      _ = 2 * c ^ 5 * R * (Ω + 3 * PolynomialRingsNs748) := by ring
      _ ≤ 10 * c ^ 5 * R * ((Ω : ℝ) + PolynomialRingsNs748) := by nlinarith [hB]
  have h3 : 1 - (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) ≤
      10 * c ^ 5 * (PolynomialRingsNs748 / Ω) := by
    have hpos : (0 : ℝ) < Ω + 2 * t := by linarith
    have ha : (0 : ℝ) < ((Ω : ℝ) + 2 * t) ^ d / N := by positivity
    have hs : ((Ω : ℝ) - 2 * t) ^ d / N ≤ (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) := Nat.le_ceil _
    have hx : (1 : ℝ) + -(4 * t / ((Ω : ℝ) + 2 * t)) = ((Ω : ℝ) - 2 * t) / ((Ω : ℝ) + 2 * t) := by
      rw [eq_div_iff hpos.ne', add_mul, neg_mul, div_mul_cancel₀ _ hpos.ne']
      ring
    have h_eq_hyp_4880 : ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) =
        (1 + -(4 * t / ((Ω : ℝ) + 2 * t))) ^ d := by
      rw [hx, div_pow, div_div_div_cancel_right₀ hN.ne']
    have matrix_linear_eq_zero_lem_508 : (-2 : ℝ) ≤ -(4 * t / ((Ω : ℝ) + 2 * t)) := by
      rw [neg_le_neg_iff, div_le_iff₀ hpos]
      linarith
    have hb := one_add_mul_le_pow matrix_linear_eq_zero_lem_508 d
    have hsa : 1 + (d : ℝ) * -(4 * t / ((Ω : ℝ) + 2 * t)) ≤
        (⌈((Ω : ℝ) - 2 * t) ^ d / N⌉₊ : ℝ) / (((Ω : ℝ) + 2 * t) ^ d / N) := by
      calc _ ≤ _ := hb
        _ = ((Ω : ℝ) - 2 * t) ^ d / N / (((Ω : ℝ) + 2 * t) ^ d / N) := h_eq_hyp_4880.symm
        _ ≤ _ := by gcongr
    rw [mul_neg] at hsa
    have h4 : 4 * t / ((Ω : ℝ) + 2 * t) * Ω ≤ 4 * t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    have hdt : (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) ≤ 8 * c ^ 2 * PolynomialRingsNs748 / Ω := by
      rw [le_div_iff₀ h_ne_zero_hyp_572]
      have hc1 : c * 1 ≤ c * (c * PolynomialRingsNs748) := mul_le_mul_of_nonneg_left h_le_hyp_200 hc0.le
      have hct : c * t ≤ c * (c * PolynomialRingsNs748 + 1) := mul_le_mul_of_nonneg_left ht'.le hc0.le
      calc (d : ℝ) * (4 * t / ((Ω : ℝ) + 2 * t)) * Ω = d * (4 * t / ((Ω : ℝ) + 2 * t) * Ω) := by ring
        _ ≤ c * (4 * t) := mul_le_mul hd h4 (by positivity) hc0.le
        _ ≤ 8 * c ^ 2 * PolynomialRingsNs748 := by nlinarith
    have hfin : 8 * c ^ 2 * PolynomialRingsNs748 / Ω ≤ 10 * c ^ 5 * (PolynomialRingsNs748 / Ω) := by
      rw [show 10 * c ^ 5 * (PolynomialRingsNs748 / Ω) = 10 * c ^ 5 * PolynomialRingsNs748 / Ω by ring]
      gcongr ?_ / _
      nlinarith [mul_le_mul_of_nonneg_right norm_le_lem_26 h_le_hyp_5574.le]
    linarith
  calc _ ≤ 10 * c ^ 5 * (R * CoreArithmeticNs3878 / q) + 10 * c ^ 5 * (R * ((Ω : ℝ) + PolynomialRingsNs748) / CoreArithmeticNs3878) +
        10 * c ^ 5 * (PolynomialRingsNs748 / Ω) := by linarith
    _ = _ := by ring

theorem core_arithmetic_le_lem_3116 {c R PolynomialRingsNs748 : ℝ} {Ω t q CoreArithmeticNs3878 : ℕ} (hc : 1 ≤ c) (hR : 0 ≤ R) (h_le_hyp_3060 : 1 ≤ PolynomialRingsNs748)
    (ht' : (t : ℝ) < c * PolynomialRingsNs748 + 1) (h_step_hyp_61992 : 1 ≤ Ω) (h_card_eq_hyp_62 : Ω ≤ 2 * t) (hq : 0 < q) (h_exists_hyp_264 : 0 < CoreArithmeticNs3878) :
    1 ≤ 10 * c ^ 5 * (R * CoreArithmeticNs3878 / q + R * ((Ω : ℝ) + PolynomialRingsNs748) / CoreArithmeticNs3878 + PolynomialRingsNs748 / Ω) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have h_le_hyp_5574 : (0 : ℝ) < PolynomialRingsNs748 := by linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h_eq_hyp_1918 : (0 : ℝ) < CoreArithmeticNs3878 := by exact_mod_cast h_exists_hyp_264
  have h_ne_zero_hyp_572 : (0 : ℝ) < Ω := by exact_mod_cast h_step_hyp_61992
  have h_step_hyp_31450 : (Ω : ℝ) ≤ 2 * t := by exact_mod_cast h_card_eq_hyp_62
  have h_le_hyp_200 : 1 ≤ c * PolynomialRingsNs748 := by nlinarith
  have h_eq_hyp_3754 : c ≤ c ^ 5 := by simpa using pow_le_pow_right₀ hc (show 1 ≤ 5 by norm_num)
  have h_le_hyp_2302 : c * PolynomialRingsNs748 ≤ c ^ 5 * PolynomialRingsNs748 := mul_le_mul_of_nonneg_right h_eq_hyp_3754 h_le_hyp_5574.le
  have h_le_hyp_9124 : (Ω : ℝ) ≤ 10 * c ^ 5 * PolynomialRingsNs748 := by linarith
  have h_eq_hyp_1326 : 1 ≤ 10 * c ^ 5 * (PolynomialRingsNs748 / Ω) := by
    rw [show 10 * c ^ 5 * (PolynomialRingsNs748 / Ω) = 10 * c ^ 5 * PolynomialRingsNs748 / Ω by ring, le_div_iff₀ h_ne_zero_hyp_572]
    linarith
  have hA : (0 : ℝ) ≤ R * CoreArithmeticNs3878 / q := by positivity
  have hB : (0 : ℝ) ≤ R * ((Ω : ℝ) + PolynomialRingsNs748) / CoreArithmeticNs3878 := by positivity
  calc (1 : ℝ) ≤ 10 * c ^ 5 * (PolynomialRingsNs748 / Ω) := h_eq_hyp_1326
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end CoreArithmeticNs1298
end AnalyticZeroFree.Field
