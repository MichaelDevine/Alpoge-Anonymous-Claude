module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace AnalyticZeroFree

theorem log_le_lem_460 {S L l a lq k R : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (h_finrank_le_hyp_28 : L ^ 40 ≤ S) (hl : S ^ 60 ≤ l)
    (h_log_le_hyp_950 : Real.log l ≤ L) (ha0 : 0 ≤ a) (ha : a ≤ 4 * S ^ (-(1 / 2) : ℝ)) (polynomial_rings_eq_lem_1442 : 0 ≤ lq)
    (hq : lq ≤ S ^ (1 / 4 : ℝ)) (prop_fld_1940 : 3 ≤ k) (h_lt_hyp_880 : k ≤ L ^ 2) (hR1 : 1 ≤ R) (hR : R ≤ 100 * l * L ^ 2 + 4) :
    (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) + 2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) /
      (k * l) ≤ l * L ^ 40 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have h_step_hyp_18126 : S ≤ l := le_trans (le_self_pow₀ hS1 (by norm_num)) hl
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have h_le_hyp_4022 : 0 < L := by linarith
  have core_arithmetic_exists_lem_758 : 0 < k := by linarith
  have h_step_hyp_14068 : 0 < R := by linarith
  have h_step_hyp_27294 : S ^ (1 / 4 : ℝ) ≤ S := by
    have h := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    simpa using h
  have hneg : S ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  have mvpoly_poly_tot_deg_le_lem_206 : S ^ (1 / 4 : ℝ) * S ^ (-(1 / 2) : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hS0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  have hq4 : 0 ≤ S ^ (1 / 4 : ℝ) := Real.rpow_nonneg hS0.le _
  have h_eq_hyp_322 : lq * (l * a + 4) ≤ 8 * l := by
    have h1 : lq * a ≤ 4 := by
      calc lq * a ≤ S ^ (1 / 4 : ℝ) * (4 * S ^ (-(1 / 2) : ℝ)) := mul_le_mul hq ha ha0 hq4
        _ = 4 * (S ^ (1 / 4 : ℝ) * S ^ (-(1 / 2) : ℝ)) := by ring
        _ ≤ 4 := by linarith
    have h2 : lq ≤ l := by linarith
    nlinarith
  have ha4 : a ≤ 4 := by linarith
  have h_lt_hyp_74 : 4 ≤ l := by linarith
  have hsum : l + l * a + 4 ≤ 6 * l := by nlinarith
  have h_ne_zero_hyp_1368 : 0 ≤ l * a + 4 := by positivity
  have val_fld_5822 : lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) ≤ 960 * k ^ 2 * l ^ 2 := by
    have e : lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) =
        20 * k ^ 2 * (lq * (l * a + 4)) * (l + l * a + 4) := by ring
    rw [e]
    calc 20 * k ^ 2 * (lq * (l * a + 4)) * (l + l * a + 4) ≤ 20 * k ^ 2 * (8 * l) * (6 * l) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_eq_hyp_322 (by positivity)) hsum (by positivity)
            (by positivity)
      _ = 960 * k ^ 2 * l ^ 2 := by ring
  have core_arithmetic_eq_lem_1694 : k ^ 2 ≤ L ^ 4 := by
    calc k ^ 2 ≤ (L ^ 2) ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_758.le h_lt_hyp_880 2
      _ = L ^ 4 := by ring
  have hL2 : 4 ≤ L ^ 2 := by nlinarith
  have h_step_hyp_45838 : 16 ≤ l * L ^ 2 := by nlinarith
  have hR' : R ≤ 104 * l * L ^ 2 := by nlinarith
  have h_le_hyp_668 : R ^ 2 ≤ 10816 * l ^ 2 * L ^ 4 := by
    calc R ^ 2 ≤ (104 * l * L ^ 2) ^ 2 := pow_le_pow_left₀ h_step_hyp_14068.le hR' 2
      _ = 10816 * l ^ 2 * L ^ 4 := by ring
  have val_fld_5750 : (416 : ℝ) ≤ L ^ 9 := by
    calc (416 : ℝ) ≤ 2 ^ 9 := by norm_num
      _ ≤ L ^ 9 := pow_le_pow_left₀ (by norm_num) hL 9
  have hX : 4 * k ^ 2 * R ≤ l * L ^ 15 := by
    calc 4 * k ^ 2 * R ≤ 4 * L ^ 4 * (104 * l * L ^ 2) :=
          mul_le_mul (by linarith) hR' h_step_hyp_14068.le (by positivity)
      _ = 416 * (l * L ^ 6) := by ring
      _ ≤ L ^ 9 * (l * L ^ 6) := mul_le_mul_of_nonneg_right val_fld_5750 (by positivity)
      _ = l * L ^ 15 := by ring
  have h_norm_lt_hyp_42 : 0 < 4 * k ^ 2 * R := by positivity
  have diff_on_diff_exists_lem_8 : Real.log (4 * k ^ 2 * R) ≤ 16 * L := by
    calc Real.log (4 * k ^ 2 * R) ≤ Real.log (l * L ^ 15) := Real.log_le_log h_norm_lt_hyp_42 hX
      _ = Real.log l + 15 * Real.log L := by
          rw [Real.log_mul h_ne_zero_hyp_608.ne' (by positivity), Real.log_pow]
          push_cast
          ring
      _ ≤ L + 15 * L := by
          have h := Real.log_le_sub_one_of_pos h_le_hyp_4022
          linarith
      _ = 16 * L := by ring
  have h_lt_hyp_160 : 9 ≤ k ^ 2 := by nlinarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (4 * k ^ 2 * R) := Real.log_nonneg (by nlinarith)
  have val_fld_6406 : 2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R) ≤ k * (346112000 * l ^ 2 * L ^ 9) := by
    calc 2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R) =
          2000 * k * k ^ 2 * R ^ 2 * Real.log (4 * k ^ 2 * R) := by ring
      _ ≤ 2000 * k * L ^ 4 * (10816 * l ^ 2 * L ^ 4) * (16 * L) := by gcongr
      _ = k * (346112000 * l ^ 2 * L ^ 9) := by ring
  have h_le_hyp_11432 : k ≤ L ^ 9 := le_trans h_lt_hyp_880 (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_le_hyp_14072 : 960 * k ^ 2 * l ^ 2 ≤ k * (960 * l ^ 2 * L ^ 9) := by
    calc 960 * k ^ 2 * l ^ 2 = k * (960 * l ^ 2 * k) := by ring
      _ ≤ k * (960 * l ^ 2 * L ^ 9) := by gcongr
  have h_le_hyp_2176 : (346112960 : ℝ) ≤ L ^ 31 := by
    calc (346112960 : ℝ) ≤ 2 ^ 31 := by norm_num
      _ ≤ L ^ 31 := pow_le_pow_left₀ (by norm_num) hL 31
  have hfin : k * (346112960 * l ^ 2 * L ^ 9) ≤ l * L ^ 40 * (k * l) := by
    calc k * (346112960 * l ^ 2 * L ^ 9) ≤ k * (L ^ 31 * l ^ 2 * L ^ 9) := by gcongr
      _ = l * L ^ 40 * (k * l) := by ring
  rw [div_le_iff₀ (by positivity)]
  linarith [val_fld_5822, val_fld_6406, h_le_hyp_14072, hfin]

end AnalyticZeroFree
