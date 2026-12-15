module

public import Proofs.ArtinGalois.ArtinGaloisNs980ArtinGaloisLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs1772.CoreArithmeticNs3338


theorem core_arithmetic_le_lem_2640 {x K p r : ℝ} (hx : 1 ≤ x) (hK0 : 0 ≤ K) (hK : K ≤ x) (hpr : p + 2 ≤ r) :
    K * (x * x ^ p) ≤ x ^ r := by
  have hx0 : 0 < x := by linarith
  have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx0.le _
  calc K * (x * x ^ p) ≤ x * (x * x ^ p) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = x ^ (p + 2) := by rw [Real.rpow_add hx0, Real.rpow_two]; ring
    _ ≤ x ^ r := Real.rpow_le_rpow_of_exponent_le hx hpr

theorem core_arithmetic_le_lem_3148 {x p Z : ℝ} (hx : 1 ≤ x) (hp : 0 ≤ p) (IsConvexMeasureExistsPred82 : x ^ p ≤ Z) (k : ℕ) :
    x ^ (p * k) ≤ Z ^ k := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_mul_natCast hx0.le]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) IsConvexMeasureExistsPred82 k

theorem core_arithmetic_le_lem_3616 {τ T s : ℝ} (h_le_hyp_8702 : 0 ≤ τ) (hs0 : 0 < s) (hs1 : s ≤ 1 / 100) (h_sum_hyp_338 : s * T = 1)
    (hτ : τ ≤ s ^ 8) : AnalyticZeroFree.coreArithmeticDef_620 (2 * τ) T ≤ 4 * s ^ 2 := by
  have h_exp_le_hyp_78 : s ^ 8 ≤ s := pow_le_of_le_one hs0.le (by linarith) (by norm_num)
  have h12 : 2 * τ ≤ 1 / 2 := by nlinarith [pow_pos hs0 8]
  have h4 : 2 * τ ≤ (2 * s ^ 2) ^ 4 := by nlinarith [pow_pos hs0 8]
  have h_dvd_hyp_98 : s ^ 8 * T = s ^ 7 := by
    calc s ^ 8 * T = s ^ 7 * (s * T) := by ring
      _ = s ^ 7 := by rw [h_sum_hyp_338, mul_one]
  have val_fld_2864 : 0 ≤ T := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have h_lt_hyp_874 : s ^ 7 ≤ s ^ 4 := pow_le_pow_of_le_one hs0.le (by linarith) (by norm_num)
  have h2 : 2 * τ * T ≤ (2 * s ^ 2) ^ 2 := by
    have : τ * T ≤ s ^ 8 * T := mul_le_mul_of_nonneg_right hτ val_fld_2864
    nlinarith [pow_pos hs0 4]
  have := AnalyticZeroFree.Field.ArtinGaloisNs980.artin_galois_le_lem_1834 (by linarith) (by positivity) h12 h4 h2
  linarith

theorem core_arithmetic_eventually_lem_2 {x a k d : ℝ} (hx1 : 1 ≤ x) (ha : 0 ≤ a) (hk : 0 ≤ k) (core_arithmetic_exists_lem_828 : 0 ≤ d) (hdx : 8 * d ≤ x) :
    2 * (d * (x ^ ((a + 12) * k) + 2)) ≤ x ^ ((a + 12) * (k + 1)) := by
  have hx0 : 0 < x := by linarith
  have h_le_hyp_7686 : 1 ≤ x ^ ((a + 12) * k) := Real.one_le_rpow hx1 (mul_nonneg (by linarith) hk)
  have hsplit : x ^ ((a + 12) * (k + 1)) = x ^ ((a + 12) * k) * x ^ (a + 12) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hxa : x ≤ x ^ (a + 12) := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  rw [hsplit]
  have h_le_hyp_8290 : 0 ≤ x ^ ((a + 12) * k) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hxa h_le_hyp_8290, mul_nonneg (sub_nonneg.2 hdx) h_le_hyp_8290,
    mul_nonneg core_arithmetic_exists_lem_828 (sub_nonneg.2 h_le_hyp_7686), mul_nonneg core_arithmetic_exists_lem_828 h_le_hyp_8290]

theorem combinatorics_graph_le_lem_848 {x a d D f eT s : ℝ} (hx : 200000 ≤ x) (ha : 0 ≤ a) (hd : d ≤ x) (hD0 : 0 ≤ D) (hD : D ≤ x)
    (core_arithmetic_eq_zero_lem_46 : 0 ≤ f) (hf : f ≤ 4 * s ^ 2) (h_ideal_eq_hyp_18 : eT ≤ s ^ 2) (det_eq_lem_132 : s ^ 2 ≤ x ^ (-(8 * a + 240))) :
    20 * d * x ^ (-(20 * (a + 12))) + (D * (1000 * x ^ (-(20 * (a + 12))) + 1000 * f) + eT) ≤
      x ^ (-(2 * a + 20)) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have he₀ : 0 ≤ x ^ (-(20 * (a + 12))) := Real.rpow_nonneg hx0.le _
  have core_arithmetic_prop_lem_2620 : 1000 * x ^ (-(20 * (a + 12))) + 1000 * f ≤
      1000 * x ^ (-(20 * (a + 12))) + 4000 * x ^ (-(8 * a + 240)) := by linarith
  have hD' := mul_le_mul hD core_arithmetic_prop_lem_2620 (by linarith) hx0.le
  have hsx : s ^ 2 ≤ x * x ^ (-(8 * a + 240)) :=
    det_eq_lem_132.trans (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) hx1)
  have h_le_hyp_11598 : d * x ^ (-(20 * (a + 12))) ≤ x * x ^ (-(20 * (a + 12))) := mul_le_mul_of_nonneg_right hd he₀
  have t1 := core_arithmetic_le_lem_2640 hx1 (K := 2040) (p := -(20 * (a + 12))) (r := -(2 * a + 20)) (by norm_num)
    (by linarith) (by linarith)
  have t2 := core_arithmetic_le_lem_2640 hx1 (K := 8002) (p := -(8 * a + 240)) (r := -(2 * a + 20)) (by norm_num)
    (by linarith) (by linarith)
  linarith

theorem polynomial_rings_le_lem {x a d h artinGaloisDef_1328 R₀ Z : ℝ} (hx1 : 1 ≤ x) (ha : 0 ≤ a) (core_arithmetic_eq_lem_3242 : 1 ≤ d) (hdx : 8 * d ≤ x)
    (h_le_hyp_9648 : 100 ≤ Z) (hh : Z ^ 100 ≤ h) (h_step_hyp_54742 : x ≤ Z) (h_step_hyp_40126 : 0 ≤ artinGaloisDef_1328) (h_le_hyp_3178 : artinGaloisDef_1328 ≤ Z) (h_le_hyp_7686 : 1 ≤ R₀)
    (h_le_hyp_10916 : R₀ ≤ Z) (h_eq_hyp_1636 : x ^ (10 * a + 70) ≤ Z ^ 3) (h_step_hyp_29356 : x ^ (20 * (a + 12)) ≤ Z ^ 5) :
    d * (h * x ^ (-(10 * a + 79))) + artinGaloisDef_1328 * d * (d * (R₀ + 2)) * Real.log (2 * (d * (R₀ + 2)) / x ^ (-(20 * (a + 12))))
      ≤ h * x ^ (-(10 * a + 70)) := by
  have hx0 : 0 < x := by linarith
  have val_fld_588 : 1 ≤ Z := by linarith
  have h_step_hyp_26740 : 1 ≤ h := (one_le_pow₀ val_fld_588).trans hh
  have abs_sum_le_lem_246 : 0 < x ^ (-(10 * a + 70)) := Real.rpow_pos_of_pos hx0 _
  have h_step_hyp_47332 : x ^ (-(10 * a + 79)) = x ^ (-(10 * a + 70)) * x ^ (-9 : ℝ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have prop_fld_558 : d * x ^ (-9 : ℝ) ≤ 1 / 2 := by
    have h1 : x ^ (-9 : ℝ) ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have h2 : d * x⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx0]; linarith
    calc d * x ^ (-9 : ℝ) ≤ d * x⁻¹ := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ 1 / 2 := h2
  have h_step_hyp_33808 : 0 ≤ h * x ^ (-(10 * a + 70)) := mul_nonneg (by linarith) abs_sum_le_lem_246.le
  have h_lt_hyp_1576 : d * (h * x ^ (-(10 * a + 79))) ≤ h * x ^ (-(10 * a + 70)) / 2 := by
    rw [h_step_hyp_47332]
    calc d * (h * (x ^ (-(10 * a + 70)) * x ^ (-9 : ℝ)))
        = h * x ^ (-(10 * a + 70)) * (d * x ^ (-9 : ℝ)) := by ring
      _ ≤ h * x ^ (-(10 * a + 70)) * (1 / 2) := mul_le_mul_of_nonneg_left prop_fld_558 h_step_hyp_33808
      _ = h * x ^ (-(10 * a + 70)) / 2 := by ring
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = d * (R₀ + 2) := ⟨_, rfl⟩
  rw [← hS]
  have h_step_hyp_33460 : d ≤ Z := by linarith
  have val_fld_3972 : S ≤ 3 * Z ^ 2 := by
    rw [hS]
    calc d * (R₀ + 2) ≤ Z * (3 * Z) :=
          mul_le_mul h_step_hyp_33460 (by linarith) (by linarith) (by linarith)
      _ = 3 * Z ^ 2 := by ring
  have hS1 : 1 ≤ S := by rw [hS]; nlinarith
  have hy : 2 * S / x ^ (-(20 * (a + 12))) = 2 * S * x ^ (20 * (a + 12)) := by
    rw [Real.rpow_neg hx0.le, div_inv_eq_mul]
  have hP0 : 1 ≤ x ^ (20 * (a + 12)) := Real.one_le_rpow hx1 (by linarith)
  have hy1 : 1 ≤ 2 * S * x ^ (20 * (a + 12)) := by nlinarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * S / x ^ (-(20 * (a + 12)))) := by rw [hy]; exact Real.log_nonneg hy1
  have h_log_card_le_hyp_24 : Real.log (2 * S / x ^ (-(20 * (a + 12)))) ≤ 6 * Z ^ 7 := by
    rw [hy]
    refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
    have h1 : 2 * S * x ^ (20 * (a + 12)) ≤ (6 * Z ^ 2) * Z ^ 5 :=
      mul_le_mul (by linarith) h_step_hyp_29356 (by linarith) (by positivity)
    have h2 : (6 * Z ^ 2) * Z ^ 5 = 6 * Z ^ 7 := by ring
    linarith
  have h_abs_hyp_106 : artinGaloisDef_1328 * d * S * Real.log (2 * S / x ^ (-(20 * (a + 12)))) ≤ 18 * Z ^ 11 := by
    have h1 : artinGaloisDef_1328 * d ≤ Z * Z := mul_le_mul h_le_hyp_3178 h_step_hyp_33460 (by linarith) (by linarith)
    have h2 : artinGaloisDef_1328 * d * S ≤ Z * Z * (3 * Z ^ 2) := mul_le_mul h1 val_fld_3972 (by linarith) (by positivity)
    have h3 := mul_le_mul h2 h_log_card_le_hyp_24 h_log_le_hyp_998 (by positivity)
    have h4 : Z * Z * (3 * Z ^ 2) * (6 * Z ^ 7) = 18 * Z ^ 11 := by ring
    linarith
  have h_mem_hyp_1520 : (Z ^ 3)⁻¹ ≤ x ^ (-(10 * a + 70)) := by
    rw [Real.rpow_neg hx0.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) h_eq_hyp_1636
  have h_le_hyp_14234 : Z ^ 97 ≤ h * x ^ (-(10 * a + 70)) := by
    have h1 : Z ^ 97 = Z ^ 100 * (Z ^ 3)⁻¹ := by
      rw [show (100 : ℕ) = 97 + 3 from rfl, pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    rw [h1]
    exact mul_le_mul hh h_mem_hyp_1520 (by positivity) (by linarith)
  have h_eq_hyp_8478 : 36 * Z ^ 11 ≤ Z ^ 97 := by
    have h1 : 36 ≤ Z ^ 86 := by
      have := le_self_pow₀ val_fld_588 (show (86 : ℕ) ≠ 0 by norm_num); linarith
    have h2 : Z ^ 97 = Z ^ 11 * Z ^ 86 := by rw [← pow_add]
    rw [h2]; nlinarith [pow_pos (show (0 : ℝ) < Z by linarith) 11]
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs1772.CoreArithmeticNs3338
