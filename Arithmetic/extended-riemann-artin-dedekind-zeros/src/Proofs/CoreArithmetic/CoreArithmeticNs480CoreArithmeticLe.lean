module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs480

theorem core_arithmetic_le_lem_1756 {x y P₀ A F M t T ε : ℝ} {c₁ c₂ : ℕ} (hT : 2 ≤ T) (hc : 2 * c₁ + 60 ≤ c₂)
    (hε : ε = (T ^ c₂)⁻¹) (ht : 1 ≤ t) (hM : 0 ≤ M) (hF : 0 ≤ F) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : 1 ≤ A) (val_fld_1900 : M * F ≤ A) (val_fld_1424 : F + 1 ≤ 2 * A) (h_le_hyp_9538 : F ≤ T)
    (h_step_hyp_56252 : y ^ 2 ≤ P₀ + ε) (hyA : y ^ 2 ≤ 4 * A) (hyT : y ≤ T ^ 2)
    (hxy : x ≤ y + 100 * (ε + √(ε + 100 * M * F / t) + √((ε + ε + 1 / t) * (F + 1)) + ε + 1 / t)) :
    x ^ 2 ≤ P₀ + 4000000 * A / √t + (T ^ c₁)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have hε0 : 0 ≤ ε := by rw [hε]; exact inv_nonneg.2 (pow_nonneg val_fld_2864.le _)
  set s := √ε with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = ε := Real.sq_sqrt hε0
  have hq : ε ≤ ((T ^ (c₁ + 30))⁻¹) ^ 2 := by
    rw [hε, inv_pow, ← pow_mul]
    exact inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ (by linarith) (by omega))
  have hsq : s ≤ (T ^ (c₁ + 30))⁻¹ := by
    calc s = √ε := hs
      _ ≤ √(((T ^ (c₁ + 30))⁻¹) ^ 2) := Real.sqrt_le_sqrt hq
      _ = (T ^ (c₁ + 30))⁻¹ := Real.sqrt_sq (inv_nonneg.2 (pow_nonneg val_fld_2864.le _))
  have hs1 : s ≤ 1 := hsq.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have hss' : s ^ 2 ≤ s := by
    rw [pow_two]; calc s * s ≤ s * 1 := mul_le_mul_of_nonneg_left hs1 hs0
      _ = s := mul_one s
  have h_lt_hyp_750 : ε ≤ s := by rw [← hss]; exact hss'
  set r := 1 / √t with hr
  have hst : 0 < √t := Real.sqrt_pos.2 matrix_linear_exists_lem_1318
  have hr0 : 0 < r := by rw [hr]; positivity
  have h_eq_hyp_2206 : r ^ 2 = 1 / t := by rw [hr, div_pow, Real.sq_sqrt matrix_linear_exists_lem_1318.le, one_pow]
  have h_step_hyp_32506 : 1 ≤ √t := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √t := Real.sqrt_le_sqrt ht
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hst]; exact h_step_hyp_32506
  have hrr' : r ^ 2 ≤ r := by
    rw [pow_two]; calc r * r ≤ r * 1 := mul_le_mul_of_nonneg_left hr1 hr0.le
      _ = r := mul_one r
  set a := √A with ha
  have polynomial_rings_lt_lem_106 : 1 ≤ a := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √A := Real.sqrt_le_sqrt hA
  have prop_fld_1970 : a ^ 2 = A := Real.sq_sqrt (by linarith)
  have hR1 : √(ε + 100 * M * F / t) ≤ s + 10 * a * r := by
    have h1 : 100 * M * F / t = 100 * (M * F) * r ^ 2 := by rw [h_eq_hyp_2206]; ring
    have h2 : 100 * (M * F) * r ^ 2 ≤ 100 * A * r ^ 2 := by
      have := mul_le_mul_of_nonneg_right val_fld_1900 (sq_nonneg r)
      linarith
    have h3 : 0 ≤ s * a * r := by positivity
    have h_step_hyp_27680 : a ^ 2 * r ^ 2 = A * r ^ 2 := by rw [prop_fld_1970]
    calc √(ε + 100 * M * F / t) ≤ √((s + 10 * a * r) ^ 2) := Real.sqrt_le_sqrt (by
          rw [h1]; linarith [h2, h3, hss, h_step_hyp_27680])
      _ = s + 10 * a * r := Real.sqrt_sq (by positivity)
  have h_le_hyp_668 : √((ε + ε + 1 / t) * (F + 1)) ≤ 2 * T * s + 2 * a * r := by
    have h_le_hyp_222 : F + 1 ≤ T + 1 := by linarith
    have val_fld_6406 : 2 * (T + 1) ≤ 4 * T ^ 2 := by nlinarith
    have e1 : (ε + ε) * (F + 1) ≤ 4 * T ^ 2 * s ^ 2 := by
      have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left h_le_hyp_222 (by positivity : (0 : ℝ) ≤ 2 * s ^ 2)
      have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_right val_fld_6406 (sq_nonneg s)
      rw [← hss]; linarith [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]
    have e2 : 1 / t * (F + 1) ≤ 4 * a ^ 2 * r ^ 2 := by
      have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left val_fld_1424 (sq_nonneg r)
      have linear_recurrence_eq_lem_500 : 0 ≤ A * r ^ 2 := by positivity
      rw [← h_eq_hyp_2206, prop_fld_1970]; linarith [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]
    have h3 : 0 ≤ T * s * a * r := by positivity
    calc √((ε + ε + 1 / t) * (F + 1)) ≤ √((2 * T * s + 2 * a * r) ^ 2) := Real.sqrt_le_sqrt (by linarith [e1, e2, h3])
      _ = 2 * T * s + 2 * a * r := Real.sqrt_sq (by positivity)
  have h1t : 1 / t ≤ a * r := by
    rw [← h_eq_hyp_2206]; linarith [hrr', le_mul_of_one_le_left hr0.le polynomial_rings_lt_lem_106]
  have hTs : 2 * s ≤ T * s := mul_le_mul_of_nonneg_right hT hs0
  have hxD : x ≤ y + 350 * T * s + 1300 * a * r := by linarith [hxy, hR1, h_le_hyp_668, h_lt_hyp_750, h1t, hTs]
  have h_step_hyp_34306 : (2 * a) ^ 2 = 4 * A := by rw [mul_pow, prop_fld_1970]; norm_num
  have h_le_hyp_10556 : y ≤ 2 * a := (pow_le_pow_iff_left₀ hy (by linarith) two_ne_zero).1 (by rw [h_step_hyp_34306]; exact hyA)
  have hx2 : x ^ 2 ≤ (y + 350 * T * s + 1300 * a * r) ^ 2 := pow_le_pow_left₀ hx hxD 2
  have h_step_hyp_34776 : 2 * (350 * T * s) * (1300 * a * r) ≤ (350 * T * s) ^ 2 + (1300 * a * r) ^ 2 := by
    linarith [sq_nonneg (350 * T * s - 1300 * a * r)]
  have mvpoly_poly_eq_lem_1986 : y * (700 * T * s) ≤ T ^ 2 * (700 * T * s) := mul_le_mul_of_nonneg_right hyT (by positivity)
  have polynomial_rings_eq_lem_4406 : T ^ 2 * s ^ 2 ≤ T ^ 2 * s := mul_le_mul_of_nonneg_left hss' (sq_nonneg T)
  have h_eq_hyp_4788 : T ^ 2 * s ≤ T ^ 3 * s :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hs0
  have polynomial_rings_eq_lem_3516 : y * (2600 * a * r) ≤ 2 * a * (2600 * a * r) := mul_le_mul_of_nonneg_right h_le_hyp_10556 (by positivity)
  have polynomial_rings_exists_lem_690 : a ^ 2 * r ^ 2 ≤ a ^ 2 * r := mul_le_mul_of_nonneg_left hrr' (sq_nonneg a)
  have core_arithmetic_le_lem_4402 : s ≤ T ^ 3 * s := le_mul_of_one_le_left hs0 (one_le_pow₀ (by linarith))
  have h_step_hyp_28524 : 0 ≤ A * r := by positivity
  have h_eq_hyp_1326 : x ^ 2 ≤ P₀ + 250000 * T ^ 3 * s + 4000000 * (A * r) := by
    have matrix_linear_eq_zero_lem_1486 : a ^ 2 * r = A * r := by rw [prop_fld_1970]
    have h_le_hyp_13512 : 0 ≤ T ^ 3 * s := by positivity
    linarith [hx2, h_step_hyp_34776, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, h_eq_hyp_4788, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, h_step_hyp_56252, h_lt_hyp_750, matrix_linear_eq_zero_lem_1486, h_step_hyp_28524, h_le_hyp_13512]
  have deriv_coeff_nat_deg_le_lem_6 : T ^ (c₁ + 30) = T ^ c₁ * (T ^ 3 * T ^ 27) := by
    rw [← pow_add, ← pow_add]
  have h_le_hyp_14818 : (250000 : ℝ) ≤ T ^ 27 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 27)
  have h_step_hyp_47216 : 250000 * T ^ 3 * s ≤ (T ^ c₁)⁻¹ := by
    calc 250000 * T ^ 3 * s ≤ 250000 * T ^ 3 * (T ^ (c₁ + 30))⁻¹ :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (T ^ c₁)⁻¹ * (250000 / T ^ 27) := by
        rw [deriv_coeff_nat_deg_le_lem_6]; field_simp
      _ ≤ (T ^ c₁)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 h_le_hyp_14818) (inv_nonneg.2 (pow_nonneg val_fld_2864.le _))
      _ = (T ^ c₁)⁻¹ := mul_one _
  have hfin : 4000000 * A / √t = 4000000 * (A * r) := by rw [hr]; ring
  rw [hfin]
  linarith

theorem core_arithmetic_le_lem_6830 {x y P₀ E M F t T ε : ℝ} {c₁ c₂ : ℕ} (hT : 2 ≤ T) (hc : 2 * c₁ + 60 ≤ c₂)
    (hε : ε = (T ^ c₂)⁻¹) (ht : 1 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : M = 0) (hF : F = 0)
    (hP : P₀ ≤ 0) (hE : 0 ≤ E) (h_step_hyp_56252 : y ^ 2 ≤ P₀ + ε + E)
    (hxy : x ≤ y + 100 * (ε + √(ε + 100 * M * F / t) + √((ε + ε + 1 / t) * (F + 1)) + ε + 1 / t)) :
    x ^ 2 ≤ P₀ + 2 * E + 160000 / √t + (T ^ c₁)⁻¹ := by
  subst hM hF
  simp only [mul_zero, zero_mul, zero_div, add_zero, zero_add, mul_one] at hxy
  have val_fld_2864 : 0 < T := by linarith
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have hε0 : 0 ≤ ε := by rw [hε]; exact inv_nonneg.2 (pow_nonneg val_fld_2864.le _)
  have hq : ε ≤ (T ^ (c₁ + 60))⁻¹ := by
    rw [hε]; exact inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ (by linarith) (by omega))
  have prop_fld_734 : ε ≤ 1 := hq.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have h_step_hyp_61836 : (1000002 : ℝ) ≤ T ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 60)
  have h_step_hyp_47216 : 1000002 * ε ≤ (T ^ c₁)⁻¹ := by
    calc 1000002 * ε ≤ 1000002 * (T ^ (c₁ + 60))⁻¹ := mul_le_mul_of_nonneg_left hq (by norm_num)
      _ = (T ^ c₁)⁻¹ * (1000002 / T ^ 60) := by rw [pow_add]; field_simp
      _ ≤ (T ^ c₁)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 h_step_hyp_61836) (inv_nonneg.2 (pow_nonneg val_fld_2864.le _))
      _ = (T ^ c₁)⁻¹ := mul_one _
  set s := √ε with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = ε := Real.sq_sqrt hε0
  have hs1 : s ≤ 1 := by
    calc s = √ε := hs
      _ ≤ √1 := Real.sqrt_le_sqrt prop_fld_734
      _ = 1 := Real.sqrt_one
  have h_lt_hyp_750 : ε ≤ s := by rw [← hss]; nlinarith
  have hst : 0 < √t := Real.sqrt_pos.2 matrix_linear_exists_lem_1318
  set r := 1 / √t with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have h_eq_hyp_2206 : r ^ 2 = 1 / t := by rw [hr, div_pow, Real.sq_sqrt matrix_linear_exists_lem_1318.le, one_pow]
  have h_step_hyp_32506 : 1 ≤ √t := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √t := Real.sqrt_le_sqrt ht
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hst]; exact h_step_hyp_32506
  have hrr' : r ^ 2 ≤ r := by nlinarith
  have h_le_hyp_668 : √(ε + ε + 1 / t) ≤ 2 * s + r := by
    have e : (2 * s + r) ^ 2 = 4 * s ^ 2 + 4 * (s * r) + r ^ 2 := by ring
    have h0 : ε + ε + 1 / t ≤ (2 * s + r) ^ 2 := by
      rw [e]; linarith [hss, h_eq_hyp_2206, mul_nonneg hs0 hr0.le]
    calc √(ε + ε + 1 / t) ≤ √((2 * s + r) ^ 2) := Real.sqrt_le_sqrt h0
      _ = 2 * s + r := Real.sqrt_sq (by positivity)
  have h1t : 1 / t ≤ r := by rw [← h_eq_hyp_2206]; exact hrr'
  have hxD : x ≤ y + (500 * s + 200 * r) := by linarith [hxy, h_le_hyp_668, h_lt_hyp_750, h1t]
  have hx2 : x ^ 2 ≤ (y + (500 * s + 200 * r)) ^ 2 := pow_le_pow_left₀ hx hxD 2
  have h_step_hyp_56404 : (y + (500 * s + 200 * r)) ^ 2 ≤ 2 * y ^ 2 + 2 * (500 * s + 200 * r) ^ 2 := by
    nlinarith [sq_nonneg (y - (500 * s + 200 * r))]
  have val_fld_5152 : (500 * s + 200 * r) ^ 2 ≤ 500000 * s ^ 2 + 80000 * r ^ 2 := by
    nlinarith [sq_nonneg (500 * s - 200 * r)]
  have hfin : 160000 / √t = 160000 * r := by rw [hr]; ring
  rw [hfin]
  linarith [hx2, h_step_hyp_56404, val_fld_5152, h_step_hyp_56252, hP, hss, hrr', h_step_hyp_47216, sq_nonneg y]

end ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs480
