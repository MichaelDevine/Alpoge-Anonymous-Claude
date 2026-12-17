module
public import Proofs.Measure.MeasureDistLogLe14

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs926

theorem aux_le_lem_2610 {x y P₀ A F M t T ε : ℝ} {c₁ c₂ : ℕ} (hT : 2 ≤ T) (hc : 2 * c₁ + 60 ≤ c₂)
    (hε : ε = (T ^ c₂)⁻¹) (ht : 1 ≤ t) (hM : 0 ≤ M) (hF : 0 ≤ F) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : 1 ≤ A) (aux_sym_3307 : M * F ≤ A) (aux_sym_2568 : F + 1 ≤ 2 * A) (h_step_33908 : F ≤ T)
    (h_step_49800 : y ^ 2 ≤ P₀ + ε) (hyA : y ^ 2 ≤ 4 * A) (hyT : y ≤ T ^ 2)
    (hxy : x ≤ y + 100 * (ε + √(ε + 100 * M * F / t) + √((ε + ε + 1 / t) * (F + 1)) + ε + 1 / t)) :
    x ^ 2 ≤ P₀ + 4000000 * A / √t + (T ^ c₁)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9449 : 0 < t := by linarith
  have hε0 : 0 ≤ ε := by rw [hε]; exact inv_nonneg.2 (pow_nonneg aux_sym_4786.le _)
  set s := √ε with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = ε := Real.sq_sqrt hε0
  have hq : ε ≤ ((T ^ (c₁ + 30))⁻¹) ^ 2 := by
    rw [hε, inv_pow, ← pow_mul]
    exact inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ (by linarith) (by omega))
  have hsq : s ≤ (T ^ (c₁ + 30))⁻¹ := by
    calc s = √ε := hs
      _ ≤ √(((T ^ (c₁ + 30))⁻¹) ^ 2) := Real.sqrt_le_sqrt hq
      _ = (T ^ (c₁ + 30))⁻¹ := Real.sqrt_sq (inv_nonneg.2 (pow_nonneg aux_sym_4786.le _))
  have hs1 : s ≤ 1 := hsq.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have hss' : s ^ 2 ≤ s := by
    rw [pow_two]; calc s * s ≤ s * 1 := mul_le_mul_of_nonneg_left hs1 hs0
      _ = s := mul_one s
  have h_step_18803 : ε ≤ s := by rw [← hss]; exact hss'
  set r := 1 / √t with hr
  have hst : 0 < √t := Real.sqrt_pos.2 aux_sym_9449
  have hr0 : 0 < r := by rw [hr]; positivity
  have h_step_12771 : r ^ 2 = 1 / t := by rw [hr, div_pow, Real.sq_sqrt aux_sym_9449.le, one_pow]
  have h_step_28653 : 1 ≤ √t := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √t := Real.sqrt_le_sqrt ht
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hst]; exact h_step_28653
  have hrr' : r ^ 2 ≤ r := by
    rw [pow_two]; calc r * r ≤ r * 1 := mul_le_mul_of_nonneg_left hr1 hr0.le
      _ = r := mul_one r
  set a := √A with ha
  have aux_sym_4153 : 1 ≤ a := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √A := Real.sqrt_le_sqrt hA
  have aux_sym_9233 : a ^ 2 = A := Real.sq_sqrt (by linarith)
  have hR1 : √(ε + 100 * M * F / t) ≤ s + 10 * a * r := by
    have h1 : 100 * M * F / t = 100 * (M * F) * r ^ 2 := by rw [h_step_12771]; ring
    have h2 : 100 * (M * F) * r ^ 2 ≤ 100 * A * r ^ 2 := by
      have := mul_le_mul_of_nonneg_right aux_sym_3307 (sq_nonneg r)
      linarith
    have h3 : 0 ≤ s * a * r := by positivity
    have h_step_24470 : a ^ 2 * r ^ 2 = A * r ^ 2 := by rw [aux_sym_9233]
    calc √(ε + 100 * M * F / t) ≤ √((s + 10 * a * r) ^ 2) := Real.sqrt_le_sqrt (by
          rw [h1]; linarith [h2, h3, hss, h_step_24470])
      _ = s + 10 * a * r := Real.sqrt_sq (by positivity)
  have h_step_2433 : √((ε + ε + 1 / t) * (F + 1)) ≤ 2 * T * s + 2 * a * r := by
    have h_step_859 : F + 1 ≤ T + 1 := by linarith
    have aux_sym_10464 : 2 * (T + 1) ≤ 4 * T ^ 2 := by nlinarith
    have e1 : (ε + ε) * (F + 1) ≤ 4 * T ^ 2 * s ^ 2 := by
      have aux_sym_5336 := mul_le_mul_of_nonneg_left h_step_859 (by positivity : (0 : ℝ) ≤ 2 * s ^ 2)
      have aux_sym_5555 := mul_le_mul_of_nonneg_right aux_sym_10464 (sq_nonneg s)
      rw [← hss]; linarith [aux_sym_5336, aux_sym_5555]
    have e2 : 1 / t * (F + 1) ≤ 4 * a ^ 2 * r ^ 2 := by
      have aux_sym_5336 := mul_le_mul_of_nonneg_left aux_sym_2568 (sq_nonneg r)
      have aux_sym_5555 : 0 ≤ A * r ^ 2 := by positivity
      rw [← h_step_12771, aux_sym_9233]; linarith [aux_sym_5336, aux_sym_5555]
    have h3 : 0 ≤ T * s * a * r := by positivity
    calc √((ε + ε + 1 / t) * (F + 1)) ≤ √((2 * T * s + 2 * a * r) ^ 2) := Real.sqrt_le_sqrt (by linarith [e1, e2, h3])
      _ = 2 * T * s + 2 * a * r := Real.sqrt_sq (by positivity)
  have h1t : 1 / t ≤ a * r := by
    rw [← h_step_12771]; linarith [hrr', le_mul_of_one_le_left hr0.le aux_sym_4153]
  have hTs : 2 * s ≤ T * s := mul_le_mul_of_nonneg_right hT hs0
  have hxD : x ≤ y + 350 * T * s + 1300 * a * r := by linarith [hxy, hR1, h_step_2433, h_step_18803, h1t, hTs]
  have h_step_30231 : (2 * a) ^ 2 = 4 * A := by rw [mul_pow, aux_sym_9233]; norm_num
  have h_step_37642 : y ≤ 2 * a := (pow_le_pow_iff_left₀ hy (by linarith) two_ne_zero).1 (by rw [h_step_30231]; exact hyA)
  have hx2 : x ^ 2 ≤ (y + 350 * T * s + 1300 * a * r) ^ 2 := pow_le_pow_left₀ hx hxD 2
  have h_step_30646 : 2 * (350 * T * s) * (1300 * a * r) ≤ (350 * T * s) ^ 2 + (1300 * a * r) ^ 2 := by
    linarith [sq_nonneg (350 * T * s - 1300 * a * r)]
  have aux_sym_8407 : y * (700 * T * s) ≤ T ^ 2 * (700 * T * s) := mul_le_mul_of_nonneg_right hyT (by positivity)
  have aux_sym_6691 : T ^ 2 * s ^ 2 ≤ T ^ 2 * s := mul_le_mul_of_nonneg_left hss' (sq_nonneg T)
  have h_step_27774 : T ^ 2 * s ≤ T ^ 3 * s :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hs0
  have aux_sym_5404 : y * (2600 * a * r) ≤ 2 * a * (2600 * a * r) := mul_le_mul_of_nonneg_right h_step_37642 (by positivity)
  have aux_sym_9087 : a ^ 2 * r ^ 2 ≤ a ^ 2 * r := mul_le_mul_of_nonneg_left hrr' (sq_nonneg a)
  have aux_sym_7089 : s ≤ T ^ 3 * s := le_mul_of_one_le_left hs0 (one_le_pow₀ (by linarith))
  have h_step_25218 : 0 ≤ A * r := by positivity
  have h_step_7688 : x ^ 2 ≤ P₀ + 250000 * T ^ 3 * s + 4000000 * (A * r) := by
    have aux_sym_9696 : a ^ 2 * r = A * r := by rw [aux_sym_9233]
    have h_step_48703 : 0 ≤ T ^ 3 * s := by positivity
    linarith [hx2, h_step_30646, aux_sym_8407, aux_sym_6691, h_step_27774, aux_sym_5404, aux_sym_9087, aux_sym_7089, h_step_49800, h_step_18803, aux_sym_9696, h_step_25218, h_step_48703]
  have aux_sym_5406 : T ^ (c₁ + 30) = T ^ c₁ * (T ^ 3 * T ^ 27) := by
    rw [← pow_add, ← pow_add]
  have h_step_53749 : (250000 : ℝ) ≤ T ^ 27 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 27)
  have h_step_41736 : 250000 * T ^ 3 * s ≤ (T ^ c₁)⁻¹ := by
    calc 250000 * T ^ 3 * s ≤ 250000 * T ^ 3 * (T ^ (c₁ + 30))⁻¹ :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (T ^ c₁)⁻¹ * (250000 / T ^ 27) := by
        rw [aux_sym_5406]; field_simp
      _ ≤ (T ^ c₁)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 h_step_53749) (inv_nonneg.2 (pow_nonneg aux_sym_4786.le _))
      _ = (T ^ c₁)⁻¹ := mul_one _
  have hfin : 4000000 * A / √t = 4000000 * (A * r) := by rw [hr]; ring
  rw [hfin]
  linarith

theorem aux_le_lem_10686 {x y P₀ E M F t T ε : ℝ} {c₁ c₂ : ℕ} (hT : 2 ≤ T) (hc : 2 * c₁ + 60 ≤ c₂)
    (hε : ε = (T ^ c₂)⁻¹) (ht : 1 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : M = 0) (hF : F = 0)
    (hP : P₀ ≤ 0) (hE : 0 ≤ E) (h_step_49800 : y ^ 2 ≤ P₀ + ε + E)
    (hxy : x ≤ y + 100 * (ε + √(ε + 100 * M * F / t) + √((ε + ε + 1 / t) * (F + 1)) + ε + 1 / t)) :
    x ^ 2 ≤ P₀ + 2 * E + 160000 / √t + (T ^ c₁)⁻¹ := by
  subst hM hF
  simp only [mul_zero, zero_mul, zero_div, add_zero, zero_add, mul_one] at hxy
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9449 : 0 < t := by linarith
  have hε0 : 0 ≤ ε := by rw [hε]; exact inv_nonneg.2 (pow_nonneg aux_sym_4786.le _)
  have hq : ε ≤ (T ^ (c₁ + 60))⁻¹ := by
    rw [hε]; exact inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ (by linarith) (by omega))
  have aux_sym_3785 : ε ≤ 1 := hq.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have h_step_54726 : (1000002 : ℝ) ≤ T ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 60)
  have h_step_41736 : 1000002 * ε ≤ (T ^ c₁)⁻¹ := by
    calc 1000002 * ε ≤ 1000002 * (T ^ (c₁ + 60))⁻¹ := mul_le_mul_of_nonneg_left hq (by norm_num)
      _ = (T ^ c₁)⁻¹ * (1000002 / T ^ 60) := by rw [pow_add]; field_simp
      _ ≤ (T ^ c₁)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 h_step_54726) (inv_nonneg.2 (pow_nonneg aux_sym_4786.le _))
      _ = (T ^ c₁)⁻¹ := mul_one _
  set s := √ε with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = ε := Real.sq_sqrt hε0
  have hs1 : s ≤ 1 := by
    calc s = √ε := hs
      _ ≤ √1 := Real.sqrt_le_sqrt aux_sym_3785
      _ = 1 := Real.sqrt_one
  have h_step_18803 : ε ≤ s := by rw [← hss]; nlinarith
  have hst : 0 < √t := Real.sqrt_pos.2 aux_sym_9449
  set r := 1 / √t with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have h_step_12771 : r ^ 2 = 1 / t := by rw [hr, div_pow, Real.sq_sqrt aux_sym_9449.le, one_pow]
  have h_step_28653 : 1 ≤ √t := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √t := Real.sqrt_le_sqrt ht
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hst]; exact h_step_28653
  have hrr' : r ^ 2 ≤ r := by nlinarith
  have h_step_2433 : √(ε + ε + 1 / t) ≤ 2 * s + r := by
    have e : (2 * s + r) ^ 2 = 4 * s ^ 2 + 4 * (s * r) + r ^ 2 := by ring
    have h0 : ε + ε + 1 / t ≤ (2 * s + r) ^ 2 := by
      rw [e]; linarith [hss, h_step_12771, mul_nonneg hs0 hr0.le]
    calc √(ε + ε + 1 / t) ≤ √((2 * s + r) ^ 2) := Real.sqrt_le_sqrt h0
      _ = 2 * s + r := Real.sqrt_sq (by positivity)
  have h1t : 1 / t ≤ r := by rw [← h_step_12771]; exact hrr'
  have hxD : x ≤ y + (500 * s + 200 * r) := by linarith [hxy, h_step_2433, h_step_18803, h1t]
  have hx2 : x ^ 2 ≤ (y + (500 * s + 200 * r)) ^ 2 := pow_le_pow_left₀ hx hxD 2
  have h_step_49918 : (y + (500 * s + 200 * r)) ^ 2 ≤ 2 * y ^ 2 + 2 * (500 * s + 200 * r) ^ 2 := by
    nlinarith [sq_nonneg (y - (500 * s + 200 * r))]
  have aux_sym_8433 : (500 * s + 200 * r) ^ 2 ≤ 500000 * s ^ 2 + 80000 * r ^ 2 := by
    nlinarith [sq_nonneg (500 * s - 200 * r)]
  have hfin : 160000 / √t = 160000 * r := by rw [hr]; ring
  rw [hfin]
  linarith [hx2, h_step_49918, aux_sym_8433, h_step_49800, hP, hss, hrr', h_step_41736, sq_nonneg y]

end aux_sym_10207.AuxNs124.AuxNs926
