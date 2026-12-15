module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3314.CoreArithmeticNs

def IsLogSqrtLePred (C₀ T h Θ Λ r M L R CoreArithmeticNs286 o S σ ϖ : ℝ) (K : ℕ) (Q u X Y : ℝ) : Prop :=
  (Q = Θ ^ K) ∧ (u = T ^ ((1 : ℝ) / 10)) ∧
  (X = 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T)) ∧ (Y = h * T ^ 6) ∧ (1000 ≤ K) ∧
  (1 ≤ Θ) ∧ (0 < T) ∧ (1 ≤ T) ∧ (0 < r) ∧ (0 ≤ C₀) ∧ (Θ ^ 2 ≤ Q) ∧ ((10 : ℝ) ^ 6 ≤ Q) ∧ (0 < Q) ∧
  (1 ≤ Q) ∧ (100 * Θ ≤ Q) ∧ (∀ n : ℕ, n ≤ 10000 → Q ^ n ≤ T) ∧ (∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b) ∧
  (∀ (k : ℕ) (c : ℝ), c ≤ 10 ^ 6 → c * Q ^ k ≤ Q ^ (k + 1)) ∧ (Q ≤ T) ∧ (T ^ 10 ≤ h) ∧ (0 < h) ∧
  (1 ≤ h) ∧ (0 < T⁻¹) ∧ (T⁻¹ ≤ 1) ∧ (0 < ϖ) ∧ (ϖ ≤ h) ∧ (T ≤ ϖ) ∧ (1 ≤ ϖ) ∧ (0 < 1 / ϖ) ∧
  (1 / ϖ ≤ T⁻¹) ∧ (ϖ * (1 / ϖ) = 1) ∧ (0 < u) ∧ (Q ^ 1000 ≤ u) ∧ (1 ≤ u) ∧ (u ≤ T) ∧ (0 < u⁻¹) ∧
  (u * u⁻¹ = 1) ∧ (u⁻¹ ≤ 1) ∧ (T⁻¹ ≤ u⁻¹) ∧ (o ≤ u⁻¹) ∧ (T ^ (-(9 / 10 : ℝ)) = u * T⁻¹) ∧
  (∀ n : ℕ, n ≤ 1000 → Q ^ n * u⁻¹ ≤ 1) ∧ (1 ≤ Real.log T) ∧ (1 ≤ h * T) ∧ (Real.log T ≤ Θ) ∧
  (Real.log S = 3 * Real.log (h * T)) ∧ (0 ≤ Real.log S) ∧ (Real.log S ≤ 3 * Q) ∧ (0 ≤ M * L) ∧
  (M * L ≤ Θ ^ 2) ∧ (0 ≤ Real.sqrt (M * L)) ∧ (Real.sqrt (M * L) ^ 2 = M * L) ∧
  (1 ≤ Real.sqrt (M * L)) ∧ (Real.sqrt (M * L) ≤ Θ) ∧ (1 ≤ σ) ∧ (σ ≤ Q) ∧ (σ ≤ T) ∧
  (Real.log (σ / T⁻¹) = Real.log σ + Real.log T) ∧ (0 ≤ Real.log σ) ∧ (Real.log σ ≤ Real.log T) ∧
  (0 ≤ Real.log (σ / T⁻¹)) ∧ (1 + Real.log (σ / T⁻¹) ≤ Q) ∧ (1 ≤ r ^ 2) ∧ (r ≤ r ^ 2) ∧
  (0 ≤ Real.sqrt (M * L) * Real.log T) ∧ (X * ϖ ≤ CoreArithmeticNs286) ∧ (R ≤ Q) ∧ (C₀ ≤ Q) ∧ (0 < CoreArithmeticNs286) ∧
  (CoreArithmeticNs286 ≤ Q * ϖ) ∧ (CoreArithmeticNs286 / ϖ ≤ Q) ∧ (0 ≤ CoreArithmeticNs286 / ϖ) ∧ (0 ≤ Real.log (6 * CoreArithmeticNs286)) ∧
  (Real.log (6 * CoreArithmeticNs286) ≤ 3 * Q) ∧ (CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ ≤ 3 * Q ^ 2) ∧
  (0 ≤ CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ) ∧ (0 ≤ Real.sqrt r) ∧ (1 ≤ Real.sqrt r) ∧ (Real.sqrt r ≤ r) ∧
  (Real.sqrt (r ^ 3) = r * Real.sqrt r) ∧ (1 ≤ r * Real.sqrt r) ∧ (r * Real.sqrt r ≤ Q ^ 2) ∧
  ((r * Real.sqrt r) ^ 2 = r ^ 3) ∧ (0 < T ^ 6) ∧ (1 ≤ T ^ 6) ∧ (0 ≤ Y) ∧ (h * T ≤ Y) ∧
  (T ^ 6 ≤ Y) ∧ (h ≤ Y) ∧ (1 ≤ Y) ∧ (S = h ^ 3 * T ^ 3) ∧ (Q ^ 11 * Y ≤ S / 10 ^ 9) ∧ (T ≤ S) ∧
  (T ^ 8 ≤ S) ∧ ((10 : ℝ) ^ 9 ≤ T) ∧ (S ^ 140 ≤ Λ)

theorem core_arithmetic_eq_lem_24 (C₀ T h Θ Λ r M L R CoreArithmeticNs286 o S σ ϖ : ℝ) (K : ℕ) (h_step_hyp_15468 : K = ⌈1000 * C₀⌉₊ + 1) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (prop_fld_1586 : Θ ^ (10000 * K) ≤ T) (h_eq_hyp_1070 : T ^ (10000 * K) ≤ h) (hΛ : (h * T) ^ (10000 * K) ≤ Λ)
    (h_mem_hyp_2814 : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) (h_card_le_hyp_364 : M ≤ Θ) (val_fld_5668 : 1 ≤ L) (h_lt_hyp_1494 : L ≤ Θ)
    (h_le_hyp_8984 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ CoreArithmeticNs286)
    (h_le_hyp_6664 : CoreArithmeticNs286 ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hR : 1 ≤ R) (h_le_hyp_1830 : o ≤ T ^ (-(6 / 10 : ℝ)))
    (hSd : S = (h * T) ^ 3) (h_step_hyp_17474 : σ = Real.sqrt (M * L) + 1) (h_step_hyp_47702 : ϖ = 2 / 5 * h) :
    ∃ Q u X Y : ℝ, IsLogSqrtLePred C₀ T h Θ Λ r M L R CoreArithmeticNs286 o S σ ϖ K Q u X Y := by
  have hK1 : 1000 * C₀ ≤ (K : ℝ) := by
    have := Nat.le_ceil (1000 * C₀); rw [h_step_hyp_15468]; push_cast; linarith
  have hK : 1000 ≤ K := by exact_mod_cast (show (1000 : ℝ) ≤ K by linarith)
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have hr0 : 0 < r := by linarith
  have val_fld_5594 : 0 ≤ C₀ := by linarith
  obtain ⟨Q, h_step_hyp_19510⟩ : ∃ Q : ℝ, Q = Θ ^ K := ⟨_, rfl⟩
  have h_le_hyp_2356 : Θ ^ 2 ≤ Q := by rw [h_step_hyp_19510]; exact pow_le_pow_right₀ h_le_hyp_10286 (by omega)
  have h_le_hyp_2042 : Θ ^ 3 ≤ Q := by rw [h_step_hyp_19510]; exact pow_le_pow_right₀ h_le_hyp_10286 (by omega)
  have h_le_hyp_11280 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := by gcongr
  have h_step_hyp_38076 : (10 : ℝ) ^ 6 ≤ Q := by norm_num at h_le_hyp_11280 ⊢; linarith
  have h_ne_zero_hyp_604 : 0 < Q := by linarith
  have h_step_hyp_9322 : 1 ≤ Q := by linarith
  have h_le_hyp_11640 : 100 * Θ ≤ Q := by
    linarith [h_le_hyp_2356, mul_le_mul_of_nonneg_right hΘ (by linarith : (0 : ℝ) ≤ Θ)]
  have h_step_hyp_55370 : Q ^ 10000 ≤ T := by rw [h_step_hyp_19510, ← pow_mul, Nat.mul_comm]; exact prop_fld_1586
  have hQp : ∀ n : ℕ, n ≤ 10000 → Q ^ n ≤ T := fun n hn => (pow_le_pow_right₀ h_step_hyp_9322 hn).trans h_step_hyp_55370
  have h_mem_hyp_1032 : ∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b := fun a b hab => pow_le_pow_right₀ h_step_hyp_9322 hab
  have hQs : ∀ (k : ℕ) (c : ℝ), c ≤ 10 ^ 6 → c * Q ^ k ≤ Q ^ (k + 1) := fun k c hc => by
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left (hc.trans h_step_hyp_38076) (pow_pos h_ne_zero_hyp_604 k).le]
  have h_le_hyp_5276 : Q ≤ T := by simpa using hQp 1 (by norm_num)
  have h_le_hyp_8502 : T ^ 10 ≤ h := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans h_eq_hyp_1070
  have h_le_hyp_15028 : T ≤ h := (le_self_pow₀ val_fld_5822 (by norm_num)).trans h_le_hyp_8502
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have h_step_hyp_26740 : 1 ≤ h := by linarith
  have matrix_linear_exists_lem_1318 : 0 < T⁻¹ := inv_pos.2 val_fld_2864
  have htT : T * T⁻¹ = 1 := mul_inv_cancel₀ val_fld_2864.ne'
  have core_arithmetic_eq_lem_1284 : T⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right val_fld_5822 matrix_linear_exists_lem_1318.le]
  have h_ne_zero_hyp_1776 : 0 < ϖ := by rw [h_step_hyp_47702]; linarith
  have h_le_hyp_9760 : ϖ ≤ h := by rw [h_step_hyp_47702]; linarith
  have h_le_hyp_6734 : T ≤ ϖ := by
    rw [h_step_hyp_47702]
    have : T ^ 2 ≤ T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hT val_fld_2864.le]
  have h_step_hyp_49914 : 1 ≤ ϖ := by linarith
  have h_step_hyp_11948 : 0 < 1 / ϖ := one_div_pos.2 h_ne_zero_hyp_1776
  have h_eq_hyp_6708 : 1 / ϖ ≤ T⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le val_fld_2864 h_le_hyp_6734
  have h_step_hyp_33436 : ϖ * (1 / ϖ) = 1 := mul_one_div_cancel h_ne_zero_hyp_1776.ne'
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = T ^ ((1 : ℝ) / 10) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hud]; exact Real.rpow_pos_of_pos val_fld_2864 _
  have h_coeff_hyp_12 : u ^ 10 = T := by
    rw [hud, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_step_hyp_42156 : Q ^ 1000 ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) hu0.le ?_
    rw [h_coeff_hyp_12, ← pow_mul]; exact hQp _ (by norm_num)
  have hu1 : 1 ≤ u := (one_le_pow₀ h_step_hyp_9322).trans h_step_hyp_42156
  have h_step_hyp_4510 : u ≤ T := by rw [← h_coeff_hyp_12]; exact le_self_pow₀ hu1 (by norm_num)
  have h_lt_hyp_1206 : 0 < u⁻¹ := inv_pos.2 hu0
  have h_step_hyp_24928 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
  have h_le_hyp_15404 : u⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hu1 h_lt_hyp_1206.le]
  have htu : T⁻¹ ≤ u⁻¹ := by
    have := one_div_le_one_div_of_le hu0 h_step_hyp_4510; rwa [one_div, one_div] at this
  have finrank_le_lem_38 : o ≤ u⁻¹ := by
    refine h_le_hyp_1830.trans ?_
    rw [hud, ← Real.rpow_neg val_fld_2864.le]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_26518 : T ^ (-(9 / 10 : ℝ)) = u * T⁻¹ := by
    rw [hud, ← Real.rpow_neg_one, ← Real.rpow_add val_fld_2864]; congr 1; norm_num
  have h_step_hyp_15302 : ∀ n : ℕ, n ≤ 1000 → Q ^ n * u⁻¹ ≤ 1 := fun n hn => by
    rw [← h_step_hyp_24928]; exact mul_le_mul_of_nonneg_right ((h_mem_hyp_1032 n 1000 hn).trans h_step_hyp_42156) h_lt_hyp_1206.le
  have h_log_le_hyp_898 : 1 ≤ Real.log T := by
    have h1 : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have h_le_hyp_4734 : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_norm_hyp_30 : Real.log T ≤ Θ := (Real.log_le_log val_fld_2864 (le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740)).trans h_mem_hyp_2814
  have hlh : Real.log h ≤ Θ := (Real.log_le_log infPlaceFinPlaceDiscrDef (le_mul_of_one_le_right infPlaceFinPlaceDiscrDef.le val_fld_5822)).trans h_mem_hyp_2814
  have h_mem_hyp_2646 : Real.log S = 3 * Real.log (h * T) := by rw [hSd, Real.log_pow]; norm_num
  have h_log_le_hyp_514 : 0 ≤ Real.log (h * T) := Real.log_nonneg h_le_hyp_4734
  have h_log_le_hyp_862 : 0 ≤ Real.log S := by rw [h_mem_hyp_2646]; linarith
  have h_log_le_hyp_98 : Real.log S ≤ 3 * Q := by rw [h_mem_hyp_2646]; linarith
  have h_le_hyp_6850 : 0 ≤ M * L := mul_nonneg (by linarith) (by linarith)
  have val_fld_388 : 1 ≤ M * L := one_le_mul_of_one_le_of_one_le (by linarith) val_fld_5668
  have h_le_hyp_6422 : M * L ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul h_card_le_hyp_364 h_lt_hyp_1494 (by linarith) (by linarith)
  have hs0 : 0 ≤ Real.sqrt (M * L) := Real.sqrt_nonneg _
  have det_eq_lem_132 : Real.sqrt (M * L) ^ 2 = M * L := Real.sq_sqrt h_le_hyp_6850
  have hs1 : 1 ≤ Real.sqrt (M * L) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt val_fld_388
  have h_supp_hyp_8 : Real.sqrt (M * L) ≤ Θ := (Real.sqrt_le_sqrt h_le_hyp_6422).trans_eq (Real.sqrt_sq (by linarith))
  have hσ1 : 1 ≤ σ := by rw [h_step_hyp_17474]; linarith
  have h_step_hyp_57380 : σ ≤ Q := by rw [h_step_hyp_17474]; linarith
  have h_step_hyp_59844 : σ ≤ T := by linarith
  have val_fld_4140 : Real.log (σ / T⁻¹) = Real.log σ + Real.log T := by
    rw [div_inv_eq_mul, Real.log_mul (by linarith : (0 : ℝ) < σ).ne' val_fld_2864.ne']
  have h_log_le_hyp_160 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have h_log_le_hyp_748 : Real.log σ ≤ Real.log T := Real.log_le_log (by linarith) h_step_hyp_59844
  have h_le_hyp_11608 : 0 ≤ Real.log (σ / T⁻¹) := by rw [val_fld_4140]; linarith
  have h_log_hyp_556 : 1 + Real.log (σ / T⁻¹) ≤ Q := by rw [val_fld_4140]; linarith
  have norm_le_lem_480 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have h_le_hyp_7602 : r ≤ r ^ 2 := le_self_pow₀ hr (by norm_num)
  have h_sqrt_le_hyp_68 : 0 ≤ Real.sqrt (M * L) * Real.log T := mul_nonneg hs0 (by linarith)
  obtain ⟨X, h_mem_hyp_2866⟩ : ∃ X : ℝ, X = 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) :=
    ⟨_, rfl⟩
  rw [← h_mem_hyp_2866] at h_le_hyp_8984
  obtain ⟨E, h_tot_deg_le_hyp_34⟩ : ∃ E : ℝ, E = Θ ^ (1000 * C₀) := ⟨_, rfl⟩
  rw [← h_tot_deg_le_hyp_34] at h_le_hyp_6664
  have h_le_hyp_1350 : E ≤ Q := by
    rw [h_tot_deg_le_hyp_34, h_step_hyp_19510, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 hK1
  have h_le_hyp_8710 : X * ϖ ≤ CoreArithmeticNs286 := by rw [h_step_hyp_47702]; exact h_le_hyp_8984
  have h_le_hyp_5202 : CoreArithmeticNs286 ≤ ϖ * E := by rw [h_step_hyp_47702]; exact h_le_hyp_6664
  have hXE : X ≤ E := by
    by_contra hc; push_neg at hc; have := mul_lt_mul_of_pos_right hc h_ne_zero_hyp_1776; linarith
  have hA : 1000 ≤ 1000 * C₀ * r ^ 2 := by
    have := one_le_mul_of_one_le_of_one_le hC₀ norm_le_lem_480; linarith
  have hXR : 1000 * R ≤ X := by
    rw [h_mem_hyp_2866]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2 - 1000) (by linarith : (0 : ℝ) ≤ R),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2) h_sqrt_le_hyp_68]
  have hXC : 1000 * C₀ ≤ X := by
    rw [h_mem_hyp_2866]
    have h1 : 1 ≤ r ^ 2 * R := one_le_mul_of_one_le_of_one_le norm_le_lem_480 hR
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1000 * C₀),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2) h_sqrt_le_hyp_68]
  have val_fld_3994 : R ≤ Q := by linarith
  have h_le_hyp_10360 : C₀ ≤ Q := by linarith
  have h_le_hyp_14722 : 1000 * ϖ ≤ X * ϖ := mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_1776.le
  have h_le_hyp_10130 : 0 < CoreArithmeticNs286 := by linarith
  have h_le_hyp_1384 : CoreArithmeticNs286 ≤ Q * ϖ := by linarith [mul_le_mul_of_nonneg_left h_le_hyp_1350 h_ne_zero_hyp_1776.le]
  have h_le_hyp_5424 : CoreArithmeticNs286 / ϖ ≤ Q := (div_le_iff₀ h_ne_zero_hyp_1776).2 h_le_hyp_1384
  have h_le_hyp_2426 : 0 ≤ CoreArithmeticNs286 / ϖ := div_nonneg h_le_hyp_10130.le h_ne_zero_hyp_1776.le
  have h_log_le_hyp_1126 : 0 ≤ Real.log (6 * CoreArithmeticNs286) := Real.log_nonneg (by linarith)
  have h_log_hyp_266 : Real.log (6 * CoreArithmeticNs286) ≤ 3 * Q := by
    have h1 : 6 * CoreArithmeticNs286 ≤ h * Q ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left h_le_hyp_9760 h_ne_zero_hyp_604.le,
        mul_nonneg (mul_nonneg infPlaceFinPlaceDiscrDef.le h_ne_zero_hyp_604.le) (by linarith : (0 : ℝ) ≤ Q - 6)]
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_mul infPlaceFinPlaceDiscrDef.ne' (pow_pos h_ne_zero_hyp_604 2).ne', Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos h_ne_zero_hyp_604
    push_cast at h2
    linarith
  have h_log_hyp_198 : CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ ≤ 3 * Q ^ 2 := by
    have a1 : CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ = CoreArithmeticNs286 / ϖ * Real.log (6 * CoreArithmeticNs286) := by ring
    have a2 : CoreArithmeticNs286 / ϖ * Real.log (6 * CoreArithmeticNs286) ≤ Q * (3 * Q) := mul_le_mul h_le_hyp_5424 h_log_hyp_266 h_log_le_hyp_1126 h_ne_zero_hyp_604.le
    linarith
  have h_log_le_hyp_202 : 0 ≤ CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ := div_nonneg (mul_nonneg h_le_hyp_10130.le h_log_le_hyp_1126) h_ne_zero_hyp_1776.le
  have h_lt_hyp_2270 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have h_le_hyp_2748 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
  have h_sqrt_le_hyp_90 : 1 ≤ Real.sqrt r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hr
  have h_sqrt_le_hyp_56 : Real.sqrt r ≤ r := (Real.sqrt_le_sqrt h_le_hyp_7602).trans_eq (Real.sqrt_sq hr0.le)
  have h_le_hyp_5428 : Real.sqrt (r ^ 3) = r * Real.sqrt r := by
    rw [show r ^ 3 = r ^ 2 * r by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le]
  have h_sqrt_le_hyp_76 : 1 ≤ r * Real.sqrt r := one_le_mul_of_one_le_of_one_le hr h_sqrt_le_hyp_90
  have h_sqrt_le_hyp_22 : r * Real.sqrt r ≤ Q ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) h_lt_hyp_2270 h_ne_zero_hyp_604.le
  have h_sqrt_eq_hyp_6 : (r * Real.sqrt r) ^ 2 = r ^ 3 := by rw [mul_pow, h_le_hyp_2748]; ring
  obtain ⟨Y, h_tot_deg_le_hyp_96⟩ : ∃ Y : ℝ, Y = h * T ^ 6 := ⟨_, rfl⟩
  have val_fld_1694 : 0 < T ^ 6 := pow_pos val_fld_2864 6
  have h_le_hyp_1386 : 1 ≤ T ^ 6 := one_le_pow₀ val_fld_5822
  have h_mem_hyp_2608 : 0 ≤ Y := by rw [h_tot_deg_le_hyp_96]; exact (mul_pos infPlaceFinPlaceDiscrDef val_fld_1694).le
  have h_le_hyp_13162 : h * T ≤ Y := by
    rw [h_tot_deg_le_hyp_96]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ val_fld_5822 (by norm_num)) infPlaceFinPlaceDiscrDef.le
  have h_le_hyp_14528 : T ^ 6 ≤ Y := by rw [h_tot_deg_le_hyp_96]; exact le_mul_of_one_le_left val_fld_1694.le h_step_hyp_26740
  have h_le_hyp_10410 : h ≤ Y := by rw [h_tot_deg_le_hyp_96]; exact le_mul_of_one_le_right infPlaceFinPlaceDiscrDef.le h_le_hyp_1386
  have h_le_hyp_11368 : 1 ≤ Y := by linarith
  have hS : S = h ^ 3 * T ^ 3 := by rw [hSd, mul_pow]
  have val_fld_6034 : Q ^ 11 * Y ≤ S / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num), hS, h_tot_deg_le_hyp_96]
    have e0 : (10 : ℝ) ^ 9 ≤ Q ^ 2 := by linarith [mul_le_mul h_step_hyp_38076 h_step_hyp_38076 (by norm_num) h_ne_zero_hyp_604.le]
    have e1 : Q ^ 11 * 10 ^ 9 ≤ T :=
      calc Q ^ 11 * 10 ^ 9 ≤ Q ^ 11 * Q ^ 2 := mul_le_mul_of_nonneg_left e0 (pow_pos h_ne_zero_hyp_604 11).le
        _ = Q ^ 13 := by ring
        _ ≤ T := hQp 13 (by norm_num)
    have e2 : T ^ 4 ≤ h ^ 2 :=
      ((pow_le_pow_right₀ val_fld_5822 (by norm_num : 4 ≤ 10)).trans h_le_hyp_8502).trans
        (le_self_pow₀ h_step_hyp_26740 (by norm_num))
    calc Q ^ 11 * (h * T ^ 6) * 10 ^ 9 = (Q ^ 11 * 10 ^ 9) * (h * T ^ 6) := by ring
      _ ≤ T * (h * T ^ 6) := mul_le_mul_of_nonneg_right e1 (mul_pos infPlaceFinPlaceDiscrDef val_fld_1694).le
      _ = h * T ^ 3 * T ^ 4 := by ring
      _ ≤ h * T ^ 3 * h ^ 2 := mul_le_mul_of_nonneg_left e2 (mul_pos infPlaceFinPlaceDiscrDef (pow_pos val_fld_2864 3)).le
      _ = h ^ 3 * T ^ 3 := by ring
  have hTS : T ≤ S := by
    rw [hS]
    have val_fld_5644 : T ≤ T ^ 3 := le_self_pow₀ val_fld_5822 (by norm_num)
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) h_step_hyp_26740) (pow_pos val_fld_2864 3).le]
  have h_le_hyp_5292 : T ^ 8 ≤ S := by
    rw [hS]
    calc T ^ 8 ≤ T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      _ ≤ h := h_le_hyp_8502
      _ ≤ h ^ 3 := le_self_pow₀ h_step_hyp_26740 (by norm_num)
      _ ≤ h ^ 3 * T ^ 3 := le_mul_of_one_le_right (pow_pos infPlaceFinPlaceDiscrDef 3).le (one_le_pow₀ val_fld_5822)
  have h_le_hyp_1528 : (10 : ℝ) ^ 9 ≤ T := by
    have := hQp 2 (by norm_num); linarith [mul_le_mul h_step_hyp_38076 h_step_hyp_38076 (by norm_num) h_ne_zero_hyp_604.le]
  have h_le_hyp_5148 : S ^ 140 ≤ Λ := by
    rw [hSd, ← pow_mul]; exact (pow_le_pow_right₀ h_le_hyp_4734 (by omega)).trans hΛ
  refine ⟨Q, u, X, Y, ?_⟩
  unfold IsLogSqrtLePred
  exact ⟨h_step_hyp_19510, hud, h_mem_hyp_2866, h_tot_deg_le_hyp_96, hK, h_le_hyp_10286, val_fld_2864, val_fld_5822, hr0, val_fld_5594, h_le_hyp_2356, h_step_hyp_38076, h_ne_zero_hyp_604, h_step_hyp_9322, h_le_hyp_11640, hQp,
    h_mem_hyp_1032, hQs, h_le_hyp_5276, h_le_hyp_8502, infPlaceFinPlaceDiscrDef, h_step_hyp_26740, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, h_ne_zero_hyp_1776, h_le_hyp_9760, h_le_hyp_6734, h_step_hyp_49914, h_step_hyp_11948, h_eq_hyp_6708, h_step_hyp_33436,
    hu0, h_step_hyp_42156, hu1, h_step_hyp_4510, h_lt_hyp_1206, h_step_hyp_24928, h_le_hyp_15404, htu, finrank_le_lem_38, h_step_hyp_26518, h_step_hyp_15302, h_log_le_hyp_898, h_le_hyp_4734, h_norm_hyp_30, h_mem_hyp_2646,
    h_log_le_hyp_862, h_log_le_hyp_98, h_le_hyp_6850, h_le_hyp_6422, hs0, det_eq_lem_132, hs1, h_supp_hyp_8, hσ1, h_step_hyp_57380, h_step_hyp_59844, val_fld_4140, h_log_le_hyp_160, h_log_le_hyp_748, h_le_hyp_11608,
    h_log_hyp_556, norm_le_lem_480, h_le_hyp_7602, h_sqrt_le_hyp_68, h_le_hyp_8710, val_fld_3994, h_le_hyp_10360, h_le_hyp_10130, h_le_hyp_1384, h_le_hyp_5424, h_le_hyp_2426, h_log_le_hyp_1126, h_log_hyp_266, h_log_hyp_198,
    h_log_le_hyp_202, h_lt_hyp_2270, h_sqrt_le_hyp_90, h_sqrt_le_hyp_56, h_le_hyp_5428, h_sqrt_le_hyp_76, h_sqrt_le_hyp_22, h_sqrt_eq_hyp_6, val_fld_1694, h_le_hyp_1386, h_mem_hyp_2608, h_le_hyp_13162, h_le_hyp_14528, h_le_hyp_10410,
    h_le_hyp_11368, hS, val_fld_6034, hTS, h_le_hyp_5292, h_le_hyp_1528, h_le_hyp_5148⟩

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3314.CoreArithmeticNs
