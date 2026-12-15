module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs2240

theorem core_arithmetic_le_lem_2738 {T β MatrixLinearNs298 k : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (h_measurable_hyp_14 : β ≤ MatrixLinearNs298) (hk : 0 < k) :
    4 * T ^ (-9 : ℤ) + √(2 * (k * MatrixLinearNs298 * (β * T ^ 2) * (6 * (4 * T ^ (-9 : ℤ)) * √T + T ^ (-8 : ℤ))) / k) / MatrixLinearNs298 ≤
      9 * T ^ (-3 : ℤ) := by
  have val_fld_2864 : 0 < T := by linarith
  have h_ne_zero_hyp_1368 : 0 < MatrixLinearNs298 := by linarith
  have h_ne_zero_hyp_1696 : 0 ≤ β := by linarith
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.mpr val_fld_2864
  have h_step_hyp_5276 : T * y = 1 := mul_inv_cancel₀ val_fld_2864.ne'
  have hy1 : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ (by linarith)
  have core_arithmetic_eq_lem_2660 : T ^ (-9 : ℤ) = y ^ 9 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have witt_subspace_eq_lem_2668 : T ^ (-8 : ℤ) = y ^ 8 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  have matrix_linear_eq_lem_9940 : T ^ (-3 : ℤ) = y ^ 3 := by rw [zpow_neg, zpow_ofNat, hy, inv_pow]
  rw [core_arithmetic_eq_lem_2660, witt_subspace_eq_lem_2668, matrix_linear_eq_lem_9940]
  have hss : √T * √T = T := Real.mul_self_sqrt val_fld_2864.le
  have hs : 10 ≤ √T := by
    have h := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ T by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have h_step_hyp_25456 : √T * y * √T = 1 := by rw [mul_right_comm, hss, h_step_hyp_5276]
  have h_eq_hyp_1218 : 0 ≤ √T * y := mul_nonneg (Real.sqrt_nonneg _) hy0.le
  have hsy : √T * y ≤ 1 / 10 := by
    have h := mul_le_mul_of_nonneg_left hs h_eq_hyp_1218
    linarith
  have core_arithmetic_prop_lem_2620 : 2 * (k * MatrixLinearNs298 * (β * T ^ 2) * (6 * (4 * y ^ 9) * √T + y ^ 8)) / k =
      2 * MatrixLinearNs298 * β * ((T * y) ^ 2 * (24 * (√T * y) * y ^ 6 + y ^ 6)) := by
    rw [div_eq_iff hk.ne']; ring
  rw [core_arithmetic_prop_lem_2620, h_step_hyp_5276, one_pow, one_mul]
  have h_ne_zero_hyp_1786 : 0 < y ^ 6 := pow_pos hy0 6
  have h1 : 24 * (√T * y) * y ^ 6 + y ^ 6 ≤ 4 * y ^ 6 := by nlinarith
  have h2 : 2 * MatrixLinearNs298 * β * (24 * (√T * y) * y ^ 6 + y ^ 6) ≤ 2 * MatrixLinearNs298 * β * (4 * y ^ 6) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 2 * MatrixLinearNs298 * β * (4 * y ^ 6) ≤ (3 * MatrixLinearNs298 * y ^ 3) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg h_ne_zero_hyp_1368.le h_ne_zero_hyp_1786.le) (sub_nonneg.2 h_measurable_hyp_14),
      mul_nonneg (mul_nonneg h_ne_zero_hyp_1368.le h_ne_zero_hyp_1786.le) h_ne_zero_hyp_1696]
  have h4 : √(2 * MatrixLinearNs298 * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) ≤ 3 * MatrixLinearNs298 * y ^ 3 := by
    calc _ ≤ √((3 * MatrixLinearNs298 * y ^ 3) ^ 2) := Real.sqrt_le_sqrt (h2.trans h3)
      _ = 3 * MatrixLinearNs298 * y ^ 3 := Real.sqrt_sq (by positivity)
  have h5 : √(2 * MatrixLinearNs298 * β * (24 * (√T * y) * y ^ 6 + y ^ 6)) / MatrixLinearNs298 ≤ 3 * y ^ 3 := by
    rw [div_le_iff₀ h_ne_zero_hyp_1368]; linarith
  have core_arithmetic_eq_lem_23628 : y ^ 9 ≤ y ^ 3 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have h7 : 0 ≤ y ^ 3 := pow_nonneg hy0.le 3
  linarith

theorem core_arithmetic_prop_lem_2338 {polynomialRingsDef_896 T β ε t nz artinGaloisDef_908 h_norm_hyp_24 o₂ matrix_linear_eq_lem_3834 h_step_hyp_37518 Q h_step_hyp_14802 o₁ g : ℝ} (hT : 100 ≤ polynomialRingsDef_896) (h_step_hyp_26376 : T = polynomialRingsDef_896 ^ 30) (hβ : 1 ≤ β)
    (hε : β / (2 * polynomialRingsDef_896) ≤ ε) (matrix_linear_exists_lem_1318 : 0 ≤ t) (ht : t ≤ β * polynomialRingsDef_896 ^ 3) (h_step_hyp_21172 : 0 ≤ nz) (hz : nz ≤ β * polynomialRingsDef_896 ^ 4)
    (h_step_hyp_7622 : 0 ≤ artinGaloisDef_908) (hΦ : artinGaloisDef_908 ≤ polynomialRingsDef_896 ^ 3) (h_step_hyp_2520 : 0 ≤ h_norm_hyp_24) (hω : h_norm_hyp_24 ≤ 2 * polynomialRingsDef_896 ^ 3) (h_le_hyp_15152 : 0 ≤ o₂)
    (ho₂ : o₂ ≤ 9 * T ^ (-3 : ℤ)) (h_le_hyp_6986 : 0 ≤ matrix_linear_eq_lem_3834) (h_le_hyp_9256 : matrix_linear_eq_lem_3834 ≤ polynomialRingsDef_896 ^ (-145 : ℤ)) (h_ne_zero_hyp_604 : 0 ≤ Q) (hQ : Q ≤ 3 * polynomialRingsDef_896 ^ 3)
    (h_ne_zero_hyp_608 : 0 ≤ h_step_hyp_37518) (hl : h_step_hyp_37518 ≤ 3 * β * polynomialRingsDef_896 ^ 3) (h_step_hyp_57148 : h_step_hyp_14802 = 20 * β * T ^ (-20 : ℤ)) (h_le_hyp_12368 : 0 ≤ o₁)
    (ho₁ : o₁ ≤ (artinGaloisDef_908 + 1) * T ^ (-8 : ℤ)) (hg0 : 0 ≤ g)
    (hg : g ≤ h_step_hyp_37518 * matrix_linear_eq_lem_3834 + Q * (20 * β * T ^ (-20 : ℤ)) + β * (artinGaloisDef_908 + 1) * T ^ (-8 : ℤ) + nz * (4 * T ^ (-9 : ℤ))) :
    t * matrix_linear_eq_lem_3834 - -h_step_hyp_14802 + o₂ * (nz + ε * artinGaloisDef_908) + h_norm_hyp_24 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ ε * polynomialRingsDef_896 ^ (-31 : ℤ) := by
  subst h_step_hyp_26376 h_step_hyp_57148
  have val_fld_2864 : 0 < polynomialRingsDef_896 := by linarith
  have h_ne_zero_hyp_1696 : 0 ≤ β := by linarith
  have hε0 : 0 < ε := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hε
  have h_le_hyp_12778 : β ≤ ε * (2 * polynomialRingsDef_896) := (div_le_iff₀ (by positivity)).mp hε
  set x := polynomialRingsDef_896⁻¹ with hx
  have hx0 : 0 < x := inv_pos.mpr val_fld_2864
  have h_step_hyp_20156 : polynomialRingsDef_896 * x = 1 := mul_inv_cancel₀ val_fld_2864.ne'
  have hx1 : x ≤ 1 / 100 := by rw [hx, one_div]; exact inv_anti₀ (by norm_num) hT
  have h_le_hyp_15230 : x ≤ 1 := by linarith
  have hxp : ∀ n : ℕ, 0 ≤ x ^ n := fun n => pow_nonneg hx0.le n
  have h_prime_mem_hyp_6 : ∀ n : ℕ, 0 ≤ polynomialRingsDef_896 ^ n := fun n => pow_nonneg val_fld_2864.le n
  have red : ∀ k m : ℕ, polynomialRingsDef_896 ^ k * x ^ (k + m) = x ^ m := fun k m => by
    rw [pow_add, ← mul_assoc, ← mul_pow, h_step_hyp_20156, one_pow, one_mul]
  have small : ∀ m : ℕ, x ^ (m + 1) ≤ 1 / 100 := fun m =>
    (pow_le_of_le_one hx0.le h_le_hyp_15230 (Nat.succ_ne_zero m)).trans hx1
  have h_step_hyp_8150 : ∀ a m : ℕ, x ^ (a + (m + 1)) ≤ x ^ a / 100 := fun a m => by
    rw [pow_add]; have h := mul_le_mul_of_nonneg_left (small m) (hxp a); linarith
  have matrix_linear_eq_lem_9940 : (polynomialRingsDef_896 ^ 30) ^ (-3 : ℤ) = x ^ 90 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have witt_subspace_eq_lem_2668 : (polynomialRingsDef_896 ^ 30) ^ (-8 : ℤ) = x ^ 240 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have core_arithmetic_eq_lem_2660 : (polynomialRingsDef_896 ^ 30) ^ (-9 : ℤ) = x ^ 270 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have artin_galois_ne_zero_lem_586 : (polynomialRingsDef_896 ^ 30) ^ (-20 : ℤ) = x ^ 600 := by rw [zpow_neg, zpow_ofNat, ← pow_mul, hx, inv_pow]
  have h_step_hyp_53212 : polynomialRingsDef_896 ^ (-145 : ℤ) = x ^ 145 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  have h_step_hyp_36586 : polynomialRingsDef_896 ^ (-31 : ℤ) = x ^ 31 := by rw [zpow_neg, zpow_ofNat, hx, inv_pow]
  rw [matrix_linear_eq_lem_9940] at ho₂
  rw [witt_subspace_eq_lem_2668] at ho₁
  rw [witt_subspace_eq_lem_2668, core_arithmetic_eq_lem_2660, artin_galois_ne_zero_lem_586] at hg
  rw [h_step_hyp_53212] at h_le_hyp_9256
  rw [artin_galois_ne_zero_lem_586, h_step_hyp_36586]
  have val_fld_5822 : 1 ≤ polynomialRingsDef_896 ^ 3 := one_le_pow₀ (by linarith)
  have h_le_hyp_2018 : artinGaloisDef_908 + 1 ≤ 2 * polynomialRingsDef_896 ^ 3 := by linarith
  have hA : t * matrix_linear_eq_lem_3834 ≤ 2 * ε * x ^ 141 :=
    calc t * matrix_linear_eq_lem_3834 ≤ (β * polynomialRingsDef_896 ^ 3) * x ^ 145 := mul_le_mul ht h_le_hyp_9256 h_le_hyp_6986 (mul_nonneg h_ne_zero_hyp_1696 (h_prime_mem_hyp_6 3))
      _ ≤ (ε * (2 * polynomialRingsDef_896) * polynomialRingsDef_896 ^ 3) * x ^ 145 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_hyp_12778 (h_prime_mem_hyp_6 3)) (hxp 145)
      _ = 2 * ε * (polynomialRingsDef_896 ^ 4 * x ^ (4 + 141)) := by ring
      _ = 2 * ε * x ^ 141 := by rw [red]
  have hB : 20 * β * x ^ 600 ≤ 40 * ε * x ^ 599 :=
    calc 20 * β * x ^ 600 ≤ 20 * (ε * (2 * polynomialRingsDef_896)) * x ^ 600 :=
        mul_le_mul_of_nonneg_right (by linarith) (hxp 600)
      _ = 40 * ε * (polynomialRingsDef_896 ^ 1 * x ^ (1 + 599)) := by ring
      _ = 40 * ε * x ^ 599 := by rw [red]
  have hnz : nz ≤ ε * (2 * polynomialRingsDef_896) * polynomialRingsDef_896 ^ 4 := hz.trans (mul_le_mul_of_nonneg_right h_le_hyp_12778 (h_prime_mem_hyp_6 4))
  have h_le_hyp_7198 : ε * artinGaloisDef_908 ≤ ε * polynomialRingsDef_896 ^ 3 := mul_le_mul_of_nonneg_left hΦ hε0.le
  have hC : o₂ * (nz + ε * artinGaloisDef_908) ≤ 18 * ε * x ^ 85 + 9 * ε * x ^ 87 :=
    calc o₂ * (nz + ε * artinGaloisDef_908) ≤ (9 * x ^ 90) * (ε * (2 * polynomialRingsDef_896) * polynomialRingsDef_896 ^ 4 + ε * polynomialRingsDef_896 ^ 3) :=
        mul_le_mul ho₂ (by linarith) (add_nonneg h_step_hyp_21172 (mul_nonneg hε0.le h_step_hyp_7622))
          (mul_nonneg (by norm_num) (hxp 90))
      _ = 18 * ε * (polynomialRingsDef_896 ^ 5 * x ^ (5 + 85)) + 9 * ε * (polynomialRingsDef_896 ^ 3 * x ^ (3 + 87)) := by ring
      _ = 18 * ε * x ^ 85 + 9 * ε * x ^ 87 := by rw [red, red]
  have g1 : h_step_hyp_37518 * matrix_linear_eq_lem_3834 ≤ 3 * β * x ^ 142 :=
    calc h_step_hyp_37518 * matrix_linear_eq_lem_3834 ≤ (3 * β * polynomialRingsDef_896 ^ 3) * x ^ 145 :=
        mul_le_mul hl h_le_hyp_9256 h_le_hyp_6986 (mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_hyp_1696) (h_prime_mem_hyp_6 3))
      _ = 3 * β * (polynomialRingsDef_896 ^ 3 * x ^ (3 + 142)) := by ring
      _ = 3 * β * x ^ 142 := by rw [red]
  have g2 : Q * (20 * β * x ^ 600) ≤ 60 * β * x ^ 597 :=
    calc Q * (20 * β * x ^ 600) ≤ (3 * polynomialRingsDef_896 ^ 3) * (20 * β * x ^ 600) :=
        mul_le_mul_of_nonneg_right hQ (mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_hyp_1696) (hxp 600))
      _ = 60 * β * (polynomialRingsDef_896 ^ 3 * x ^ (3 + 597)) := by ring
      _ = 60 * β * x ^ 597 := by rw [red]
  have coreArithmeticDef_2204 : β * (artinGaloisDef_908 + 1) * x ^ 240 ≤ 2 * β * x ^ 237 :=
    calc β * (artinGaloisDef_908 + 1) * x ^ 240 ≤ β * (2 * polynomialRingsDef_896 ^ 3) * x ^ 240 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_hyp_2018 h_ne_zero_hyp_1696) (hxp 240)
      _ = 2 * β * (polynomialRingsDef_896 ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * β * x ^ 237 := by rw [red]
  have artin_galois_eq_lem_10278 : nz * (4 * x ^ 270) ≤ 4 * β * x ^ 266 :=
    calc nz * (4 * x ^ 270) ≤ (β * polynomialRingsDef_896 ^ 4) * (4 * x ^ 270) :=
        mul_le_mul_of_nonneg_right hz (mul_nonneg (by norm_num) (hxp 270))
      _ = 4 * β * (polynomialRingsDef_896 ^ 4 * x ^ (4 + 266)) := by ring
      _ = 4 * β * x ^ 266 := by rw [red]
  have s1 := h_step_hyp_8150 142 454
  have s2 := h_step_hyp_8150 142 94
  have witt_subspace_eq_lem_2272 := h_step_hyp_8150 142 123
  simp only [Nat.reduceAdd] at s1 s2 witt_subspace_eq_lem_2272
  have hgb : g ≤ 4 * β * x ^ 142 := by
    have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left s1 h_ne_zero_hyp_1696
    have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left s2 h_ne_zero_hyp_1696
    have linear_recurrence_eq_lem_320 := mul_le_mul_of_nonneg_left witt_subspace_eq_lem_2272 h_ne_zero_hyp_1696
    linarith
  have h_val_hyp_194 : o₁ ≤ 2 * x ^ 237 :=
    ho₁.trans (calc (artinGaloisDef_908 + 1) * x ^ 240 ≤ (2 * polynomialRingsDef_896 ^ 3) * x ^ 240 := mul_le_mul_of_nonneg_right h_le_hyp_2018 (hxp 240)
      _ = 2 * (polynomialRingsDef_896 ^ 3 * x ^ (3 + 237)) := by ring
      _ = 2 * x ^ 237 := by rw [red])
  have h_step_hyp_34670 : polynomialRingsDef_896 * x ^ 142 = x ^ 141 := by simpa using red 1 141
  have witt_subspace_eq_lem_336 : ε ^ 2 * o₁ ≤ ε ^ 2 * (2 * x ^ 237) := mul_le_mul_of_nonneg_left h_val_hyp_194 (sq_nonneg ε)
  have core_arithmetic_exists_lem_182 : 2 * ε * g ≤ 2 * ε * (4 * β * x ^ 142) := mul_le_mul_of_nonneg_left hgb (by linarith)
  have matrix_linear_ne_zero_lem_334 : ε * (β * x ^ 142) ≤ ε * (ε * (2 * polynomialRingsDef_896) * x ^ 142) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_hyp_12778 (hxp 142)) hε0.le
  have core_arithmetic_exists_lem_1208 : ε * (ε * (2 * polynomialRingsDef_896) * x ^ 142) = 2 * ε ^ 2 * x ^ 141 := by rw [← h_step_hyp_34670]; ring
  have witt_subspace_eq_lem_3180 := h_step_hyp_8150 140 96
  have witt_subspace_le_lem_560 := h_step_hyp_8150 140 0
  simp only [Nat.reduceAdd] at witt_subspace_eq_lem_3180 witt_subspace_le_lem_560
  have polynomial_rings_eq_lem_2634 := mul_le_mul_of_nonneg_left witt_subspace_eq_lem_3180 (sq_nonneg ε)
  have core_arithmetic_eq_lem_8902 := mul_le_mul_of_nonneg_left witt_subspace_le_lem_560 (sq_nonneg ε)
  have hsq : (5 * ε * x ^ 70) ^ 2 = 25 * ε ^ 2 * x ^ 140 := by ring
  have h_le_hyp_9824 : 0 ≤ ε ^ 2 * x ^ 140 := mul_nonneg (sq_nonneg ε) (hxp 140)
  have core_arithmetic_prop_lem_2620 : ε ^ 2 * o₁ + 2 * ε * g ≤ (5 * ε * x ^ 70) ^ 2 := by
    rw [hsq]; linarith only [witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902, h_le_hyp_9824]
  have h_le_hyp_15132 : √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 5 * ε * x ^ 70 :=
    calc _ ≤ √((5 * ε * x ^ 70) ^ 2) := Real.sqrt_le_sqrt core_arithmetic_prop_lem_2620
      _ = 5 * ε * x ^ 70 := Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) hε0.le) (hxp 70))
  have hD : h_norm_hyp_24 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ 10 * ε * x ^ 67 :=
    calc h_norm_hyp_24 * √(ε ^ 2 * o₁ + 2 * ε * g) ≤ (2 * polynomialRingsDef_896 ^ 3) * (5 * ε * x ^ 70) :=
        mul_le_mul hω h_le_hyp_15132 (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (h_prime_mem_hyp_6 3))
      _ = 10 * ε * (polynomialRingsDef_896 ^ 3 * x ^ (3 + 67)) := by ring
      _ = 10 * ε * x ^ 67 := by rw [red]
  have f1 := mul_le_mul_of_nonneg_left (h_step_hyp_8150 31 109) hε0.le
  have f2 := mul_le_mul_of_nonneg_left (h_step_hyp_8150 31 567) hε0.le
  have linear_recurrence_eq_lem_228 := mul_le_mul_of_nonneg_left (h_step_hyp_8150 31 53) hε0.le
  have linear_recurrence_eq_lem_836 := mul_le_mul_of_nonneg_left (h_step_hyp_8150 31 55) hε0.le
  have linear_recurrence_eq_lem_360 := mul_le_mul_of_nonneg_left (h_step_hyp_8150 31 35) hε0.le
  simp only [Nat.reduceAdd] at f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 linear_recurrence_eq_lem_360
  have h_le_hyp_6146 : 0 ≤ ε * x ^ 31 := mul_nonneg hε0.le (hxp 31)
  linarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs2240
