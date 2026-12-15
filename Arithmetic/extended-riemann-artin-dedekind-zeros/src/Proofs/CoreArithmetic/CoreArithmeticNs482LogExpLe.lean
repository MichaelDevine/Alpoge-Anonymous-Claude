module

public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.CoreArithmeticNs1884ExpLeLog
public import Proofs.CoreArithmetic.CoreArithmeticNs96CoreArithmetic3648

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs482

open AnalyticZeroFree CoreArithmeticNs1884

theorem log_exp_le_lem_172 {ce c : ℕ} {B x h : ℝ} {sc : CoreArithmeticNs3364} (hx : 1 ≤ x) (hc : c ≠ 0)
    (hS : ConvexMeasureNs1532.LogStruct46 ce c B x sc h) :
    1 ≤ sc.T ∧ x ≤ sc.T ∧ sc.T ≤ h ∧ 1 ≤ h * sc.T ∧ 0 ≤ Real.log sc.Y ∧
      c * Real.log (h * sc.T) ≤ Real.log sc.Y ∧ Real.log sc.T ≤ Real.log (h * sc.T) ∧
      c * Real.log x ≤ Real.log sc.T ∧ (sc.n : ℝ) ≤ x + 1 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_16180 : x ≤ sc.T := (le_self_pow₀ hx hc).trans hS.artin_galois_le_lem_1846
  have h_eq_hyp_1070 : sc.T ≤ h := (le_self_pow₀ val_fld_5822 hc).trans hS.prop_fld_1688
  have h_le_hyp_4734 : 1 ≤ h * sc.T := by nlinarith
  have h_le_hyp_11400 : sc.lo ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have := sc.ω.artin_galois_eq_of_sum_lem_26
      rw [h0, Finset.sum_empty] at this
      norm_num at this
    exact (sc.computable_exists_lem_38 P hP).1.trans (sc.computable_exists_lem_38 P hP).2
  have h_le_hyp_3136 : 1 ≤ sc.lo := (one_le_pow₀ h_le_hyp_4734).trans hS.convex_measure_le_lem_1784
  have hx0 : 0 < x := by linarith
  refine ⟨val_fld_5822, h_step_hyp_16180, h_eq_hyp_1070, h_le_hyp_4734, Real.log_nonneg (by linarith), ?_, Real.log_le_log val_fld_2864 (by nlinarith), ?_, ?_⟩
  · rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith) _) (hS.convex_measure_le_lem_1784.trans h_le_hyp_11400)
  · rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hx0 _) hS.artin_galois_le_lem_1846
  · have h2 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hS.inj_le_lem_42
    linarith [Nat.ceil_lt_add_one hx0.le]

theorem core_arithmetic_prop_of_log_abs_lem_2 {ce c c₀ : ℕ} {B x h η h_step_hyp_8372 h_lt_hyp_726 M a : ℝ} {sc : CoreArithmeticNs3364} (hS : ConvexMeasureNs1532.LogStruct46 ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) (hx : 16 ≤ x) (h_le_hyp_5122 : 1 ≤ Real.log x) (h_lt_hyp_398 : 0 < h_lt_hyp_726)
    (h_le_hyp_15450 : h_lt_hyp_726 ≤ M) (matrix_linear_eq_lem_8308 : M * Real.log x + 3 ≤ x) (h_le_hyp_3008 : η⁻¹ ≤ x ^ |a|) (h_le_hyp_4304 : 0 ≤ h_step_hyp_8372)
    (h_step_hyp_51200 : h_step_hyp_8372 ≤ h_lt_hyp_726 * Real.log x) (h_le_hyp_14098 : c₀ ≤ c) (h_mvpoly_poly_eq_hyp_36 : (c₀ : ℝ) + h_lt_hyp_726 + 1 ≤ c) (h_supp_mem_hyp_48 : |a| + 1 ≤ c) :
    ArtinGaloisNs1314 c₀ sc (coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈h_step_hyp_8372 / η⌉₊ ⌈Real.log 2 / η⌉₊) sc.T ∧
      (coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈h_step_hyp_8372 / η⌉₊ ⌈Real.log 2 / η⌉₊).β⁻¹ ≤ sc.τ ∧
      ((coreArithmeticDef_1666 h η hh hη val_fld_128 ⌈h_step_hyp_8372 / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ c₀ ≤ sc.G := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h_le_hyp_9722 := Nat.cast_nonneg (α := ℝ) c₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at h_mvpoly_poly_eq_hyp_36
    linarith
  have hS0 := ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.core_arithmetic_prop_lem_3648 hx1 h_le_hyp_14098 hS
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_16180 : x ≤ sc.T := (le_self_pow₀ hx1 hc0).trans hS.artin_galois_le_lem_1846
  have h_step_hyp_40218 : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.artin_galois_le_lem_1846
  have hrp : ∀ {y z : ℝ}, y ≤ z → x ^ y ≤ x ^ z := fun h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_height_hyp_48 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have h_log_le_hyp_978 : 0 ≤ Real.log x := by linarith
  set kl : ℕ := ⌈h_step_hyp_8372 / η⌉₊ with artin_galois_exists_lem_838
  set val_fld_1420 : ℕ := ⌈Real.log 2 / η⌉₊ with h_ne_hyp_194
  have h_ne_hyp_430 : (kl : ℝ) ≤ h_step_hyp_8372 / η + 1 := (Nat.ceil_lt_add_one (div_nonneg h_le_hyp_4304 hη.le)).le
  have h_log_le_hyp_934 : (val_fld_1420 : ℝ) ≤ Real.log 2 / η + 1 := (Nat.ceil_lt_add_one (div_nonneg hL2.le hη.le)).le
  have h_log_le_hyp_364 : (kl : ℝ) * η ≤ h_lt_hyp_726 * Real.log x + 1 / 50 := by
    have h2 := mul_le_mul_of_nonneg_right h_ne_hyp_430 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    linarith
  have h_log_le_hyp_1112 : (val_fld_1420 : ℝ) * η ≤ Real.log 2 + 1 / 50 := by
    have h2 := mul_le_mul_of_nonneg_right h_log_le_hyp_934 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    linarith
  have matrix_linear_eq_lem_5150 : ∀ t : ℝ, t ≤ h_lt_hyp_726 * Real.log x + 1 → Real.exp t ≤ x ^ (h_lt_hyp_726 + 1) := by
    intro t ht
    calc Real.exp t ≤ Real.exp (h_lt_hyp_726 * Real.log x + 1) := Real.exp_le_exp.2 ht
      _ = x ^ h_lt_hyp_726 * Real.exp 1 := by rw [Real.exp_add, Real.rpow_def_of_pos hx0, mul_comm (Real.log x)]
      _ ≤ x ^ h_lt_hyp_726 * x :=
        mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_d9]) (Real.rpow_pos_of_pos hx0 _).le
      _ = x ^ (h_lt_hyp_726 + 1) := (Real.rpow_add_one hx0.ne' h_lt_hyp_726).symm
  have h_step_hyp_898 : x ^ (h_lt_hyp_726 + 1) ≤ sc.T := (hrp (by linarith)).trans h_step_hyp_40218
  have h_step_hyp_52832 : x ^ (h_lt_hyp_726 + 1) ≤ sc.T ^ (c - c₀) := by
    have h1 : x ^ (h_lt_hyp_726 + 1) ≤ x ^ ((c - c₀ : ℕ) : ℝ) := hrp (by push_cast [Nat.cast_sub h_le_hyp_14098]; linarith)
    rw [Real.rpow_natCast] at h1
    exact h1.trans (pow_le_pow_left₀ hx0.le h_step_hyp_16180 _)
  have h_exp_hyp_172 : Real.exp (kl * η) ≤ x ^ (h_lt_hyp_726 + 1) := matrix_linear_eq_lem_5150 _ (by linarith)
  have h_step_hyp_3454 : h * Real.exp (-(kl * η)) ≤ h := by
    have : Real.exp (-((kl : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) kl) hη.le; linarith)
    nlinarith
  have h_ne_zero_hyp_1696 : 0 < h * Real.exp (-(kl * η)) := mul_pos hh (Real.exp_pos _)
  have h_step_hyp_55652 : sc.T ^ c₀ ≤ h * Real.exp (-(kl * η)) := by
    have h1 : sc.T ^ c₀ * sc.T ^ (c - c₀) = sc.T ^ c := by rw [← pow_add, Nat.add_sub_cancel' h_le_hyp_14098]
    have h2 : sc.T ^ c₀ * Real.exp (kl * η) ≤ h :=
      calc sc.T ^ c₀ * Real.exp (kl * η) ≤ sc.T ^ c₀ * sc.T ^ (c - c₀) :=
            mul_le_mul_of_nonneg_left (h_exp_hyp_172.trans h_step_hyp_52832) (pow_nonneg val_fld_2864.le _)
        _ = sc.T ^ c := h1
        _ ≤ h := hS.prop_fld_1688
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h2
  have h_mem_hyp_3552 : (h * Real.exp (-(kl * η)) * sc.T) ^ c₀ ≤ (h * sc.T) ^ c₀ :=
    pow_le_pow_left₀ (mul_pos h_ne_zero_hyp_1696 val_fld_2864).le (mul_le_mul_of_nonneg_right h_step_hyp_3454 val_fld_2864.le) _
  have h_abs_le_hyp_20 : (((kl + val_fld_1420 : ℕ) : ℝ)) ≤ sc.T := by
    have h3 : h_step_hyp_8372 / η ≤ h_lt_hyp_726 * Real.log x * x ^ |a| := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_step_hyp_51200 h_le_hyp_3008 (inv_nonneg.2 hη.le) (mul_nonneg h_lt_hyp_398.le h_log_le_hyp_978)
    have h4 : Real.log 2 / η ≤ x ^ |a| := by
      rw [div_eq_mul_inv]
      have hi := inv_nonneg.2 hη.le
      have := mul_le_mul_of_nonneg_right h_log_height_hyp_48.le hi
      linarith
    have h_le_hyp_10774 : 1 ≤ x ^ |a| := Real.one_le_rpow hx1 (abs_nonneg a)
    have h5 : x ^ |a| * x ≤ sc.T := by
      rw [← Real.rpow_add_one hx0.ne']; exact (hrp (by linarith)).trans h_step_hyp_40218
    have core_arithmetic_eq_lem_23628 : h_lt_hyp_726 * Real.log x * x ^ |a| ≤ M * Real.log x * x ^ |a| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_hyp_15450 h_log_le_hyp_978) (by linarith)
    have h7 : (M * Real.log x + 3) * x ^ |a| ≤ x * x ^ |a| := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_8308 (by linarith)
    push_cast
    linarith
  have h_le_hyp_7728 : Real.exp (((kl + val_fld_1420 : ℕ) : ℝ) * η) ≤ sc.T := (matrix_linear_eq_lem_5150 _ (by push_cast; linarith)).trans h_step_hyp_898
  have h_mem_hyp_2884 : (h * Real.exp (-(kl * η)))⁻¹ ≤ sc.τ := by
    rw [mul_inv, Real.exp_neg, inv_inv]
    calc h⁻¹ * Real.exp (kl * η) ≤ h⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left (h_exp_hyp_172.trans h_step_hyp_898) (inv_nonneg.2 hh.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := hS.prop_fld_2040
  refine ⟨?_, h_mem_hyp_2884, h_mem_hyp_3552.trans hS0.prop_fld_2206⟩
  unfold ArtinGaloisNs1314
  exact ⟨h_abs_le_hyp_20, h_le_hyp_7728, h_step_hyp_55652, h_mem_hyp_3552.trans hS0.convex_measure_le_lem_1784, h_mem_hyp_3552.trans hS0.prop_fld_1558, hS0.prop_fld_1294, hS0.thin, hS0.artin_galois_le_lem_1012⟩

theorem absDef_170 {A h_lt_hyp_726 CoreArithmeticNs816 ℓ PolynomialRingsNs244 BinaryPolynomial CoreArithmeticNs1878 IsValProdExistsPred MatrixLinearNs2180 MatrixLinearNs2358 : ℝ} {k₁ u : ℕ} (hA : A = |CoreArithmeticNs816| + 2 * h_lt_hyp_726 + 4) (h_lt_hyp_398 : 0 < h_lt_hyp_726)
    (h_step_hyp_7750 : 0 ≤ ℓ) (h_log_le_hyp_844 : (A + 5) * Real.log 2 ≤ ℓ) (schemes_curves_mem_lem_272 : A ≤ k₁) (core_arithmetic_eq_lem_1694 : (k₁ : ℝ) ≤ A + 1)
    (hu1 : ℓ ≤ u * Real.log 2) (hu2 : (u : ℝ) * Real.log 2 ≤ ℓ + Real.log 2)
    (hP1 : PolynomialRingsNs244 ≤ Real.exp ((1 + h_lt_hyp_726) * ℓ)) (hP2 : BinaryPolynomial ≤ Real.exp ((2 + 2 * h_lt_hyp_726) * ℓ))
    (h_step_hyp_9322 : CoreArithmeticNs1878 ≤ Real.exp (ℓ / 8)) (h_le_hyp_5894 : IsValProdExistsPred ≤ Real.exp (ℓ / 8)) (val_fld_2864 : MatrixLinearNs2180 ≤ Real.exp (ℓ / 8))
    (h_ne_zero_hyp_2010 : MatrixLinearNs2358 ≤ Real.exp (ℓ / 8)) (h_le_hyp_11214 : 0 ≤ BinaryPolynomial) (h_le_hyp_9270 : 0 ≤ CoreArithmeticNs1878) (h_le_hyp_12794 : 0 ≤ IsValProdExistsPred) (h_le_hyp_14490 : 0 ≤ MatrixLinearNs2180) :
    ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 7) * ℓ ∧
      ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) = Real.exp (((k₁ : ℝ) + 3) * (u * Real.log 2)) ∧
      BinaryPolynomial * IsValProdExistsPred * MatrixLinearNs2180 ≤ ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) ∧
      PolynomialRingsNs244 * MatrixLinearNs2180 ≤ ((2 ^ (k₁ * u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u) : ℕ) : ℝ) * MatrixLinearNs2358 ≤ ((2 ^ (k₁ * u + u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u + u) : ℕ) : ℝ) * MatrixLinearNs2358 ≤ ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * CoreArithmeticNs1878 * IsValProdExistsPred * MatrixLinearNs2180 ≤ ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_le_hyp_14520 : 0 ≤ (u : ℝ) * Real.log 2 := by positivity
  have deriv_coeff_nat_deg_le_lem_6 : ∀ j : ℕ, ((2 ^ j : ℕ) : ℝ) = Real.exp (j * Real.log 2) := fun j => by
    push_cast; exact log_exp_le_lem_130 j
  have h_ne_zero_hyp_1368 : 0 ≤ A := by rw [hA]; linarith [abs_nonneg CoreArithmeticNs816]
  have h_step_hyp_62032 : A * ℓ ≤ k₁ * (u * Real.log 2) := mul_le_mul schemes_curves_mem_lem_272 hu1 h_step_hyp_7750 (Nat.cast_nonneg _)
  have h_log_le_hyp_198 : ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 7) * ℓ := by
    have h1 : ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 4) * (ℓ + Real.log 2) :=
      mul_le_mul (by linarith) hu2 h_le_hyp_14520 (by linarith)
    nlinarith
  have log_le_fld_16 : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) = Real.exp (((k₁ : ℝ) + 3) * (u * Real.log 2)) := by
    rw [deriv_coeff_nat_deg_le_lem_6]; congr 1; push_cast; ring
  have hE : ∀ (j : ℕ) (t : ℝ), t ≤ u * Real.log 2 →
      ((2 ^ j : ℕ) : ℝ) * Real.exp t ≤ ((2 ^ (j + u) : ℕ) : ℝ) := by
    intro j t ht
    rw [deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  refine ⟨h_log_le_hyp_198, log_le_fld_16, ?_, ?_, ?_, ?_, ?_⟩
  · rw [log_le_fld_16]
    have h1 : (2 + 2 * h_lt_hyp_726) * ℓ + ℓ / 8 + ℓ / 8 ≤ (A + 3) * ℓ := by rw [hA]; nlinarith [abs_nonneg CoreArithmeticNs816]
    have h2 : (A + 3) * ℓ ≤ ((k₁ : ℝ) + 3) * (u * Real.log 2) := mul_le_mul (by linarith) hu1 h_step_hyp_7750 (by linarith)
    calc BinaryPolynomial * IsValProdExistsPred * MatrixLinearNs2180 ≤ Real.exp ((2 + 2 * h_lt_hyp_726) * ℓ) * Real.exp (ℓ / 8) * Real.exp (ℓ / 8) :=
          mul_le_mul (mul_le_mul hP2 h_le_hyp_5894 h_le_hyp_12794 (Real.exp_pos _).le) val_fld_2864 h_le_hyp_14490 (by positivity)
      _ = Real.exp ((2 + 2 * h_lt_hyp_726) * ℓ + ℓ / 8 + ℓ / 8) := by simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · rw [deriv_coeff_nat_deg_le_lem_6]
    have h1 : (1 + h_lt_hyp_726) * ℓ + ℓ / 8 ≤ A * ℓ := by rw [hA]; nlinarith [abs_nonneg CoreArithmeticNs816]
    calc PolynomialRingsNs244 * MatrixLinearNs2180 ≤ Real.exp ((1 + h_lt_hyp_726) * ℓ) * Real.exp (ℓ / 8) :=
          mul_le_mul hP1 val_fld_2864 h_le_hyp_14490 (Real.exp_pos _).le
      _ = Real.exp ((1 + h_lt_hyp_726) * ℓ + ℓ / 8) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast; linarith)
  · exact (mul_le_mul_of_nonneg_left h_ne_zero_hyp_2010 (by positivity)).trans (hE _ _ (by linarith))
  · exact (mul_le_mul_of_nonneg_left h_ne_zero_hyp_2010 (by positivity)).trans (hE _ _ (by linarith))
  · have e : k₁ * u + u + 2 * u = (k₁ * u + u + u) + u := by ring
    rw [e]
    have h2 : CoreArithmeticNs1878 * IsValProdExistsPred * MatrixLinearNs2180 ≤ Real.exp (ℓ / 8 + ℓ / 8 + ℓ / 8) := by
      rw [Real.exp_add, Real.exp_add]
      exact mul_le_mul (mul_le_mul h_step_hyp_9322 h_le_hyp_5894 h_le_hyp_12794 (Real.exp_pos _).le) val_fld_2864 h_le_hyp_14490 (by positivity)
    calc ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * CoreArithmeticNs1878 * IsValProdExistsPred * MatrixLinearNs2180 =
          ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * (CoreArithmeticNs1878 * IsValProdExistsPred * MatrixLinearNs2180) := by ring
      _ ≤ ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * Real.exp (ℓ / 8 + ℓ / 8 + ℓ / 8) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := hE _ _ (by linarith)

theorem exp_le_lem_198 {A ℓ ArtinGaloisNs2082 CoreArithmeticNs1878 IsValProdExistsPred H s h_step_hyp_20608 : ℝ} (h_ne_zero_hyp_1368 : 0 ≤ A) (h_step_hyp_7750 : 0 ≤ ℓ) (log_le_fld_16 : ArtinGaloisNs2082 ≤ Real.exp ((A + 7) * ℓ))
    (h_step_hyp_9322 : CoreArithmeticNs1878 ≤ Real.exp (ℓ / 8)) (h_le_hyp_5894 : IsValProdExistsPred ≤ Real.exp (ℓ / 8)) (hH : H ≤ Real.exp h_step_hyp_20608)
    (h_le_hyp_9270 : 0 ≤ CoreArithmeticNs1878) (h_le_hyp_12794 : 0 ≤ IsValProdExistsPred) (h_ne_zero_hyp_280 : 0 ≤ H) (hs : (A + 8) * ℓ ≤ s * h_step_hyp_20608) (h_step_hyp_25244 : h_step_hyp_20608 ≤ s * h_step_hyp_20608) :
    ArtinGaloisNs2082 * CoreArithmeticNs1878 * IsValProdExistsPred * H ≤ Real.exp (3 * s * h_step_hyp_20608) := by
  have h1 : ArtinGaloisNs2082 * CoreArithmeticNs1878 * IsValProdExistsPred * H ≤ Real.exp ((A + 7) * ℓ) * Real.exp (ℓ / 8) * Real.exp (ℓ / 8) * Real.exp h_step_hyp_20608 :=
    mul_le_mul (mul_le_mul (mul_le_mul log_le_fld_16 h_step_hyp_9322 h_le_hyp_9270 (Real.exp_pos _).le) h_le_hyp_5894 h_le_hyp_12794 (by positivity)) hH h_ne_zero_hyp_280
      (by positivity)
  refine h1.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

end ArtinDedekindLSeries.Base.CoreArithmeticNs482
