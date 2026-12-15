module

public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.CoreArithmeticNs2766PolynomialRingsLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1884ExpLeLog
public import Proofs.CoreArithmetic.CoreArithmeticNs482LogExpLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

set_option maxHeartbeats 800000 in
theorem choice : ∀ h_lt_hyp_726 : ℝ, 0 < h_lt_hyp_726 → ∀ CoreArithmeticNs816 : ℝ, ∃ C ArtinGaloisNs2926 : ℝ, CoreArithmeticNs816 ≤ C ∧
    ∀ ϑ h₀ a : ℝ, 0 < ϑ → 0 < h₀ → ∀ C₁ K c₀ : ℕ, ∃ (a' : ℝ) (c : ℕ), c₀ ≤ c ∧
    ∀ ce : ℕ, 20 ≤ ce → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ N eq eq₁ : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧
      (CoreArithmeticNs816 + 2 * h_lt_hyp_726) * n * Real.log n ≤ eq₁ * Real.log 2 ∧ (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n ∧
    ∀ (sc : CoreArithmeticNs3364) (h : ℝ), ConvexMeasureNs1532.LogStruct46 ce c B x sc h → n ≤ sc.n → sc.n ≤ 2000 * n →
    ∃ (Θ : ℝ) (kl val_fld_1420 ArtinGaloisNs2082 R W : ℕ),
      CoreArithmeticNs1966 ce C₁ c₀ B x sc h η ((n : ℝ) ^ (-h_lt_hyp_726)) Θ n ⌈((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ ^ 2⌉₊ kl val_fld_1420 ArtinGaloisNs2082 R ∧
      x ≤ Θ ∧ (R : ℝ) ≤ coreArithmeticDef_2856 h * Θ ^ (C₁ + 1) ∧ Real.log ArtinGaloisNs2082 ≤ ArtinGaloisNs2926 * n * Real.log n ∧
      ((C₁ : ℝ) / (n : ℝ) ^ (-h_lt_hyp_726)) ^ n * sc.T ^ c₀ ≤ ((2 ^ eq₁ : ℕ) : ℝ) ∧
      ((2 ^ eq₁ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ eq : ℕ) : ℝ) ∧
      ((2 ^ eq : ℕ) : ℝ) * sc.T ^ 10 ≤ W ∧
      (W : ℝ) * (C₁ : ℝ) ^ n * ((⌈((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ ^ 2⌉₊ : ℝ) * n) ^ C₁ * sc.T ^ c₀ ≤ ArtinGaloisNs2082 ∧
      (ArtinGaloisNs2082 : ℝ) * (C₁ : ℝ) ^ n * ((⌈((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ ^ 2⌉₊ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₀ ≤
        Real.exp (3 * sc.n * Real.log sc.Y) ∧
      Θ ^ (2 * K) ≤ N ∧ (N : ℝ) ≤ Θ ^ (2 * K + 1) := by
  intro h_lt_hyp_726 h_lt_hyp_398 CoreArithmeticNs816
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |CoreArithmeticNs816| + 2 * h_lt_hyp_726 + 4 := ⟨_, rfl⟩
  have h_ne_zero_hyp_1368 : 0 ≤ A := by rw [hA]; linarith [abs_nonneg CoreArithmeticNs816]
  refine ⟨A + 3, A + 7, by rw [hA]; linarith [le_abs_self CoreArithmeticNs816], ?_⟩
  intro ϑ h₀ a val_fld_2606 hh₀ C₁ K c₀
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = |a| + 2 * h_lt_hyp_726 + 3 := ⟨_, rfl⟩
  have h_le_hyp_2598 : 3 ≤ a₁ := by rw [ha₁]; linarith [abs_nonneg a]
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (⌈a₁⌉₊ * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈h_lt_hyp_726⌉₊ + 2000 :=
    ⟨_, rfl⟩
  obtain ⟨hc1, hca, h_mvpoly_poly_eq_hyp_36, h_step_hyp_61688, h_step_hyp_16886, h_le_hyp_14098⟩ := CoreArithmeticNs1884.core_arithmetic_le_lem_2650 h_lt_hyp_398 h_ne_zero_hyp_1368 h_le_hyp_2598 hc
  refine ⟨a₁ * (2 * K + 1), c, h_le_hyp_14098, ?_⟩
  intro ce hce B
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have val_fld_4048 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have witt_subspace_eq_lem_336 : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_182 : 0 ≤ 8 * (C₁ : ℝ) * (2 * h_lt_hyp_726 + 2) := by positivity
  have matrix_linear_ne_zero_lem_334 : 0 ≤ 8 * ((c₀ : ℝ) + 10) * |B| / ϑ := by positivity
  have core_arithmetic_exists_lem_1208 : 0 ≤ 8 * |Real.log C₁| := by positivity
  have polynomial_rings_eq_lem_2634 : 0 ≤ Real.log 10 / h_lt_hyp_726 := div_nonneg val_fld_4048.le h_lt_hyp_398.le
  have core_arithmetic_eq_lem_8902 : 0 ≤ (A + 5) * Real.log 2 := mul_nonneg (by linarith) hL2.le
  have h_le_hyp_9824 : 0 ≤ |B| := abs_nonneg B
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |B| + h_lt_hyp_726 + C₁ + (A + 7) + 8 * (C₁ : ℝ) * (2 * h_lt_hyp_726 + 2) +
      8 * ((c₀ : ℝ) + 10) * |B| / ϑ + 8 * |Real.log C₁| + Real.log 10 / h_lt_hyp_726 + (A + 5) * Real.log 2 + 10 :=
    ⟨_, rfl⟩
  have val_fld_5832 : |B| ≤ M := by rw [hM]; linarith
  have h_le_hyp_15450 : h_lt_hyp_726 ≤ M := by rw [hM]; linarith
  have h_le_hyp_8078 : (C₁ : ℝ) ≤ M := by rw [hM]; linarith
  have h_mem_hyp_444 : A + 7 ≤ M := by rw [hM]; linarith
  have h_step_hyp_17958 : 8 * (C₁ : ℝ) * (2 * h_lt_hyp_726 + 2) ≤ M := by rw [hM]; linarith
  have h_step_hyp_49096 : 8 * ((c₀ : ℝ) + 10) * |B| / ϑ ≤ M := by rw [hM]; linarith
  have h_log_abs_le_hyp_20 : 8 * |Real.log C₁| ≤ M := by rw [hM]; linarith
  have h_log_le_hyp_984 : Real.log 10 / h_lt_hyp_726 ≤ M := by rw [hM]; linarith
  have h_log_le_hyp_846 : (A + 5) * Real.log 2 ≤ M := by rw [hM]; linarith
  have h_le_hyp_11630 : 10 ≤ M := by rw [hM]; linarith
  clear core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 polynomial_rings_eq_lem_2634 core_arithmetic_eq_lem_8902 hM
  obtain ⟨x₀, hx₀⟩ := CoreArithmeticNs2766.polynomial_rings_le_lem_1582 h₀ ϑ M hh₀ val_fld_2606
  refine ⟨x₀, fun x hx η h_le_hyp_6070 h_step_hyp_33804 n hn1 hn2 => ?_⟩
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := hx₀ x hx
  have h_le_hyp_1736 : (100 : ℝ) ≤ x :=
    ((by norm_num : (100 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans e1
  have h_eq_hyp_6070 : (10 : ℝ) ^ 5000 ≤ x ∨ False := Or.inl e1
  clear e1 hx₀
  obtain ⟨h_le_hyp_5122, h_step_hyp_480⟩ := CoreArithmeticNs1884.log_le_lem_1030 h_le_hyp_1736 h_le_hyp_11630 matrix_linear_eq_lem_8308
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_step_hyp_55622 : (16 : ℝ) ≤ x := by linarith
  have h_log_le_hyp_978 : 0 ≤ Real.log x := by linarith
  have hrp : ∀ {y z : ℝ}, y ≤ z → x ^ y ≤ x ^ z := fun h => Real.rpow_le_rpow_of_exponent_le hx1 h
  obtain ⟨core_arithmetic_le_lem_1142, h_le_hyp_11278, hnx, h_le_hyp_7124, h_step_hyp_58962, h_step_hyp_50764⟩ := CoreArithmeticNs1884.log_le_lem_210 val_fld_2606 hx1 hn1 hn2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  obtain ⟨h_step_hyp_46390, hε0, h_le_hyp_2984, h_le_hyp_3762, h_le_hyp_10118⟩ := CoreArithmeticNs1884.log_le_lem_404 h_lt_hyp_398 core_arithmetic_le_lem_1142 (h_log_le_hyp_984.trans h_step_hyp_58962)
  set ε : ℝ := (n : ℝ) ^ (-h_lt_hyp_726) with hε
  have h_log_le_hyp_60 : 1 ≤ Real.log n := by linarith
  have h_le_hyp_7406 : ε⁻¹ ≤ x ^ h_lt_hyp_726 := by rw [h_step_hyp_46390]; exact Real.rpow_le_rpow core_arithmetic_le_lem_1142.le hnx h_lt_hyp_398.le
  obtain ⟨h_le_hyp_2576, h_step_hyp_26358, h_step_hyp_36628⟩ := CoreArithmeticNs1884.log_le_lem_628 core_arithmetic_le_lem_1142 hε0 h_le_hyp_3762 h_le_hyp_2984 h_log_le_hyp_60 h_step_hyp_55622 h_le_hyp_7406
  set κ : ℕ := ⌈ε⁻¹ ^ 2⌉₊ with hκ
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = x ^ a₁ := ⟨_, rfl⟩
  have prop_fld_1712 : x ≤ Θ := by rw [hΘ]; simpa using hrp (show (1 : ℝ) ≤ a₁ by linarith)
  have h_le_hyp_1982 : x ^ 2 ≤ Θ := by rw [hΘ, ← Real.rpow_two]; exact hrp (by linarith)
  have h_le_hyp_4042 : (κ : ℝ) ≤ Θ := h_step_hyp_36628.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith [abs_nonneg a]))
  have h_le_hyp_13772 : ε⁻¹ ≤ Θ := h_le_hyp_7406.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith [abs_nonneg a]))
  have h_le_hyp_1174 : (n : ℝ) ≤ Θ := hnx.trans prop_fld_1712
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (n : ℝ) * Real.log n := ⟨_, rfl⟩
  have h_step_hyp_7750 : 0 ≤ ℓ := by rw [hℓ]; exact mul_nonneg core_arithmetic_le_lem_1142.le (by linarith)
  have h_log_le_hyp_1064 : Real.log n ≤ ℓ := by rw [hℓ]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have h_log_le_hyp_844 : (A + 5) * Real.log 2 ≤ ℓ := by linarith
  have h_step_hyp_6322 : ℓ ≤ n * Real.log x := by rw [hℓ]; exact mul_le_mul_of_nonneg_left h_step_hyp_50764 core_arithmetic_le_lem_1142.le
  have h_step_hyp_4418 : n * (ϑ * Real.log x) ≤ ℓ := by rw [hℓ]; exact mul_le_mul_of_nonneg_left h_le_hyp_7124 core_arithmetic_le_lem_1142.le
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = ⌈ℓ / Real.log 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨hu1, hu2⟩ := CoreArithmeticNs1884.log_le_lem_932 h_step_hyp_7750
  rw [← hu] at hu1 hu2
  obtain ⟨k₁, hk⟩ : ∃ k₁ : ℕ, k₁ = ⌈A⌉₊ := ⟨_, rfl⟩
  have schemes_curves_mem_lem_272 : A ≤ k₁ := by rw [hk]; exact Nat.le_ceil A
  have core_arithmetic_eq_lem_1694 : (k₁ : ℝ) ≤ A + 1 := by rw [hk]; exact (Nat.ceil_lt_add_one h_ne_zero_hyp_1368).le
  have h_le_hyp_14520 : 0 ≤ (u : ℝ) * Real.log 2 := by positivity
  have h_eq_hyp_7612 : 1 ≤ Θ ^ (2 * K) := one_le_pow₀ (by linarith)
  have h_abs_le_hyp_192 : (⌈Θ ^ (2 * K)⌉₊ : ℝ) ≤ Θ ^ (2 * K + 1) := by
    have h1 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Θ ^ (2 * K))).le
    have h2 : Θ ^ (2 * K) * 2 ≤ Θ ^ (2 * K) * Θ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [pow_succ]
    linarith
  refine ⟨⌈Θ ^ (2 * K)⌉₊, k₁ * u + u, k₁ * u, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ ⌈Θ ^ (2 * K)⌉₊ := h_eq_hyp_7612.trans (Nat.le_ceil _)
    exact_mod_cast this
  · calc (⌈Θ ^ (2 * K)⌉₊ : ℝ) ≤ Θ ^ (2 * K + 1) := h_abs_le_hyp_192
      _ = x ^ (a₁ * (2 * K + 1)) := by
        rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        push_cast
        ring_nf
  · have e : (CoreArithmeticNs816 + 2 * h_lt_hyp_726) * n * Real.log n = (CoreArithmeticNs816 + 2 * h_lt_hyp_726) * ℓ := by rw [hℓ]; ring
    rw [e]
    have h1 : A * ℓ ≤ k₁ * (u * Real.log 2) := mul_le_mul schemes_curves_mem_lem_272 hu1 h_step_hyp_7750 (Nat.cast_nonneg _)
    have h2 : (CoreArithmeticNs816 + 2 * h_lt_hyp_726) * ℓ ≤ A * ℓ :=
      mul_le_mul_of_nonneg_right (by rw [hA]; linarith [le_abs_self CoreArithmeticNs816])              h_step_hyp_7750
    push_cast
    linarith
  · have e : (A + 3) * n * Real.log n = (A + 3) * ℓ := by rw [hℓ]; ring
    rw [e]
    have h1 : ((k₁ : ℝ) + 1) * (u * Real.log 2) ≤ (A + 2) * (ℓ + Real.log 2) :=
      mul_le_mul (by linarith) hu2 h_le_hyp_14520 (by linarith)
    push_cast
    linarith
  intro sc h hS hs1 det_eq_lem_132
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc1
  obtain ⟨val_fld_5822, h_step_hyp_16180, h_eq_hyp_1070, h_le_hyp_4734, h_step_hyp_29338, h_step_hyp_58056, h_ne_zero_hyp_832, h_step_hyp_52804, h_step_hyp_28496⟩ := CoreArithmeticNs482.log_exp_le_lem_172 hx1 hc0 hS
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_log_le_hyp_154 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_le_hyp_4734
  have h_log_le_hyp_530 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_lt_hyp_1032 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_le_hyp_6070
  have h_le_hyp_1548 : η ≤ 1 / 50 := h_step_hyp_33804.trans e2
  have h_le_hyp_3008 : η⁻¹ ≤ x ^ |a| := by
    have h1 : η⁻¹ ≤ (x ^ (-a))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hx0 _) h_le_hyp_6070
    rw [Real.rpow_neg hx0.le, inv_inv] at h1
    exact h1.trans (hrp (le_abs_self a))
  have h_log_le_hyp_600 : 0 ≤ Real.log ε⁻¹ := by rw [h_le_hyp_2984]; exact mul_nonneg h_lt_hyp_398.le (by linarith)
  have h_log_le_hyp_24 : Real.log ε⁻¹ ≤ h_lt_hyp_726 * Real.log x := by rw [h_le_hyp_2984]; exact mul_le_mul_of_nonneg_left h_step_hyp_50764 h_lt_hyp_398.le
  obtain ⟨h_mem_hyp_874, h_mem_hyp_2884, h_lt_hyp_672⟩ := CoreArithmeticNs482.core_arithmetic_prop_of_log_abs_lem_2 hS infPlaceFinPlaceDiscrDef h_lt_hyp_1032 h_le_hyp_1548 h_step_hyp_55622 h_le_hyp_5122 h_lt_hyp_398 h_le_hyp_15450 matrix_linear_eq_lem_8308 h_le_hyp_3008 h_log_le_hyp_600 h_log_le_hyp_24
    h_le_hyp_14098 h_mvpoly_poly_eq_hyp_36 (by rw [ha₁] at h_step_hyp_16886; linarith)
  have h_ne_zero_hyp_872 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) h_log_le_hyp_978
  have h_card_le_hyp_130 : |B| * Real.log x ≤ M * Real.log x := mul_le_mul_of_nonneg_right val_fld_5832 h_log_le_hyp_978
  have h_log_le_hyp_654 : Real.log sc.Y ≤ M * Real.log x := by linarith [hS.log_le_fld_68]
  have h_le_hyp_9384 : Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) := le_mul_of_one_le_left h_log_le_hyp_154 (by linarith)
  have h_log_hyp_92 : Real.log (h * sc.T) ≤ |B| * Real.log x := by linarith [hS.log_le_fld_68]
  have h_log_le_hyp_316 : ((c₀ : ℝ) + 10) * Real.log sc.T ≤ ℓ / 8 := by
    have h1 : 8 * ((c₀ : ℝ) + 10) * |B| / ϑ ≤ n := h_step_hyp_49096.trans h_le_hyp_11278
    rw [div_le_iff₀ val_fld_2606] at h1
    have h2 : ((c₀ : ℝ) + 10) * Real.log sc.T ≤ ((c₀ : ℝ) + 10) * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left (h_ne_zero_hyp_832.trans h_log_hyp_92) (by positivity)
    have h3 : 8 * ((c₀ : ℝ) + 10) * |B| * Real.log x ≤ n * ϑ * Real.log x := mul_le_mul_of_nonneg_right h1 h_log_le_hyp_978
    linarith
  have h_le_hyp_7990 : (C₁ : ℝ) ≤ n := h_le_hyp_8078.trans h_le_hyp_11278
  have h_log_le_hyp_14 : (C₁ : ℝ) * Real.log (κ * n) ≤ ℓ / 8 := by
    have h1 : 8 * (C₁ : ℝ) * (2 * h_lt_hyp_726 + 2) ≤ n := h_step_hyp_17958.trans h_le_hyp_11278
    have h2 : (C₁ : ℝ) * Real.log (κ * n) ≤ C₁ * ((2 * h_lt_hyp_726 + 2) * Real.log n) := mul_le_mul_of_nonneg_left h_step_hyp_26358 witt_subspace_eq_lem_336
    have h3 : 8 * (C₁ : ℝ) * (2 * h_lt_hyp_726 + 2) * Real.log n ≤ n * Real.log n :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    rw [hℓ]
    linarith
  have h_log_exp_le_hyp : (C₁ : ℝ) ≤ Real.exp (Real.log n / 8) := by
    rcases Nat.eq_zero_or_pos C₁ with h0 | h0
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · have val_fld_5594 : (0 : ℝ) < C₁ := by exact_mod_cast h0
      refine CoreArithmeticNs1884.exp_le_of_log_lem             val_fld_5594 ?_
      have := le_abs_self (Real.log C₁)
      linarith
  have val_fld_2826 : (C₁ : ℝ) ^ n ≤ Real.exp (ℓ / 8) := by
    calc (C₁ : ℝ) ^ n ≤ Real.exp (Real.log n / 8) ^ n := pow_le_pow_left₀ witt_subspace_eq_lem_336 h_log_exp_le_hyp n
      _ = Real.exp (ℓ / 8) := by rw [← Real.exp_nat_mul, hℓ]; congr 1; ring
  have val_fld_1674 : ((κ : ℝ) * n) ^ C₁ ≤ Real.exp (ℓ / 8) :=
    CoreArithmeticNs1884.exp_le_of_log_prime_lem (by positivity) (by linarith) h_log_le_hyp_14
  have val_fld_2138 : sc.T ^ c₀ ≤ Real.exp (ℓ / 8) := CoreArithmeticNs1884.exp_le_of_log_prime_lem val_fld_2864.le (by linarith) (by linarith)
  have val_fld_2596 : sc.T ^ 10 ≤ Real.exp (ℓ / 8) :=
    CoreArithmeticNs1884.exp_le_of_log_prime_lem val_fld_2864.le (by linarith)
      (by push_cast; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c₀) h_log_le_hyp_530])
  have val_fld_3886 : ∀ k : ℕ, ((C₁ : ℝ) / ε) ^ k ≤ Real.exp (k * ((1 + h_lt_hyp_726) * Real.log n)) := by
    intro k
    refine CoreArithmeticNs1884.exp_le_of_log_prime_lem (div_nonneg witt_subspace_eq_lem_336 hε0.le)
      (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (by linarith) (by linarith))) ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    rcases Nat.eq_zero_or_pos C₁ with h0 | h0
    · rw [h0, Nat.cast_zero, zero_div, Real.log_zero]
      exact mul_nonneg (by linarith) (by linarith)
    · have val_fld_5594 : (0 : ℝ) < C₁ := by exact_mod_cast h0
      rw [div_eq_mul_inv, Real.log_mul   val_fld_5594.ne' (inv_pos.2 hε0).ne', h_le_hyp_2984]
      have := Real.log_le_log val_fld_5594 h_le_hyp_7990
      linarith
  have h_exp_le_hyp_106 : ((C₁ : ℝ) / ε) ^ n ≤ Real.exp ((1 + h_lt_hyp_726) * ℓ) := (val_fld_3886 n).trans_eq (by rw [hℓ]; ring_nf)
  have h_exp_le_hyp_96 : ((C₁ : ℝ) / ε) ^ (2 * n) ≤ Real.exp ((2 + 2 * h_lt_hyp_726) * ℓ) :=
    (val_fld_3886 (2 * n)).trans_eq (by rw [hℓ]; push_cast; ring_nf)
  obtain ⟨h_log_le_hyp_198, log_le_fld_16, h_exp_le_hyp_112, h_eq_hyp_1426, h_eq_hyp_3754, h_step_hyp_53056, h_le_hyp_11080⟩ := CoreArithmeticNs482.absDef_170 hA h_lt_hyp_398 h_step_hyp_7750 h_log_le_hyp_844 schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 hu1 hu2 h_exp_le_hyp_106 h_exp_le_hyp_96
    val_fld_2826 val_fld_1674 val_fld_2138 val_fld_2596 (pow_nonneg (div_nonneg witt_subspace_eq_lem_336 hε0.le) _) (by positivity) (by positivity) (pow_nonneg val_fld_2864.le _)
  have h_log_hyp_462 : Real.log (((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ)) ≤ (A + 7) * n * Real.log n := by
    rw [log_le_fld_16, Real.log_exp, show (A + 7) * n * Real.log n = (A + 7) * ℓ by rw [hℓ]; ring]
    exact h_log_le_hyp_198
  have h_log_hyp_292 : Real.log (((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ)) ≤ Θ := by
    rw [log_le_fld_16, Real.log_exp]
    have h1 : (A + 7) * ℓ ≤ M * ℓ := mul_le_mul_of_nonneg_right h_mem_hyp_444 h_step_hyp_7750
    have h2 : ℓ ≤ x * Real.log x := h_step_hyp_6322.trans (mul_le_mul_of_nonneg_right hnx h_log_le_hyp_978)
    have h3 : M * ℓ ≤ M * (x * Real.log x) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : 0 ≤ M * Real.log x := mul_nonneg (by linarith) h_log_le_hyp_978
    linarith
  have h_le_hyp_15186 : (sc.n : ℝ) * Real.log sc.Y ≤ x ^ 2 :=
    (mul_le_mul h_step_hyp_28496 h_log_le_hyp_654 h_step_hyp_29338 (by linarith)).trans core_arithmetic_eq_lem_18972
  have h_step_hyp_58010 : x ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_step_hyp_40218 : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.artin_galois_le_lem_1846
    have h1 : (x ^ (c : ℝ)) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hx0 _).le h_step_hyp_40218 (by norm_num)
    rw [← Real.rpow_mul hx0.le] at h1
    refine le_trans ?_ h1
    rw [← Real.rpow_two]
    exact hrp (by linarith)
  have h_step_hyp_45116 : sc.e ≤ sc.T ^ (-20 : ℝ) := by
    rw [hS.polynomial_rings_iff_lem_178, Real.rpow_neg val_fld_2864.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 hce)
  have h_eq_hyp_7168 : Θ ^ c₀ ≤ sc.T := by
    have h_step_hyp_40218 : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.artin_galois_le_lem_1846
    rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact (hrp hca).trans h_step_hyp_40218
  have hϖ : (coreArithmeticDef_2856 h : ℝ) = 2 / 5 * h := by rw [coreArithmeticDef_2856, Real.coe_toNNReal _ (by linarith)]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈(coreArithmeticDef_2856 h : ℝ) * Θ ^ C₁⌉₊ := ⟨_, rfl⟩
  have h_step_hyp_35234 : (R : ℝ) ≤ (coreArithmeticDef_2856 h : ℝ) * Θ ^ (C₁ + 1) := by
    have h_le_hyp_9236 : 1 ≤ Θ ^ C₁ := one_le_pow₀ (by linarith)
    have hy : 1 ≤ (coreArithmeticDef_2856 h : ℝ) * Θ ^ C₁ := by
      rw [hϖ]
      have : (1 : ℝ) ≤ 2 / 5 * h := by linarith [sc.artin_galois_le_lem_1846]
      exact one_le_mul_of_one_le_of_one_le this h_le_hyp_9236
    have h1 : (R : ℝ) ≤ (coreArithmeticDef_2856 h : ℝ) * Θ ^ C₁ + 1 := by
      rw [hR]; exact (Nat.ceil_lt_add_one (by linarith)).le
    have h2 : (coreArithmeticDef_2856 h : ℝ) * Θ ^ C₁ * 2 ≤ (coreArithmeticDef_2856 h : ℝ) * Θ ^ C₁ * Θ :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [pow_succ, ← mul_assoc]
    linarith
  have h_le_hyp_2116 : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₀ ≤
      Real.exp (3 * sc.n * Real.log sc.Y) := by
    have h_le_hyp_14786 : (h * sc.T) ^ c₀ ≤ Real.exp (Real.log sc.Y) :=
      CoreArithmeticNs1884.exp_le_of_log_prime_lem (by linarith) h_step_hyp_29338
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_14098) h_log_le_hyp_154).trans h_step_hyp_58056)
    have h_step_hyp_6890 : (A + 8) * Real.log x ≤ Real.log sc.Y := by
      have h1 := mul_le_mul_of_nonneg_right h_step_hyp_61688 h_log_le_hyp_978
      linarith
    have hsn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
    have linear_recurrence_eq_lem_486 : (A + 8) * ℓ ≤ (A + 8) * (n * Real.log x) := mul_le_mul_of_nonneg_left h_step_hyp_6322 (by linarith)
    have linear_recurrence_eq_lem_500 : n * ((A + 8) * Real.log x) ≤ n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_step_hyp_6890 core_arithmetic_le_lem_1142.le
    have linear_recurrence_eq_lem_320 : (n : ℝ) * Real.log sc.Y ≤ sc.n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs1) h_step_hyp_29338
    have h_exp_le_hyp_8 : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) ≤ Real.exp ((A + 7) * ℓ) := by
      rw [log_le_fld_16]; exact Real.exp_le_exp.2 h_log_le_hyp_198
    exact CoreArithmeticNs482.exp_le_lem_198 h_ne_zero_hyp_1368 h_step_hyp_7750 h_exp_le_hyp_8 val_fld_2826 val_fld_1674 h_le_hyp_14786 (by positivity) (by positivity)
      (pow_nonneg (by linarith) _) (by linarith) (le_mul_of_one_le_left h_step_hyp_29338 hsn)
  have h_log_hyp_98 : CoreArithmeticNs1966 ce C₁ c₀ B x sc h η ε Θ n κ ⌈Real.log ε⁻¹ / η⌉₊ ⌈Real.log 2 / η⌉₊
      (2 ^ (k₁ * u + u + 2 * u)) R :=
    { prime_val_lt_lem_2 := ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.core_arithmetic_prop_lem_3648 hx1 h_le_hyp_14098 hS
      hh := infPlaceFinPlaceDiscrDef
      hη := h_lt_hyp_1032
      val_fld_128 := h_le_hyp_1548
      wide := h_mem_hyp_874
      prop_fld_1720 := h_lt_hyp_672
      polynomial_rings_exists_lem_300 := by
        unfold ConvexMeasureNs1482.IsTendstoEqPred20
        exact ⟨h_eq_hyp_6070.elim (fun h5 => h5.trans h_step_hyp_16180) False.elim, h_le_hyp_15186.trans h_step_hyp_58010, h_step_hyp_45116⟩
      prop_fld_1062 := h_mem_hyp_2884
      prop_fld_194 := by
        have : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
        omega
      ε_pos := hε0
      card_le_lem_534 := h_le_hyp_10118
      prop_fld_498 := rfl
      m_pos := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
      combinatorics_graph_le_lem_680 := hs1
      prop_fld_2256 := h_le_hyp_1174
      prop_fld_1410 := h_le_hyp_4042
      prop_fld_2344 := h_le_hyp_13772
      log_le_fld_52 := by linarith
      core_arithmetic_le_lem_686 := by linarith
      prop_fld_1952 := h_eq_hyp_7168
      prop_fld_1402 := by linarith
      log_le_fld_36 := h_le_hyp_15186.trans h_le_hyp_1982
      log_le_fld_6 := by linarith
      prop_fld_134 := h_le_hyp_3008.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith))
      log_eq_fld_2 := rfl
      core_arithmetic_ne_lem_212 := rfl
      convex_measure_le_lem_1188 := h_exp_le_hyp_112
      exp_le_lem_612 := h_log_hyp_292
      prop_fld_1190 := by rw [hR]; exact Nat.le_ceil _ }
  exact ⟨Θ, ⌈Real.log ε⁻¹ / η⌉₊, ⌈Real.log 2 / η⌉₊, 2 ^ (k₁ * u + u + 2 * u), R, 2 ^ (k₁ * u + u + u), h_log_hyp_98,
    prop_fld_1712, h_step_hyp_35234, h_log_hyp_462, h_eq_hyp_1426, h_eq_hyp_3754, h_step_hyp_53056, h_le_hyp_11080, h_le_hyp_2116, Nat.le_ceil _, h_abs_le_hyp_192⟩

end ArtinDedekindLSeries.Base
