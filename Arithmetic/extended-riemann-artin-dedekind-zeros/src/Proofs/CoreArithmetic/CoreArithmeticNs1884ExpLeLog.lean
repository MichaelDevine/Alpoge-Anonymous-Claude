module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs1884

theorem exp_le_of_log_lem {P E : ℝ} (hP : 0 < P) (h : Real.log P ≤ E) : P ≤ Real.exp E := by
  rw [← Real.exp_log hP]
  exact Real.exp_le_exp.2 h

theorem log_exp_le_lem_130 (k : ℕ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [← Real.log_pow, Real.exp_log (by positivity)]

theorem exp_le_of_log_prime_lem {y E : ℝ} (hy : 0 ≤ y) {k : ℕ} (hE : 0 ≤ E) (h : k * Real.log y ≤ E) :
    y ^ k ≤ Real.exp E := by
  rcases hy.eq_or_lt with h0 | h0
  · subst h0
    rcases k with _ | k
    · rw [pow_zero]
      exact Real.one_le_exp hE
    · rw [zero_pow (Nat.succ_ne_zero _)]
      exact (Real.exp_pos _).le
  · exact exp_le_of_log_lem (pow_pos h0 _) (by rw [Real.log_pow]; exact h)

theorem core_arithmetic_le_lem_2650 {a₁ A h_lt_hyp_726 : ℝ} {K c₀ c : ℕ} (h_lt_hyp_398 : 0 < h_lt_hyp_726) (hA : 0 ≤ A) (ha : 3 ≤ a₁)
    (hc : c = (⌈a₁⌉₊ * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈h_lt_hyp_726⌉₊ + 2000) :
    (2000 : ℝ) ≤ c ∧ a₁ * c₀ ≤ c ∧ (c₀ : ℝ) + h_lt_hyp_726 + 1 ≤ c ∧ A + 8 ≤ c ∧ a₁ + 1 ≤ c ∧ c₀ ≤ c := by
  have hcR : (c : ℝ) = ((⌈a₁⌉₊ : ℝ) * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈h_lt_hyp_726⌉₊ + 2000 := by
    rw [hc]; push_cast; ring
  have polynomial_rings_lt_lem_106 : a₁ ≤ (⌈a₁⌉₊ : ℝ) := Nat.le_ceil _
  have h_step_hyp_51472 : A + 8 ≤ (⌈A + 8⌉₊ : ℝ) := Nat.le_ceil _
  have h_le_hyp_5962 : h_lt_hyp_726 ≤ (⌈h_lt_hyp_726⌉₊ : ℝ) := Nat.le_ceil _
  have h_le_hyp_9722 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg c₀
  have polynomial_rings_eq_lem_1442 : 0 ≤ (⌈a₁⌉₊ : ℝ) * (2 * K + 1) * c₀ := by positivity
  have polynomial_rings_eq_lem_774 : 0 ≤ (⌈a₁⌉₊ : ℝ) * K * c₀ := by positivity
  have h1 := mul_le_mul_of_nonneg_right polynomial_rings_lt_lem_106 h_le_hyp_9722
  have hc0 : (c₀ : ℝ) ≤ c := by rw [hcR]; linarith
  refine ⟨by rw [hcR]; linarith, by rw [hcR]; linarith, by rw [hcR]; linarith, by rw [hcR]; linarith,
    by rw [hcR]; linarith, by exact_mod_cast hc0⟩

theorem log_le_lem_1030 {M x : ℝ} (hx : 100 ≤ x) (hM : 10 ≤ M) (h5 : M * Real.log x + 3 ≤ x) :
    1 ≤ Real.log x ∧ M ≤ x := by
  have h_le_hyp_5122 : 1 ≤ Real.log x := by
    have h_norm_lt_hyp_22 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) (show (16 : ℝ) ≤ x by linarith)
    have := Real.log_two_gt_d9
    linarith
  exact ⟨h_le_hyp_5122, by have := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ M) h_le_hyp_5122; linarith⟩

theorem log_le_lem_210 {ϑ M x : ℝ} {n : ℕ} (val_fld_2606 : 0 < ϑ) (hx : 1 ≤ x) (hn1 : x ^ ϑ ≤ n) (hn2 : (n : ℝ) ≤ x ^ (0.95 : ℝ))
    (matrix_linear_eq_lem_9940 : M ≤ x ^ ϑ) (matrix_linear_eq_lem_662 : M ≤ ϑ * Real.log x) :
    (0 : ℝ) < n ∧ M ≤ n ∧ (n : ℝ) ≤ x ∧ ϑ * Real.log x ≤ Real.log n ∧ M ≤ Real.log n ∧
      Real.log n ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 ϑ) hn1
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx (show (0.95 : ℝ) ≤ 1 by norm_num))
  have h_le_hyp_7124 : ϑ * Real.log x ≤ Real.log n := by
    rw [← Real.log_rpow hx0]; exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hn1
  exact ⟨core_arithmetic_le_lem_1142, matrix_linear_eq_lem_9940.trans hn1, hnx, h_le_hyp_7124, matrix_linear_eq_lem_662.trans h_le_hyp_7124, Real.log_le_log core_arithmetic_le_lem_1142 hnx⟩

theorem log_le_lem_404 {h_lt_hyp_726 : ℝ} {n : ℕ} (h_lt_hyp_398 : 0 < h_lt_hyp_726) (core_arithmetic_le_lem_1142 : (0 : ℝ) < n) (hL : Real.log 10 / h_lt_hyp_726 ≤ Real.log n) :
    ((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ = (n : ℝ) ^ h_lt_hyp_726 ∧ 0 < (n : ℝ) ^ (-h_lt_hyp_726) ∧
      Real.log ((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ = h_lt_hyp_726 * Real.log n ∧ 10 ≤ ((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ ∧ (n : ℝ) ^ (-h_lt_hyp_726) ≤ 1 / 10 := by
  have h_step_hyp_46390 : ((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ = (n : ℝ) ^ h_lt_hyp_726 := by rw [Real.rpow_neg core_arithmetic_le_lem_1142.le, inv_inv]
  have hε0 : 0 < (n : ℝ) ^ (-h_lt_hyp_726) := Real.rpow_pos_of_pos core_arithmetic_le_lem_1142 _
  have h_le_hyp_2984 : Real.log ((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ = h_lt_hyp_726 * Real.log n := by rw [h_step_hyp_46390, Real.log_rpow core_arithmetic_le_lem_1142]
  have h_le_hyp_3762 : 10 ≤ ((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ := by
    have h1 : Real.log 10 ≤ Real.log ((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ := by
      rw [h_le_hyp_2984]; rw [div_le_iff₀ h_lt_hyp_398] at hL; linarith
    have h3 := Real.exp_le_exp.2 h1
    rwa [Real.exp_log (by norm_num), Real.exp_log (inv_pos.2 hε0)] at h3
  refine ⟨h_step_hyp_46390, hε0, h_le_hyp_2984, h_le_hyp_3762, ?_⟩
  have := mul_inv_cancel₀ hε0.ne'
  nlinarith

theorem log_le_lem_628 {ε h_lt_hyp_726 x : ℝ} {n : ℕ} (core_arithmetic_le_lem_1142 : (0 : ℝ) < n) (hε0 : 0 < ε) (h_le_hyp_3762 : 10 ≤ ε⁻¹)
    (h_le_hyp_2984 : Real.log ε⁻¹ = h_lt_hyp_726 * Real.log n) (h_le_hyp_7124 : 1 ≤ Real.log n) (hx : 16 ≤ x) (h_le_hyp_7406 : ε⁻¹ ≤ x ^ h_lt_hyp_726) :
    (1 : ℝ) ≤ ⌈ε⁻¹ ^ 2⌉₊ ∧ Real.log (⌈ε⁻¹ ^ 2⌉₊ * n) ≤ (2 * h_lt_hyp_726 + 2) * Real.log n ∧
      (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ x ^ (2 * h_lt_hyp_726 + 1) := by
  have hx0 : 0 < x := by linarith
  have h_lt_hyp_470 : 0 < ε⁻¹ := inv_pos.2 hε0
  have h_le_hyp_3310 : (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ ε⁻¹ ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have h_le_hyp_14692 : ε⁻¹ ^ 2 ≤ ⌈ε⁻¹ ^ 2⌉₊ := Nat.le_ceil _
  have h_le_hyp_2576 : (1 : ℝ) ≤ ⌈ε⁻¹ ^ 2⌉₊ := by nlinarith
  have h_step_hyp_44066 : (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ 2 * ε⁻¹ ^ 2 := by nlinarith
  have hL2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  refine ⟨h_le_hyp_2576, ?_, ?_⟩
  · have h1 : Real.log (⌈ε⁻¹ ^ 2⌉₊ * n) ≤ Real.log (2 * ε⁻¹ ^ 2 * n) :=
      Real.log_le_log (mul_pos (by linarith) core_arithmetic_le_lem_1142) (mul_le_mul_of_nonneg_right h_step_hyp_44066 core_arithmetic_le_lem_1142.le)
    rw [Real.log_mul (mul_pos two_pos (pow_pos h_lt_hyp_470 2)).ne' core_arithmetic_le_lem_1142.ne', Real.log_mul (by norm_num) (pow_pos h_lt_hyp_470 2).ne',
      Real.log_pow, h_le_hyp_2984] at h1
    push_cast at h1
    linarith
  · have e : x ^ (2 * h_lt_hyp_726) = (x ^ h_lt_hyp_726) ^ 2 := by rw [mul_comm, Real.rpow_mul hx0.le, Real.rpow_two]
    have h1 : ε⁻¹ ^ 2 ≤ x ^ (2 * h_lt_hyp_726) := by rw [e];   exact pow_le_pow_left₀ h_lt_hyp_470.le h_le_hyp_7406 2
    rw [Real.rpow_add_one hx0.ne']
    have h3 : 0 ≤ x ^ (2 * h_lt_hyp_726) := (Real.rpow_pos_of_pos hx0 _).le
    nlinarith

theorem log_le_lem_932 {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ℓ ≤ (⌈ℓ / Real.log 2⌉₊ : ℝ) * Real.log 2 ∧ (⌈ℓ / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤ ℓ + Real.log 2 := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have := Nat.le_ceil (ℓ / Real.log 2)
    rwa [div_le_iff₀ hL2] at this
  · have := Nat.ceil_lt_add_one (div_nonneg hℓ hL2.le)
    have h' := (mul_lt_mul_of_pos_right this hL2).le
    rwa [add_mul, div_mul_cancel₀ _ hL2.ne', one_mul] at h'

end ArtinDedekindLSeries.Base.CoreArithmeticNs1884
