module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace aux_sym_10207.Base.ExpLogNs20

theorem exp_le_of_log_lem {P E : ℝ} (hP : 0 < P) (h : Real.log P ≤ E) : P ≤ Real.exp E := by
  rw [← Real.exp_log hP]
  exact Real.exp_le_exp.2 h

theorem exp_log_eq_lem_10 (k : ℕ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [← Real.log_pow, Real.exp_log (by positivity)]

theorem exp_le_lem_70 {y E : ℝ} (hy : 0 ≤ y) {k : ℕ} (hE : 0 ≤ E) (h : k * Real.log y ≤ E) :
    y ^ k ≤ Real.exp E := by
  rcases hy.eq_or_lt with h0 | h0
  · subst h0
    rcases k with _ | k
    · rw [pow_zero]
      exact Real.one_le_exp hE
    · rw [zero_pow (Nat.succ_ne_zero _)]
      exact (Real.exp_pos _).le
  · exact exp_le_of_log_lem (pow_pos h0 _) (by rw [Real.log_pow]; exact h)

theorem aux_le_lem_3991 {a₁ A h_step_18415 : ℝ} {K c₀ c : ℕ} (h_step_10439 : 0 < h_step_18415) (hA : 0 ≤ A) (ha : 3 ≤ a₁)
    (hc : c = (⌈a₁⌉₊ * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈h_step_18415⌉₊ + 2000) :
    (2000 : ℝ) ≤ c ∧ a₁ * c₀ ≤ c ∧ (c₀ : ℝ) + h_step_18415 + 1 ≤ c ∧ A + 8 ≤ c ∧ a₁ + 1 ≤ c ∧ c₀ ≤ c := by
  have hcR : (c : ℝ) = ((⌈a₁⌉₊ : ℝ) * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈h_step_18415⌉₊ + 2000 := by
    rw [hc]; push_cast; ring
  have aux_sym_4153 : a₁ ≤ (⌈a₁⌉₊ : ℝ) := Nat.le_ceil _
  have h_step_45589 : A + 8 ≤ (⌈A + 8⌉₊ : ℝ) := Nat.le_ceil _
  have h_step_21411 : h_step_18415 ≤ (⌈h_step_18415⌉₊ : ℝ) := Nat.le_ceil _
  have h_step_34625 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg c₀
  have aux_sym_2439 : 0 ≤ (⌈a₁⌉₊ : ℝ) * (2 * K + 1) * c₀ := by positivity
  have aux_sym_1386 : 0 ≤ (⌈a₁⌉₊ : ℝ) * K * c₀ := by positivity
  have h1 := mul_le_mul_of_nonneg_right aux_sym_4153 h_step_34625
  have hc0 : (c₀ : ℝ) ≤ c := by rw [hcR]; linarith
  refine ⟨by rw [hcR]; linarith, by rw [hcR]; linarith, by rw [hcR]; linarith, by rw [hcR]; linarith,
    by rw [hcR]; linarith, by exact_mod_cast hc0⟩

theorem log_le_lem_545 {M x : ℝ} (hx : 100 ≤ x) (hM : 10 ≤ M) (h5 : M * Real.log x + 3 ≤ x) :
    1 ≤ Real.log x ∧ M ≤ x := by
  have h_step_18414 : 1 ≤ Real.log x := by
    have h_step_17156 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) (show (16 : ℝ) ≤ x by linarith)
    have := Real.log_two_gt_d9
    linarith
  exact ⟨h_step_18414, by have := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ M) h_step_18414; linarith⟩

theorem log_le_lem_108 {ϑ M x : ℝ} {n : ℕ} (aux_sym_4395 : 0 < ϑ) (hx : 1 ≤ x) (hn1 : x ^ ϑ ≤ n) (hn2 : (n : ℝ) ≤ x ^ (0.95 : ℝ))
    (aux_sym_7858 : M ≤ x ^ ϑ) (aux_sym_755 : M ≤ ϑ * Real.log x) :
    (0 : ℝ) < n ∧ M ≤ n ∧ (n : ℝ) ≤ x ∧ ϑ * Real.log x ≤ Real.log n ∧ M ≤ Real.log n ∧
      Real.log n ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have aux_sym_1930 : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 ϑ) hn1
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx (show (0.95 : ℝ) ≤ 1 by norm_num))
  have h_step_25519 : ϑ * Real.log x ≤ Real.log n := by
    rw [← Real.log_rpow hx0]; exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hn1
  exact ⟨aux_sym_1930, aux_sym_7858.trans hn1, hnx, h_step_25519, aux_sym_755.trans h_step_25519, Real.log_le_log aux_sym_1930 hnx⟩

theorem log_le_lem_204 {h_step_18415 : ℝ} {n : ℕ} (h_step_10439 : 0 < h_step_18415) (aux_sym_1930 : (0 : ℝ) < n) (hL : Real.log 10 / h_step_18415 ≤ Real.log n) :
    ((n : ℝ) ^ (-h_step_18415))⁻¹ = (n : ℝ) ^ h_step_18415 ∧ 0 < (n : ℝ) ^ (-h_step_18415) ∧
      Real.log ((n : ℝ) ^ (-h_step_18415))⁻¹ = h_step_18415 * Real.log n ∧ 10 ≤ ((n : ℝ) ^ (-h_step_18415))⁻¹ ∧ (n : ℝ) ^ (-h_step_18415) ≤ 1 / 10 := by
  have h_step_40976 : ((n : ℝ) ^ (-h_step_18415))⁻¹ = (n : ℝ) ^ h_step_18415 := by rw [Real.rpow_neg aux_sym_1930.le, inv_inv]
  have hε0 : 0 < (n : ℝ) ^ (-h_step_18415) := Real.rpow_pos_of_pos aux_sym_1930 _
  have h_step_10978 : Real.log ((n : ℝ) ^ (-h_step_18415))⁻¹ = h_step_18415 * Real.log n := by rw [h_step_40976, Real.log_rpow aux_sym_1930]
  have h_step_13647 : 10 ≤ ((n : ℝ) ^ (-h_step_18415))⁻¹ := by
    have h1 : Real.log 10 ≤ Real.log ((n : ℝ) ^ (-h_step_18415))⁻¹ := by
      rw [h_step_10978]; rw [div_le_iff₀ h_step_10439] at hL; linarith
    have h3 := Real.exp_le_exp.2 h1
    rwa [Real.exp_log (by norm_num), Real.exp_log (inv_pos.2 hε0)] at h3
  refine ⟨h_step_40976, hε0, h_step_10978, h_step_13647, ?_⟩
  have := mul_inv_cancel₀ hε0.ne'
  nlinarith

theorem aux_le_lem_3998 {ε h_step_18415 x : ℝ} {n : ℕ} (aux_sym_1930 : (0 : ℝ) < n) (hε0 : 0 < ε) (h_step_13647 : 10 ≤ ε⁻¹)
    (h_step_10978 : Real.log ε⁻¹ = h_step_18415 * Real.log n) (h_step_25519 : 1 ≤ Real.log n) (hx : 16 ≤ x) (h_step_26519 : ε⁻¹ ≤ x ^ h_step_18415) :
    (1 : ℝ) ≤ ⌈ε⁻¹ ^ 2⌉₊ ∧ Real.log (⌈ε⁻¹ ^ 2⌉₊ * n) ≤ (2 * h_step_18415 + 2) * Real.log n ∧
      (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ x ^ (2 * h_step_18415 + 1) := by
  have hx0 : 0 < x := by linarith
  have h_step_12440 : 0 < ε⁻¹ := inv_pos.2 hε0
  have h_step_12081 : (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ ε⁻¹ ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have h_step_53165 : ε⁻¹ ^ 2 ≤ ⌈ε⁻¹ ^ 2⌉₊ := Nat.le_ceil _
  have h_step_9480 : (1 : ℝ) ≤ ⌈ε⁻¹ ^ 2⌉₊ := by nlinarith
  have h_step_38926 : (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ 2 * ε⁻¹ ^ 2 := by nlinarith
  have hL2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  refine ⟨h_step_9480, ?_, ?_⟩
  · have h1 : Real.log (⌈ε⁻¹ ^ 2⌉₊ * n) ≤ Real.log (2 * ε⁻¹ ^ 2 * n) :=
      Real.log_le_log (mul_pos (by linarith) aux_sym_1930) (mul_le_mul_of_nonneg_right h_step_38926 aux_sym_1930.le)
    rw [Real.log_mul (mul_pos two_pos (pow_pos h_step_12440 2)).ne' aux_sym_1930.ne', Real.log_mul (by norm_num) (pow_pos h_step_12440 2).ne',
      Real.log_pow, h_step_10978] at h1
    push_cast at h1
    linarith
  · have e : x ^ (2 * h_step_18415) = (x ^ h_step_18415) ^ 2 := by rw [mul_comm, Real.rpow_mul hx0.le, Real.rpow_two]
    have h1 : ε⁻¹ ^ 2 ≤ x ^ (2 * h_step_18415) := by rw [e];   exact pow_le_pow_left₀ h_step_12440.le h_step_26519 2
    rw [Real.rpow_add_one hx0.ne']
    have h3 : 0 ≤ x ^ (2 * h_step_18415) := (Real.rpow_pos_of_pos hx0 _).le
    nlinarith

theorem log_le_lem_490 {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ℓ ≤ (⌈ℓ / Real.log 2⌉₊ : ℝ) * Real.log 2 ∧ (⌈ℓ / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤ ℓ + Real.log 2 := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have := Nat.le_ceil (ℓ / Real.log 2)
    rwa [div_le_iff₀ hL2] at this
  · have := Nat.ceil_lt_add_one (div_nonneg hℓ hL2.le)
    have h' := (mul_lt_mul_of_pos_right this hL2).le
    rwa [add_mul, div_mul_cancel₀ _ hL2.ne', one_mul] at h'

end aux_sym_10207.Base.ExpLogNs20
