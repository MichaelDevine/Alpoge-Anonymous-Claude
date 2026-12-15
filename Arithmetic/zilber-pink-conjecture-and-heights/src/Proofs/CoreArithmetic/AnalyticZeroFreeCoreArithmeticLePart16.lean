module
public import Mathlib

@[expose] public section

namespace AnalyticZeroFree

theorem core_arithmetic_le_of_exp_prime_lem (c : ℕ) (q₀ : Nat.Primes) {n n₁ k : ℕ} {T τ Y β : ℝ} (hn : n ≤ n₁)
    (hT : (n : ℝ) + 2 ≤ T) (hq₀ : ((q₀ : ℕ) : ℝ) ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hβ : 1 ≤ β) (h_mem_hyp_2884 : β⁻¹ ≤ τ)
    (hY : 1 ≤ Y) (polynomial_rings_le_of_mvpoly_poly_lem_152 : Y ^ n₁ * (β * T) ^ (10 * (c + 5) * (n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k)
    (mvpoly_poly_ideal_exists_lem_42 : ((q₀ : ℕ) : ℝ) ^ (2 * k * (n₁ + 2)) ≤ Real.exp T) :
    ∃ b b₀ b₁ : ℕ, 1 ≤ b ∧ 2 * b * n ≤ b₁ ∧ b₁ + 2 * b * n + b ≤ b₀ ∧ 2 * b * n + n + 4 * b ≤ b₀ ∧
      2 * b * n + b₀ = k ∧ T ^ c ≤ ((q₀ : ℕ) : ℝ) ^ b ∧ 8 * ((n : ℝ) + 1) / ((q₀ : ℕ) : ℝ) ^ b ≤ τ ∧
      32 * ((n : ℝ) + 1) * Y ^ n₁ ≤ τ * ((q₀ : ℕ) : ℝ) ^ b₁ ∧ Y ^ n₁ * (β * T) ^ c ≤ ((q₀ : ℕ) : ℝ) ^ b₁ ∧
      ((n : ℝ) + 2) * (2 * b * n + b + b₀ + b₁) * Real.log (q₀ : ℕ) ≤ T := by
  classical
  set q : ℝ := ((q₀ : ℕ) : ℝ) with h_step_hyp_4582
  set B : ℝ := β * T with h_step_hyp_21066
  have norm_le_lem_540 : (2 : ℝ) ≤ q := by
    have h := q₀.2.two_le
    rw [h_step_hyp_4582]
    exact_mod_cast h
  have polynomial_rings_eq_lem_774 : (1 : ℝ) < q := by linarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by linarith
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := n.cast_nonneg
  have val_fld_6406 : (2 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_ne_zero_hyp_1696 : (0 : ℝ) < β := by linarith
  have h_step_hyp_44922 : T ≤ B := le_mul_of_one_le_left val_fld_2864.le hβ
  have val_fld_2436 : (2 : ℝ) ≤ B := le_trans val_fld_6406 h_step_hyp_44922
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have h_step_hyp_45578 : q ≤ B := le_trans hq₀ h_step_hyp_44922
  have h_step_hyp_38728 : 1 ≤ τ * β := by
    have h := mul_le_mul_of_nonneg_right h_mem_hyp_2884 h_ne_zero_hyp_1696.le
    rwa [inv_mul_cancel₀ h_ne_zero_hyp_1696.ne'] at h
  have h_le_hyp_11368 : (1 : ℝ) ≤ Y ^ n₁ := one_le_pow₀ hY
  obtain ⟨b, hb, h_step_hyp_62696⟩ : ∃ b : ℕ, B ^ (c + 4) ≤ q ^ b ∧ ∀ m < b, ¬ B ^ (c + 4) ≤ q ^ m := by
    have hex : ∃ b : ℕ, B ^ (c + 4) ≤ q ^ b := by
      obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (B ^ (c + 4)) polynomial_rings_eq_lem_774
      exact ⟨b, hb.le⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · exfalso
      rw [h, pow_zero] at hb
      have h1 : (2 : ℝ) ^ (c + 4) ≤ B ^ (c + 4) := pow_le_pow_left₀ (by norm_num) val_fld_2436 _
      have h2 : (1 : ℝ) < 2 ^ (c + 4) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    · exact h
  have h_le_hyp_6822 : q ^ b ≤ B ^ (c + 5) := by
    have hlt : q ^ (b - 1) < B ^ (c + 4) := not_le.mp (h_step_hyp_62696 (b - 1) (by omega))
    have hsplit : q ^ b = q ^ (b - 1) * q := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hsplit, pow_succ]
    exact mul_le_mul hlt.le h_step_hyp_45578 polynomial_rings_eq_lem_1442.le (by positivity)
  obtain ⟨b₁', h_le_hyp_10634, h_step_hyp_40172⟩ : ∃ b : ℕ, Y ^ n₁ * B ^ (c + 6) ≤ q ^ b ∧
      ∀ m < b, ¬ Y ^ n₁ * B ^ (c + 6) ≤ q ^ m := by
    have hex : ∃ b : ℕ, Y ^ n₁ * B ^ (c + 6) ≤ q ^ b := by
      obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (Y ^ n₁ * B ^ (c + 6)) polynomial_rings_eq_lem_774
      exact ⟨b, hb.le⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hX₁ : (1 : ℝ) ≤ Y ^ n₁ * B ^ (c + 6) := one_le_mul_of_one_le_of_one_le h_le_hyp_11368 (one_le_pow₀ hB1)
  have h_le_hyp_7996 : q ^ b₁' ≤ q * (Y ^ n₁ * B ^ (c + 6)) := by
    rcases Nat.eq_zero_or_pos b₁' with h | h
    · rw [h, pow_zero]
      nlinarith
    · have hlt : q ^ (b₁' - 1) < Y ^ n₁ * B ^ (c + 6) := not_le.mp (h_step_hyp_40172 (b₁' - 1) (by omega))
      have hsplit : q ^ b₁' = q * q ^ (b₁' - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left hlt.le polynomial_rings_eq_lem_1442.le
  set b₁ := max b₁' (2 * b * n) with h_step_hyp_25416
  have h_le_hyp_2378 : q ^ b₁ ≤ B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5)) := by
    have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ B ^ (2 * n * (c + 5)) := one_le_pow₀ hB1
    rcases le_total b₁' (2 * b * n) with h | h
    · rw [h_step_hyp_25416, max_eq_right h]
      have h1 : q ^ (2 * b * n) = (q ^ b) ^ (2 * n) := by rw [← pow_mul]; ring_nf
      have h2 : (q ^ b) ^ (2 * n) ≤ (B ^ (c + 5)) ^ (2 * n) := pow_le_pow_left₀ (by positivity) h_le_hyp_6822 _
      have h3 : (B ^ (c + 5)) ^ (2 * n) = B ^ (2 * n * (c + 5)) := by rw [← pow_mul]; ring_nf
      have h4 : (1 : ℝ) ≤ B * (Y ^ n₁ * B ^ (c + 6)) := one_le_mul_of_one_le_of_one_le hB1 hX₁
      rw [h1]
      calc (q ^ b) ^ (2 * n) ≤ B ^ (2 * n * (c + 5)) := h3 ▸ h2
        _ = 1 * B ^ (2 * n * (c + 5)) := by ring
        _ ≤ B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
    · rw [h_step_hyp_25416, max_eq_left h]
      calc q ^ b₁' ≤ q * (Y ^ n₁ * B ^ (c + 6)) := h_le_hyp_7996
        _ ≤ B * (Y ^ n₁ * B ^ (c + 6)) := mul_le_mul_of_nonneg_right h_step_hyp_45578 (by positivity)
        _ = B * (Y ^ n₁ * B ^ (c + 6)) * 1 := by ring
        _ ≤ B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5)) :=
          mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 (by positivity)
  have schemes_curves_mem_lem_272 : 4 * b * n + b₁ + b ≤ k := by
    have matrix_linear_eq_lem_5150 : (c + 5) * (4 * n + 1) + (1 + (c + 6) + 2 * n * (c + 5)) ≤ 10 * (c + 5) * (n + 1) := by
      nlinarith [Nat.zero_le (c * n)]
    have hle : q ^ (4 * b * n + b₁ + b) ≤ q ^ k := by
      calc q ^ (4 * b * n + b₁ + b) = (q ^ b) ^ (4 * n + 1) * q ^ b₁ := by
            rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ (B ^ (c + 5)) ^ (4 * n + 1) * (B * (Y ^ n₁ * B ^ (c + 6)) * B ^ (2 * n * (c + 5))) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h_le_hyp_6822 _) h_le_hyp_2378 (by positivity) (by positivity)
        _ = Y ^ n₁ * B ^ ((c + 5) * (4 * n + 1) + (1 + (c + 6) + 2 * n * (c + 5))) := by
            rw [← pow_mul]; ring
        _ ≤ Y ^ n₁ * B ^ (10 * (c + 5) * (n + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 matrix_linear_eq_lem_5150) (by positivity)
        _ ≤ q ^ k := polynomial_rings_le_of_mvpoly_poly_lem_152
    exact (pow_le_pow_iff_right₀ polynomial_rings_eq_lem_774).1 hle
  have core_arithmetic_eq_lem_1694 : 4 * b * n + 4 * b + n ≤ k := by
    have matrix_linear_eq_lem_5150 : (c + 5) * (4 * (n + 1)) + n ≤ 10 * (c + 5) * (n + 1) := by
      nlinarith [Nat.zero_le (c * n)]
    have hle : q ^ (4 * b * n + 4 * b + n) ≤ q ^ k := by
      calc q ^ (4 * b * n + 4 * b + n) = (q ^ b) ^ (4 * (n + 1)) * q ^ n := by
            rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ (B ^ (c + 5)) ^ (4 * (n + 1)) * B ^ n :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h_le_hyp_6822 _) (pow_le_pow_left₀ polynomial_rings_eq_lem_1442.le h_step_hyp_45578 _)
              (by positivity) (by positivity)
        _ = B ^ ((c + 5) * (4 * (n + 1)) + n) := by rw [← pow_mul, ← pow_add]
        _ ≤ B ^ (10 * (c + 5) * (n + 1)) := pow_le_pow_right₀ hB1 matrix_linear_eq_lem_5150
        _ = 1 * B ^ (10 * (c + 5) * (n + 1)) := by ring
        _ ≤ Y ^ n₁ * B ^ (10 * (c + 5) * (n + 1)) := mul_le_mul_of_nonneg_right h_le_hyp_11368 (by positivity)
        _ ≤ q ^ k := polynomial_rings_le_of_mvpoly_poly_lem_152
    exact (pow_le_pow_iff_right₀ polynomial_rings_eq_lem_774).1 hle
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℕ, 2 * b * n + b₀ = k := ⟨k - 2 * b * n, by omega⟩
  have val_fld_5644 : (8 : ℝ) ≤ T ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) val_fld_6406 3
    norm_num at h
    linarith
  have val_fld_5458 : (32 : ℝ) ≤ T ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) val_fld_6406 5
    norm_num at h
    linarith
  have hn1 : (n : ℝ) + 1 ≤ T := by linarith
  have val_fld_1524 : 8 * ((n : ℝ) + 1) ≤ T ^ 4 := by
    have h : T ^ 4 = T ^ 3 * T := by ring
    rw [h]
    nlinarith
  have val_fld_1694 : 32 * ((n : ℝ) + 1) ≤ T ^ 6 := by
    have h : T ^ 6 = T ^ 5 * T := by ring
    rw [h]
    nlinarith
  have h_lt_hyp_2202 : β ≤ β ^ 4 := le_self_pow₀ hβ (by norm_num)
  have h_le_hyp_15356 : β ≤ β ^ 6 := le_self_pow₀ hβ (by norm_num)
  have val_fld_3474 : β * T ^ 4 ≤ q ^ b := by
    calc β * T ^ 4 ≤ β ^ 4 * T ^ 4 := mul_le_mul_of_nonneg_right h_lt_hyp_2202 (by positivity)
      _ = B ^ 4 := by rw [h_step_hyp_21066]; ring
      _ ≤ B ^ (c + 4) := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ q ^ b := hb
  have h_step_hyp_45046 : Y ^ n₁ * B ^ (c + 6) ≤ q ^ b₁ :=
    le_trans h_le_hyp_10634 (pow_le_pow_right₀ polynomial_rings_eq_lem_774.le (le_max_left _ _))
  have h42 : 4 * b * n = 2 * (2 * b * n) := by ring
  refine ⟨b, b₀, b₁, hb1, le_max_right _ _, by omega, by omega, hb₀, ?_, ?_, ?_, ?_, ?_⟩
  · calc T ^ c ≤ B ^ c := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_44922 c
      _ ≤ B ^ (c + 4) := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ q ^ b := hb
  · rw [div_le_iff₀ (by positivity)]
    calc 8 * ((n : ℝ) + 1) ≤ T ^ 4 := val_fld_1524
      _ = 1 * T ^ 4 := by ring
      _ ≤ (τ * β) * T ^ 4 := mul_le_mul_of_nonneg_right h_step_hyp_38728 (by positivity)
      _ = τ * (β * T ^ 4) := by ring
      _ ≤ τ * q ^ b := mul_le_mul_of_nonneg_left val_fld_3474 hτ.le
  · have h_step_hyp_2016 : Y ^ n₁ * (β * T ^ 6) ≤ q ^ b₁ := by
      calc Y ^ n₁ * (β * T ^ 6) ≤ Y ^ n₁ * (β ^ 6 * T ^ 6) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_hyp_15356 (by positivity)) (by positivity)
        _ = Y ^ n₁ * B ^ 6 := by rw [h_step_hyp_21066]; ring
        _ ≤ Y ^ n₁ * B ^ (c + 6) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by positivity)
        _ ≤ q ^ b₁ := h_step_hyp_45046
    calc 32 * ((n : ℝ) + 1) * Y ^ n₁ ≤ T ^ 6 * Y ^ n₁ := mul_le_mul_of_nonneg_right val_fld_1694 (by positivity)
      _ = 1 * (T ^ 6 * Y ^ n₁) := by ring
      _ ≤ (τ * β) * (T ^ 6 * Y ^ n₁) := mul_le_mul_of_nonneg_right h_step_hyp_38728 (by positivity)
      _ = τ * (Y ^ n₁ * (β * T ^ 6)) := by ring
      _ ≤ τ * q ^ b₁ := mul_le_mul_of_nonneg_left h_step_hyp_2016 hτ.le
  · calc Y ^ n₁ * B ^ c ≤ Y ^ n₁ * B ^ (c + 6) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by positivity)
      _ ≤ q ^ b₁ := h_step_hyp_45046
  · have hN : (n + 2) * (2 * b * n + b + b₀ + b₁) ≤ 2 * k * (n₁ + 2) := by
      have e : 2 * b * n + b + b₀ + b₁ ≤ 2 * k := by omega
      calc (n + 2) * (2 * b * n + b + b₀ + b₁) ≤ (n + 2) * (2 * k) := Nat.mul_le_mul_left _ e
        _ ≤ (n₁ + 2) * (2 * k) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * k * (n₁ + 2) := by ring
    have h_le_hyp_11796 : ((n : ℝ) + 2) * (2 * (b : ℝ) * n + b + b₀ + b₁) ≤ 2 * (k : ℝ) * ((n₁ : ℝ) + 2) := by
      exact_mod_cast hN
    have diff_on_diff_exists_lem_8 : 2 * (k : ℝ) * ((n₁ : ℝ) + 2) * Real.log q ≤ T := by
      have h := Real.log_le_log (pow_pos polynomial_rings_eq_lem_1442 _) mvpoly_poly_ideal_exists_lem_42
      rw [Real.log_pow, Real.log_exp] at h
      push_cast at h
      exact h
    calc ((n : ℝ) + 2) * (2 * (b : ℝ) * n + b + b₀ + b₁) * Real.log q
        ≤ 2 * (k : ℝ) * ((n₁ : ℝ) + 2) * Real.log q :=
          mul_le_mul_of_nonneg_right h_le_hyp_11796 (Real.log_nonneg polynomial_rings_eq_lem_774.le)
      _ ≤ T := diff_on_diff_exists_lem_8

end AnalyticZeroFree
