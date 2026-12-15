module

public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs1842

open AnalyticZeroFree

private theorem combinatorics_graph_le_of_log_lem_2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k m : ℕ)
    (h : (k : ℝ) * Real.log a ≤ (m : ℝ) * Real.log b) : a ^ k ≤ b ^ m := by
  rw [← Real.exp_log (pow_pos ha k), ← Real.exp_log (pow_pos hb m), Real.log_pow, Real.log_pow]
  exact Real.exp_le_exp.mpr h

set_option maxHeartbeats 800000 in
theorem log_card_le_lem_42 : ∀ c' : ℕ, ∃ h_step_hyp_17068 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_step_hyp_47426 Θ : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [Nonempty σ] {e N : ℕ} {f : σ → ℕ}
      {D o ε : ℝ} {W : σ → ℝ},
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η (Fintype.card σ) → 0 ≤ D → D ≤ h * Θ → 0 ≤ o →
    o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 / 2 → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
    (e : ℝ) * Real.log 2 ≤ h_step_hyp_47426 → (∀ α, 5 * sc.n ≤ f α) → (∀ α, f α + 2 * sc.n ≤ e) → Θ ^ 25 ≤ N →
    (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (∀ α, 0 ≤ W α ∧ W α ≤ sc.n) →
    h_step_hyp_47426 ≤ sc.T / 4 ∧ (5 * sc.n : ℝ) * Real.log 2 ≤ sc.T / 4 ∧ 100 ≤ (e : ℝ) * Real.log 2 ∧ sc.n * Real.log sc.Y ≤ e * Real.log 2 ∧
      Θ ^ 20 ≤ N ∧ (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) ∧
      (∀ α, (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ ((2 ^ f α : ℕ) : ℝ)) ∧
      (∀ α, ((2 ^ f α : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ ((2 ^ e : ℕ) : ℝ)) ∧
      1 ≤ Θ ^ 3 * Real.sqrt N ∧ Θ ^ 3 * Real.sqrt N ≤ sc.T ∧ N * D + h ≤ h * sc.T ∧
      Real.sqrt N * o + 1 / sc.T ≤ (Θ ^ 10)⁻¹ ∧ ε + η ≤ 1 ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ≤
        Θ ^ 13 * Real.sqrt N ∧
      (N * D + h) - N * ∑ α, h * W α *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card σ * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) ≤
        N * (D - h * (∑ α, W α * ((e : ℝ) - f α)) * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2) ∧
      (Real.sqrt N * o + 1 / sc.T) + 2 / sc.T ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      (ε + η) + Θ ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) ≤ ε + 2 * η := by
  intro c'
  refine ⟨0, 2, 30, by norm_num, fun ce _ => ⟨4000 * (c' + 12), ?_⟩⟩
  intro B x h_step_hyp_47426 Θ sc h η σ _ _ e N f D o ε W hx s hD0 h_le_hyp_6236 h_le_hyp_1724 h_le_hyp_14604 hε0 prop_fld_734 h_le_hyp_15186 h_log_le_hyp_774 h_step_hyp_5260 hf2 h_le_hyp_13366 h_step_hyp_44056 hW
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := s.step.ge
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_eq_hyp_7168 : Θ ^ (4000 * (c' + 12)) ≤ sc.T := s.step.pow_le
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans s.prime_val_lt_lem_2.prop_fld_1688
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have h_le_hyp_5430 : sc.T ≤ h * sc.T := le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740
  have val_fld_5668 : 1 ≤ Real.log (h * sc.T) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (h * sc.T) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h_le_hyp_4022 : 0 ≤ Real.log (h * sc.T) := by linarith
  have h_log_le_hyp_38 := s.log_le_fld_56
  push_cast at h_log_le_hyp_38
  have h_poly_hyp_90 : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
  have h_le_hyp_7888 : (48000 : ℝ) ≤ sc.n := by
    linarith [mul_le_mul_of_nonneg_left val_fld_5668 (by positivity : (0 : ℝ) ≤ 4000 * ((c' : ℝ) + 12))]
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := by linarith
  have hn1 : (1 : ℝ) ≤ sc.n := by linarith
  have prop_fld_2202 : (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * (c' : ℝ) + 1 ≤ 4000 * ((c' : ℝ) + 12)) h_le_hyp_4022]
  have h_log_le_hyp_796 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log val_fld_2864 h_le_hyp_5430
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := h_log_le_hyp_796.trans s.step.hT
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_eq_hyp_6 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have h_log_le_hyp_508 : 1 ≤ Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  obtain ⟨α₀⟩ := ‹Nonempty σ›
  have h_le_hyp_12976 : 2 * sc.n ≤ e := by have := hf2 α₀; omega
  have h_le_hyp_12280 : 2 * (sc.n : ℝ) ≤ e := by exact_mod_cast h_le_hyp_12976
  have hnl : 2 * (sc.n : ℝ) * Real.log 2 ≤ e * Real.log 2 :=
    mul_le_mul_of_nonneg_right h_le_hyp_12280 (by linarith)
  have h_log_le_hyp_168 : 48000 * Real.log 2 ≤ (sc.n : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right h_le_hyp_7888 (by linarith)
  have h_le_hyp_13602 : 100 ≤ (e : ℝ) * Real.log 2 := by linarith
  have h_le_hyp_1522 : h_step_hyp_47426 ≤ Θ := s.prop_fld_430
  have h_lt_hyp_1032 : 0 < η := s.val_fld_6058
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_card_le_hyp_364 : (Fintype.card σ : ℝ) ≤ Θ := s.step.names
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ h_le_hyp_10286).trans h_le_hyp_13366
  have val_fld_4070 : (0 : ℝ) ≤ N := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 4000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.rpow_pos_of_pos val_fld_2864 _
  have h_step_hyp_37632 : ∀ k : ℕ, u ^ k = sc.T ^ ((k : ℝ) / 4000) := by
    intro k
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    congr 1; ring
  have h_step_hyp_98 : sc.T = u ^ 4000 := by rw [h_step_hyp_37632]; norm_num
  have hN2 : (N : ℝ) ≤ u ^ 2 := by
    have h2 : ((2 : ℕ) : ℝ) / 4000 = 1 / 2000 := by norm_num
    rw [h_step_hyp_37632, h2]; exact h_step_hyp_44056
  have h_sqrt_hyp_28 : Real.sqrt sc.T = u ^ 2000 := by
    rw [Real.sqrt_eq_rpow, h_step_hyp_37632]; congr 1; norm_num
  have h_step_hyp_36694 : Θ ^ (c' + 12) ≤ u := by
    have h1 : (Θ ^ (c' + 12)) ^ 4000 ≤ u ^ 4000 := by
      rw [← pow_mul, ← h_step_hyp_98, show (c' + 12) * 4000 = 4000 * (c' + 12) by ring]; exact h_eq_hyp_7168
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h1
  have h_le_hyp_1720 : ∀ k : ℕ, k ≤ 12 → Θ ^ k ≤ u := fun k hk =>
    (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans h_step_hyp_36694
  have h_le_hyp_8586 : Θ ≤ u := by simpa using h_le_hyp_1720 1 (by norm_num)
  have h_le_hyp_13306 : (100 : ℝ) ≤ u := h_le_hyp_4388.trans h_le_hyp_8586
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have h_le_hyp_8248 : u ^ 2 ≤ sc.T := by rw [h_step_hyp_98]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have hu2 : 100 * u ≤ u ^ 2 := by nlinarith
  have abs_sum_le_lem_246 : 0 < u⁻¹ := inv_pos.2 hu0
  have hv1 : u⁻¹ ≤ 1 / 100 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 100) h_le_hyp_13306; linarith
  have hsN : Real.sqrt N ≤ u := by
    calc Real.sqrt N ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hN2
      _ = u := Real.sqrt_sq hu0.le
  have h_sqrt_le_hyp_74 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
  have hTi : 1 / sc.T = u⁻¹ ^ 4000 := by rw [h_step_hyp_98, one_div, inv_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  · exact h_le_hyp_13602
  ·
    by_cases h0 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y
    · linarith
    · push_neg at h0; linarith
  · exact (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)).trans h_le_hyp_13366
  · exact h_step_hyp_44056.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  ·
    intro α
    have h_mem_hyp_1064 : sc.T ^ c' ≤ (4 : ℝ) ^ sc.n := by
      refine combinatorics_graph_le_of_log_lem_2 val_fld_2864 (by norm_num) c' sc.n ?_
      linarith [mul_le_mul_of_nonneg_left h_log_le_hyp_796 h_poly_hyp_90, mul_nonneg h_poly_hyp_90 h_le_hyp_4022,
        mul_le_mul_of_nonneg_left h_log_le_hyp_508 core_arithmetic_le_lem_1142]
    calc (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ 5 ^ sc.n * 4 ^ sc.n :=
          mul_le_mul_of_nonneg_left h_mem_hyp_1064 (by positivity)
      _ = 20 ^ sc.n := by rw [← mul_pow]; norm_num
      _ ≤ 32 ^ sc.n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 2 ^ (5 * sc.n) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ f α := pow_le_pow_right₀ (by norm_num) (h_step_hyp_5260 α)
      _ = ((2 ^ f α : ℕ) : ℝ) := by push_cast; ring
  ·
    intro α
    have h4 : (h * sc.T) ^ (2 * c') ≤ (4 : ℝ) ^ sc.n := by
      refine combinatorics_graph_le_of_log_lem_2 (by positivity) (by norm_num) (2 * c') sc.n ?_
      push_cast
      linarith [mul_le_mul_of_nonneg_left h_log_le_hyp_508 core_arithmetic_le_lem_1142, mul_nonneg h_poly_hyp_90 h_le_hyp_4022]
    calc ((2 ^ f α : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ 2 ^ f α * 4 ^ sc.n := by
          push_cast; exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 ^ (f α + 2 * sc.n) := by rw [pow_add, pow_mul]; norm_num
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (hf2 α)
      _ = ((2 ^ e : ℕ) : ℝ) := by push_cast; ring
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_hyp_10286) h_sqrt_le_hyp_74
  ·
    calc Θ ^ 3 * Real.sqrt N ≤ u * u :=
          mul_le_mul (h_le_hyp_1720 3 (by norm_num)) hsN (Real.sqrt_nonneg _) hu0.le
      _ = u ^ 2 := by ring
      _ ≤ sc.T := h_le_hyp_8248
  ·
    have h_step_hyp_36800 : D ≤ h * u := h_le_hyp_6236.trans (mul_le_mul_of_nonneg_left h_le_hyp_8586 infPlaceFinPlaceDiscrDef.le)
    have h_eq_hyp_3928 : (N : ℝ) * D ≤ u ^ 2 * (h * u) := mul_le_mul hN2 h_step_hyp_36800 hD0 (by positivity)
    have hu3 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ hu1
    have h_lt_hyp_562 : u ^ 4 ≤ u ^ 4000 := pow_le_pow_right₀ hu1 (by norm_num)
    have h_le_hyp_1586 : u ^ 3 + 1 ≤ u ^ 4000 := by
      linarith [mul_le_mul_of_nonneg_right h_le_hyp_13306 (by positivity : (0 : ℝ) ≤ u ^ 3)]
    rw [h_step_hyp_98]
    linarith [mul_le_mul_of_nonneg_left h_le_hyp_1586 infPlaceFinPlaceDiscrDef.le]
  ·
    have h_step_hyp_1904 : o ≤ u⁻¹ ^ 2000 := by
      rw [inv_pow, ← h_sqrt_hyp_28, Real.sqrt_eq_rpow, ← Real.rpow_neg val_fld_2864.le]; exact h_le_hyp_14604
    have h_sqrt_le_hyp_80 : Real.sqrt N * o ≤ u * u⁻¹ ^ 2000 := mul_le_mul hsN h_step_hyp_1904 h_le_hyp_1724 hu0.le
    have hw : u * u⁻¹ ^ 2000 = u⁻¹ ^ 1999 := by
      rw [show u * u⁻¹ ^ 2000 = u⁻¹ ^ 1999 * (u * u⁻¹) by ring, mul_inv_cancel₀ hu0.ne', mul_one]
    have h_step_hyp_30930 : u⁻¹ ≤ (Θ ^ 10)⁻¹ := inv_anti₀ (pow_pos h_le_hyp_6660 10) (h_le_hyp_1720 10 (by norm_num))
    have p1 : u⁻¹ ^ 1999 ≤ u⁻¹ ^ 2 := pow_le_pow_of_le_one abs_sum_le_lem_246.le (by linarith) (by norm_num)
    have p2 : u⁻¹ ^ 4000 ≤ u⁻¹ ^ 2 := pow_le_pow_of_le_one abs_sum_le_lem_246.le (by linarith) (by norm_num)
    have core_arithmetic_ne_zero_lem_70 : u⁻¹ ^ 2 ≤ u⁻¹ * (1 / 100) := by rw [sq]; exact mul_le_mul_of_nonneg_left hv1 abs_sum_le_lem_246.le
    rw [hTi]
    linarith
  · linarith [s.step.convex_measure_le_lem_2342]
  ·
    have h_step_hyp_40234 : Real.sqrt (Fintype.card σ : ℝ) ≤ Θ / 10 := by
      have h1 : Real.sqrt (Fintype.card σ : ℝ) ≤ Real.sqrt Θ := Real.sqrt_le_sqrt h_card_le_hyp_364
      have h2 := Real.mul_self_sqrt h_le_hyp_6660.le
      have h3 := Real.sqrt_nonneg Θ
      nlinarith [sq_nonneg (Real.sqrt Θ - 10)]
    have hcast : Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) =
        Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt N := by
      push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _
    rw [hcast]
    have hs0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have h_le_hyp_7164 : 0 ≤ Θ ^ 11 := by positivity
    have linear_recurrence_eq_lem_486 : Θ ^ 11 * (Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt N) * Real.log sc.T ≤
        Θ ^ 11 * (Θ / 10 * Real.sqrt N) * Θ := by
      apply mul_le_mul _ h_log_height_hyp_12 h_log_le_hyp_614 (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_hyp_40234 hs0) h_le_hyp_7164
    have linear_recurrence_eq_lem_500 : 100 * Θ ^ 3 ≤ Θ ^ 13 := by
      have : 100 ≤ Θ ^ 10 := h_le_hyp_4388.trans (le_self_pow₀ h_le_hyp_10286 (by norm_num))
      linarith [mul_le_mul_of_nonneg_left this (pow_pos h_le_hyp_6660 3).le, show Θ ^ 13 = Θ ^ 3 * Θ ^ 10 by ring]
    linarith [mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_500 hs0, mul_nonneg (pow_pos h_le_hyp_6660 13).le hs0]
  ·
    have h_step_hyp_38832 : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) = f α * Real.log 2 := by
      intro α; push_cast; exact Real.log_pow _ _
    have h_abs_hyp_36 : ∀ α, h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
        h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n ≤
        h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) := by
      intro α
      rw [h_step_hyp_38832]
      have coreArithmeticDef_2274 : h * W α * ((e : ℝ) * Real.log 2 - f α * Real.log 2 -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) -
          (h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
            h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) =
          h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * (sc.n - W α) := by ring
      have hnn : 0 ≤ h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * (sc.n - W α) :=
        mul_nonneg (mul_nonneg infPlaceFinPlaceDiscrDef.le (mul_nonneg (by positivity) h_le_hyp_4022)) (sub_nonneg.2 (hW α).2)
      linarith
    have key : h * (∑ α, W α * ((e : ℝ) - f α)) * Real.log 2 -
        (Fintype.card σ : ℝ) * (h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) ≤
        ∑ α, h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) := by
      calc _ = ∑ α, (h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
            h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun α _ => h_abs_hyp_36 α
    have hK := mul_le_mul_of_nonneg_left key val_fld_4070
    have h_card_eq_hyp_58 : ((Fintype.card σ * N : ℕ) : ℝ) = (Fintype.card σ : ℝ) * N := by push_cast; ring
    rw [h_card_eq_hyp_58]
    have h_lt_hyp_630 : 0 < h_step_hyp_47426 := by linarith [s.prop_fld_1494]
    have h_step_hyp_33804 : η ≤ (h_step_hyp_47426 ^ 2)⁻¹ := by
      have := s.prop_fld_1322
      simp only [Nat.cast_ofNat] at this
      rwa [Real.rpow_neg h_lt_hyp_630.le, Real.rpow_two] at this
    have h_step_hyp_4904 : 0 ≤ (e : ℝ) * Real.log 2 := by linarith
    have h_log_le_hyp_640 : ((e : ℝ) * Real.log 2) ^ 2 ≤ h_step_hyp_47426 ^ 2 := pow_le_pow_left₀ h_step_hyp_4904 h_log_le_hyp_774 2
    have h_step_hyp_42288 : η * ((e : ℝ) * Real.log 2) ^ 2 ≤ 1 := by
      calc η * ((e : ℝ) * Real.log 2) ^ 2 ≤ (h_step_hyp_47426 ^ 2)⁻¹ * h_step_hyp_47426 ^ 2 :=
            mul_le_mul h_step_hyp_33804 h_log_le_hyp_640 (sq_nonneg _) (inv_nonneg.2 (sq_nonneg _))
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 h_lt_hyp_630.ne')
    have h_step_hyp_8436 : 1 ≤ (sc.n : ℝ) * sc.n := one_le_mul_of_one_le_of_one_le hn1 hn1
    have hP0 : 0 ≤ (Fintype.card σ : ℝ) * N * h := mul_nonneg (mul_nonneg (by positivity) val_fld_4070) infPlaceFinPlaceDiscrDef.le
    have hA : (Fintype.card σ : ℝ) * N * h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T) * sc.n) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right prop_fld_2202 core_arithmetic_le_lem_1142) hP0
    have hB : (Fintype.card σ : ℝ) * N * h * (η * ((e : ℝ) * Real.log 2) ^ 2 * sc.n) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_step_hyp_42288.trans hn1) core_arithmetic_le_lem_1142) hP0
    have h_step_hyp_48100 : 10 / ((e : ℝ) * Real.log 2) ≤ sc.n * sc.n := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_right h_step_hyp_8436 h_step_hyp_4904]
    have hC : (Fintype.card σ : ℝ) * N * h * (10 / ((e : ℝ) * Real.log 2)) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) := mul_le_mul_of_nonneg_left h_step_hyp_48100 hP0
    have hMN : 1 ≤ (Fintype.card σ : ℝ) * N * (sc.n * sc.n) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 hN1) h_step_hyp_8436
    have hD := mul_le_mul_of_nonneg_left hMN infPlaceFinPlaceDiscrDef.le
    have hE : 0 ≤ (Fintype.card σ : ℝ) * N * h * (ε * sc.n * ((e : ℝ) * Real.log 2) ^ 2) :=
      mul_nonneg hP0 (mul_nonneg (mul_nonneg hε0 core_arithmetic_le_lem_1142) (sq_nonneg _))
    linarith [hK, hA, hB, hC, hD, hE]
  ·
    have h_step_hyp_37936 : sc.T ^ (-(9 / 10 : ℝ)) = u⁻¹ ^ 3600 := by
      rw [Real.rpow_neg val_fld_2864.le, inv_pow]; congr 1; rw [h_step_hyp_37632]; congr 1; norm_num
    have h_step_hyp_50432 : 2 / sc.T = 2 * u⁻¹ ^ 4000 := by rw [div_eq_mul_inv, h_step_hyp_98, inv_pow]
    have q : u⁻¹ ^ 4000 = u⁻¹ ^ 3600 * u⁻¹ ^ 400 := by rw [← pow_add]
    have core_arithmetic_exists_lem_182 : u⁻¹ ^ 400 ≤ u⁻¹ := pow_le_of_le_one abs_sum_le_lem_246.le (by linarith) (by norm_num)
    have matrix_linear_ne_zero_lem_334 := mul_le_mul_of_nonneg_left (core_arithmetic_exists_lem_182.trans hv1) (pow_nonneg abs_sum_le_lem_246.le 3600)
    rw [hTi, h_step_hyp_50432, h_step_hyp_37936, q]
    linarith [pow_nonneg abs_sum_le_lem_246.le 3600]
  ·
    have h_le_hyp_11770 : sc.T ^ (-(1 / 4 : ℝ)) = u⁻¹ ^ 1000 := by
      rw [Real.rpow_neg val_fld_2864.le, inv_pow]; congr 1; rw [h_step_hyp_37632]; congr 1; norm_num
    have h_le_hyp_4440 : Θ⁻¹ ≤ η := (inv_le_comm₀ h_lt_hyp_1032 h_le_hyp_6660).1 s.step.eta
    have r1 : u⁻¹ ^ 1000 ≤ (Θ ^ 11)⁻¹ :=
      (pow_le_of_le_one abs_sum_le_lem_246.le (by linarith) (by norm_num)).trans
        (inv_anti₀ (pow_pos h_le_hyp_6660 11) (h_le_hyp_1720 11 (by norm_num)))
    have h_eq_hyp_3380 : Θ ^ 10 * (Θ ^ 11)⁻¹ = Θ⁻¹ := by
      rw [show Θ ^ 11 = Θ ^ 10 * Θ by ring, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 10 h_le_hyp_6660.ne'), one_mul]
    have r2 : Θ ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) ≤ Θ⁻¹ := by
      rw [h_le_hyp_11770, ← h_eq_hyp_3380]; exact mul_le_mul_of_nonneg_left r1 (by positivity)
    linarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs1842
