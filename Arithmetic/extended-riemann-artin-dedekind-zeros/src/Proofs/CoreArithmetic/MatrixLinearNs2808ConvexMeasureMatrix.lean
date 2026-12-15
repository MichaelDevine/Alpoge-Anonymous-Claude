module
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.MatrixLinearNs2808
open AnalyticZeroFree

theorem convex_measure_prop_of_matrix_sum_lem {T G Λ δ S N c : ℝ} (hT : (1000000 : ℝ) ≤ T) (hc : 0 < c) (h_card_hyp_30 : c ≤ T) (hG : 1 ≤ G)
    (hδ : 0 < δ) (h_mem_hyp_3950 : 1 / δ ≤ T) (val_fld_4070 : 0 ≤ N) (hN : N ≤ 2 * (G ^ 2 * T ^ 2)) (hS1 : G ≤ S)
    (hS2 : S ≤ 21 * (G ^ 3 * T ^ 2)) (hΛ : G ^ 20 * T ^ 400 ≤ Λ) :
    N * (N * (G + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * Λ)) ≤ c⁻¹ / 2 := by
  have val_fld_5822 : 1 ≤ T := le_trans (by norm_num) hT
  have h_lt_hyp_2038 : 0 < S := by linarith
  have h_lt_hyp_2188 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hA : G + 2000 * S * (2 * S / δ) ≤ 4001 * S ^ 2 * T := by
    have matrix_linear_eq_lem_9940 : G ≤ S ^ 2 * T := by
      have h1 : S ≤ S ^ 2 := by nlinarith
      have h2 : S ^ 2 ≤ S ^ 2 * T := le_mul_of_one_le_right (by positivity) val_fld_5822
      linarith
    calc G + 2000 * S * (2 * S / δ) = G + 2000 * S * (2 * S * (1 / δ)) := by ring
      _ ≤ G + 2000 * S * (2 * S * T) := by gcongr
      _ = G + 4000 * (S ^ 2 * T) := by ring
      _ ≤ S ^ 2 * T + 4000 * (S ^ 2 * T) := by linarith
      _ = 4001 * S ^ 2 * T := by ring
  have hB : 1 / δ ^ 2 ≤ T ^ 2 := by
    rw [one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) h_mem_hyp_3950 2
  have heq : N * (N * (G + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * Λ)) =
      (N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2)) / Λ := by
    field_simp
  have h0 : 0 ≤ G + 2000 * S * (2 * S / δ) := by positivity
  have hnum : N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2) ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) := by
    calc N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2)
        ≤ N * N * (4001 * S ^ 2 * T) * (8 * S) * T ^ 2 := by gcongr
      _ = 32008 * (N ^ 2 * (S ^ 3 * T ^ 3)) := by ring
      _ ≤ 32008 * ((2 * (G ^ 2 * T ^ 2)) ^ 2 * ((21 * (G ^ 3 * T ^ 2)) ^ 3 * T ^ 3)) := by gcongr
      _ = 1185704352 * (G ^ 13 * T ^ 13) := by ring
      _ ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) := by gcongr; norm_num
  have hfin : 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) * (2 * c) ≤ G ^ 20 * T ^ 400 := by
    have g1 : G ^ 13 ≤ G ^ 20 := pow_le_pow_right₀ hG (by norm_num)
    have t2 : 4 * 10 ^ 9 * T ^ 14 ≤ T ^ 400 := by
      have a1 : T ^ 16 ≤ T ^ 400 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      have a2 : (4 * 10 ^ 9 : ℝ) ≤ T ^ 2 := by nlinarith
      have a3 : 4 * 10 ^ 9 * T ^ 14 ≤ T ^ 2 * T ^ 14 := mul_le_mul_of_nonneg_right a2 (by positivity)
      have polynomial_rings_le_lem_1128 : T ^ 2 * T ^ 14 = T ^ 16 := by ring
      linarith
    calc 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) * (2 * c) ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) * (2 * T) := by gcongr
      _ = G ^ 13 * (4 * 10 ^ 9 * T ^ 14) := by ring
      _ ≤ G ^ 20 * T ^ 400 := by gcongr
  rw [heq]
  calc N * N * (G + 2000 * S * (2 * S / δ)) * (8 * S) * (1 / δ ^ 2) / Λ
      ≤ 2 * 10 ^ 9 * (G ^ 13 * T ^ 13) / Λ := div_le_div_of_nonneg_right hnum h_lt_hyp_2188.le
    _ ≤ c⁻¹ / 2 := by
      have e : c⁻¹ / 2 * Λ = Λ / (2 * c) := by field_simp
      rw [div_le_iff₀ h_lt_hyp_2188, e, le_div_iff₀ (by positivity)]
      linarith

theorem sqrt_le_lem_42 {T G N c : ℝ} (hc : 100 ≤ c) (hT : c ^ 3 = T) (hG : 0 < G) (hN : G ^ 2 * T ^ 2 ≤ N) :
    19 * (c⁻¹ / 100) + 2 * G / Real.sqrt N + 2 * G / Real.sqrt (N * (c⁻¹ / 2)) ≤ c⁻¹ := by
  subst hT
  have hc0 : 0 < c := by linarith
  have norm_le_lem_26 : 10000 ≤ c ^ 2 := by nlinarith
  have h_step_hyp_14776 : 0 < G * c ^ 3 := by positivity
  have t1 : 2 * G / Real.sqrt N ≤ c⁻¹ / 100 := by
    have hsq : G * c ^ 3 ≤ Real.sqrt N := by
      have h := Real.sqrt_le_sqrt (show (G * c ^ 3) ^ 2 ≤ N by nlinarith)
      rwa [Real.sqrt_sq h_step_hyp_14776.le] at h
    calc 2 * G / Real.sqrt N ≤ 2 * G / (G * c ^ 3) := div_le_div_of_nonneg_left (by positivity) h_step_hyp_14776 hsq
      _ = 2 / c ^ 3 := by field_simp
      _ ≤ c⁻¹ / 100 := by
        rw [div_le_iff₀ (by positivity)]
        have e : c⁻¹ / 100 * c ^ 3 = c ^ 2 / 100 := by field_simp
        rw [e]; linarith
  have t2 : 2 * G / Real.sqrt (N * (c⁻¹ / 2)) ≤ c⁻¹ / 2 := by
    have hq : 0 < G * c ^ 3 / c := by positivity
    have hsq : G * c ^ 3 / c ≤ Real.sqrt (N * (c⁻¹ / 2)) := by
      have h1 : (G * c ^ 3 / c) ^ 2 ≤ N * (c⁻¹ / 2) := by
        have e1 : (G * c ^ 3 / c) ^ 2 = G ^ 2 * (c ^ 3) ^ 2 * (1 / c ^ 2) := by field_simp
        have e2 : 1 / c ^ 2 ≤ c⁻¹ / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
          have : c⁻¹ * c ^ 2 = c := by field_simp
          rw [this]; linarith
        rw [e1]
        calc G ^ 2 * (c ^ 3) ^ 2 * (1 / c ^ 2) ≤ N * (1 / c ^ 2) := by gcongr
          _ ≤ N * (c⁻¹ / 2) := mul_le_mul_of_nonneg_left e2 (le_trans (by positivity) hN)
      have h := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq hq.le] at h
    calc 2 * G / Real.sqrt (N * (c⁻¹ / 2)) ≤ 2 * G / (G * c ^ 3 / c) := div_le_div_of_nonneg_left (by positivity) hq hsq
      _ = 2 / c ^ 2 := by field_simp
      _ ≤ c⁻¹ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have e : c⁻¹ / 2 * c ^ 2 = c / 2 := by field_simp
        rw [e]; linarith
  have matrix_linear_eq_lem_9940 : 19 * (c⁻¹ / 100) + c⁻¹ / 100 + c⁻¹ / 2 ≤ c⁻¹ := by
    have : 0 < c⁻¹ := inv_pos.2 hc0
    linarith
  linarith

theorem core_arithmetic_prop_lem_470 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) :
    let ε := ConvexMeasureNs1482.tendstoDef sc 1
    let δ := ε / 100
    let N := ⌈sc.G ^ 2 * sc.T ^ 2⌉₊
    let S := N * (sc.G + 8 * δ) + sc.G + 2 * δ
    0 < δ ∧ 0 < N ∧ ε / 2 + N * (N * (sc.G + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * sc.ω.Λ)) ≤ ε ∧
      19 * δ + 2 * sc.G / Real.sqrt N + 2 * sc.G / Real.sqrt (N * (ε / 2)) ≤ ε := by
  intro ε δ N S
  have h_deriv_coeff_eq_hyp_2 : ε = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  have h_step_hyp_18116 : δ = ε / 100 := rfl
  have h_tot_deg_le_hyp_6 : N = ⌈sc.G ^ 2 * sc.T ^ 2⌉₊ := rfl
  have hSd : S = N * (sc.G + 8 * δ) + sc.G + 2 * δ := rfl
  clear_value ε δ N S
  obtain ⟨val_fld_2864, -, he⟩ := hT
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.prop_fld_1558
  have h_lt_hyp_36 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  generalize sc.T = T at *
  generalize sc.G = G at *
  generalize sc.ω.Λ = Λ at *
  generalize sc.e = e at *
  have val_fld_5822 : (1000000 : ℝ) ≤ T := by
    calc (1000000 : ℝ) = 10 ^ 6 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := val_fld_2864
  clear val_fld_2864
  have h_lt_hyp_1728 : 0 < T := by linarith
  have val_fld_2938 : 1 ≤ G := by linarith
  have h_lt_hyp_2122 : 0 < G := by linarith
  obtain ⟨c, hcpos, hc3, hε⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 3 = T ∧ ε = c⁻¹ := by
    refine ⟨T ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos h_lt_hyp_1728 _, ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]; norm_num
    · rw [h_deriv_coeff_eq_hyp_2, pow_one, Real.rpow_neg h_lt_hyp_1728.le]
  clear h_deriv_coeff_eq_hyp_2
  have h_le_hyp_13652 : 100 ≤ c := by
    by_contra h
    push Not at h
    have : c ^ 3 < 100 ^ 3 := pow_lt_pow_left₀ h hcpos.le (by norm_num)
    linarith
  have norm_le_lem_26 : 10000 ≤ c ^ 2 := by nlinarith
  have h_card_hyp_30 : c ≤ T := by rw [← hc3]; nlinarith
  have h_ideal_eq_hyp_18 : e * T ^ 20 ≤ 1 := by
    have h_le_hyp_11598 : T ^ (-20 : ℝ) = (T ^ 20)⁻¹ := by
      rw [Real.rpow_neg h_lt_hyp_1728.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h_le_hyp_11598] at he
    have hp : 0 < T ^ 20 := by positivity
    calc e * T ^ 20 ≤ (T ^ 20)⁻¹ * T ^ 20 := mul_le_mul_of_nonneg_right he hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  have h_le_hyp_8320 : G ^ 20 * T ^ 400 ≤ Λ := by
    have h1 : G * T ^ 20 ≤ G / e := by
      rw [le_div_iff₀ h_lt_hyp_36]
      nlinarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 20
    rw [mul_pow, ← pow_mul] at h2
    exact h2.trans hΛ
  have hδ : δ = 1 / (100 * c) := by rw [h_step_hyp_18116, hε]; field_simp
  have h_lt_hyp_178 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have h_mem_hyp_3950 : 1 / δ ≤ T := by rw [hδ, one_div_one_div, ← hc3]; nlinarith
  have h_le_hyp_10026 : 1 ≤ G ^ 2 * T ^ 2 := by
    have : 1 ≤ G ^ 2 := one_le_pow₀ val_fld_2938
    have : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have hN1 : G ^ 2 * T ^ 2 ≤ N := by rw [h_tot_deg_le_hyp_6]; exact Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 2 * (G ^ 2 * T ^ 2) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ G ^ 2 * T ^ 2 by positivity)
    rw [← h_tot_deg_le_hyp_6] at this
    linarith
  have h_le_hyp_1950 : 0 < N := by
    rw [h_tot_deg_le_hyp_6]; exact Nat.ceil_pos.2 (by positivity)
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hS1 : G ≤ S := by rw [hSd]; nlinarith
  have hS2 : S ≤ 21 * (G ^ 3 * T ^ 2) := by
    have a : G + 8 * δ ≤ 9 * G := by linarith
    have b : (N : ℝ) * (G + 8 * δ) ≤ 2 * (G ^ 2 * T ^ 2) * (9 * G) :=
      mul_le_mul hN2 a (by linarith) (by positivity)
    have c' : G ≤ G ^ 3 * T ^ 2 := by
      have : G * 1 ≤ G * (G ^ 2 * T ^ 2) := mul_le_mul_of_nonneg_left h_le_hyp_10026 h_lt_hyp_2122.le
      nlinarith
    rw [hSd]; nlinarith
  refine ⟨h_lt_hyp_178, h_le_hyp_1950, ?_, ?_⟩
  · have := convex_measure_prop_of_matrix_sum_lem val_fld_5822 hcpos h_card_hyp_30 val_fld_2938 h_lt_hyp_178 h_mem_hyp_3950 val_fld_4070 hN2 hS1 hS2 h_le_hyp_8320
    rw [hε]; linarith
  · have := sqrt_le_lem_42 h_le_hyp_13652 hc3 h_lt_hyp_2122 hN1
    rw [h_step_hyp_18116, hε]; exact this

end ArtinDedekindLSeries.MatrixLinearNs2808
