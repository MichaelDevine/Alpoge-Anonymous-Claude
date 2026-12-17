module
public import Proofs.Measure.MeasureExpLog2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498.ExpLogNs21

open aux_sym_10207.AuxNs5455

theorem sqrt_le_lem_96 {aux_sym_1212 C' Θ h r R N lq h_step_48776 : ℝ} {aux_sym_491 : ℕ} (h_step_38903 : 1 ≤ aux_sym_1212) (hC' : aux_sym_1212 ≤ C') (hΘ : 100 ≤ Θ)
    (hh : 1 ≤ h) (hr0 : 0 ≤ r) (hr : r ≤ Θ) (h_step_12408 : 0 ≤ R) (hR : R ≤ Θ) (aux_sym_6804 : 0 ≤ N) (hN : N ≤ 2 * Θ ^ 2)
    (h_step_49658 : 0 ≤ lq) (hlq : lq ≤ Θ) (h_step_37385 : 0 ≤ h_step_48776) (h_step_10141 : h_step_48776 ≤ Θ) (h_step_32113 : 2 / 5 * h * C' * Θ ^ 6 ≤ aux_sym_491)
    (h_step_23884 : (aux_sym_491 : ℝ) ≤ 2 / 5 * h * C' * Θ ^ 6 + 1) :
    aux_sym_1212 * r ^ 2 * (R + Real.sqrt (N * lq) * h_step_48776) * (2 / 5 * h) ≤ aux_sym_491 ∧
      (aux_sym_491 : ℝ) ≤ 2 / 5 * h * (C' * Θ ^ 7) ^ aux_sym_1212 := by
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h_step_17917 : 1 ≤ C' := le_trans h_step_38903 hC'
  have hs : Real.sqrt (N * lq) ≤ Θ ^ 2 := by
    have h1 : N * lq ≤ 2 * Θ ^ 2 * Θ := mul_le_mul hN hlq h_step_49658 (by positivity)
    have h3 : 0 ≤ Θ ^ 3 * (Θ - 2) := mul_nonneg (pow_nonneg h_step_23845 3) (by linarith)
    have h2 : 2 * Θ ^ 2 * Θ ≤ (Θ ^ 2) ^ 2 := by nlinarith [h3]
    calc Real.sqrt (N * lq) ≤ Real.sqrt ((Θ ^ 2) ^ 2) := Real.sqrt_le_sqrt (le_trans h1 h2)
      _ = Θ ^ 2 := Real.sqrt_sq (by positivity)
  have h_step_54353 : 0 ≤ R + Real.sqrt (N * lq) * h_step_48776 := add_nonneg h_step_12408 (mul_nonneg (Real.sqrt_nonneg _) h_step_37385)
  have hX : R + Real.sqrt (N * lq) * h_step_48776 ≤ Θ + Θ ^ 2 * Θ :=
    add_le_add hR (mul_le_mul hs h_step_10141 h_step_37385 (by positivity))
  have aux_sym_4352 : r ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have aux_sym_10106 : r ^ 2 * (R + Real.sqrt (N * lq) * h_step_48776) ≤ Θ ^ 6 := by
    have h1 : r ^ 2 * (R + Real.sqrt (N * lq) * h_step_48776) ≤ Θ ^ 2 * (Θ + Θ ^ 2 * Θ) :=
      mul_le_mul aux_sym_4352 hX h_step_54353 (by positivity)
    have h5 : 0 ≤ Θ ^ 5 * (Θ - 2) := mul_nonneg (pow_nonneg h_step_23845 5) (by linarith)
    have h_step_18467 : Θ ^ 3 ≤ Θ ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith [h5, h_step_18467]
  have hϖ : 0 ≤ 2 / 5 * h := by linarith
  refine ⟨?_, ?_⟩
  · calc aux_sym_1212 * r ^ 2 * (R + Real.sqrt (N * lq) * h_step_48776) * (2 / 5 * h)
          = aux_sym_1212 * (r ^ 2 * (R + Real.sqrt (N * lq) * h_step_48776)) * (2 / 5 * h) := by ring
      _ ≤ C' * Θ ^ 6 * (2 / 5 * h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC' aux_sym_10106 (mul_nonneg (by positivity) h_step_54353) (by linarith)) hϖ
      _ = 2 / 5 * h * C' * Θ ^ 6 := by ring
      _ ≤ aux_sym_491 := h_step_32113
  · have hP : 2 / 5 ≤ 2 / 5 * h * C' * Θ ^ 6 := by
      have h1 : (1 : ℝ) ≤ Θ ^ 6 := one_le_pow₀ (by linarith)
      have h2 : 1 ≤ C' * Θ ^ 6 := by nlinarith
      nlinarith
    have hbase : 1 ≤ C' * Θ ^ 7 := by
      have h1 : (1 : ℝ) ≤ Θ ^ 7 := one_le_pow₀ (by linarith)
      nlinarith
    have aux_sym_5406 : C' * Θ ^ 7 ≤ (C' * Θ ^ 7) ^ aux_sym_1212 := by
      calc C' * Θ ^ 7 = (C' * Θ ^ 7) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (C' * Θ ^ 7) ^ aux_sym_1212 := Real.rpow_le_rpow_of_exponent_le hbase h_step_38903
    have h_step_7542 : 2 / 5 * h * (C' * Θ ^ 7) = 2 / 5 * h * C' * Θ ^ 6 * Θ := by ring
    have h_step_45819 : 2 / 5 * h * C' * Θ ^ 6 * 100 ≤ 2 / 5 * h * C' * Θ ^ 6 * Θ :=
      mul_le_mul_of_nonneg_left hΘ (by linarith)
    calc (aux_sym_491 : ℝ) ≤ 2 / 5 * h * (C' * Θ ^ 7) := by rw [h_step_7542]; linarith
      _ ≤ 2 / 5 * h * (C' * Θ ^ 7) ^ aux_sym_1212 := mul_le_mul_of_nonneg_left aux_sym_5406 hϖ

theorem le_of_sqrt_lem_5 {h W aux_sym_7879 D X s e L nn m ε ν N₀ C₂ C aux_sym_6077 : ℝ} {r : ℕ} (hh : 0 ≤ h) (h_step_30850 : 0 ≤ W)
    (h_step_40416 : aux_sym_7879 = ((r : ℝ) + 1) / 2 * W) (hW : W ≤ N₀ * nn) (hD : D ≤ h * W * s + h * N₀ * X)
    (hs : s ≤ e + 4 * nn * L) (h_step_14704 : 0 ≤ L) (hL : L ≤ 1) (hX : 0 ≤ X) (hr : 1 ≤ r) (hrn : (r : ℝ) ≤ nn)
    (hm0 : 0 ≤ m) (hmn : m ≤ nn) (hN₀ : 1 ≤ N₀) (hε0 : 0 ≤ ε) (aux_sym_3785 : ε ≤ 1) (h_step_12390 : 0 ≤ ν)
    (hν : ν ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt N₀) (hC₂ : 0 ≤ C₂) (hC : C₂ + 3 ≤ C) (htc : aux_sym_6077 ≤ h) :
    (10 * (r : ℝ))⁻¹ * (10 * (((r + 1).choose 2 : ℕ) : ℝ) * D + C₂ * (2 / 5 * h) * (r : ℝ) ^ 3 * (ν + 1) ^ 2) + aux_sym_6077 ≤
      h * aux_sym_7879 * e + C * h * (N₀ * ((r : ℝ) + 1)) * (X + nn ^ 2) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hnn : 1 ≤ nn := le_trans hr1 hrn
  have hch : (((r + 1).choose 2 : ℕ) : ℝ) = ((r : ℝ) + 1) * r / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have hLHS : (10 * (r : ℝ))⁻¹ * (10 * (((r + 1).choose 2 : ℕ) : ℝ) * D + C₂ * (2 / 5 * h) * (r : ℝ) ^ 3 * (ν + 1) ^ 2) =
      ((r : ℝ) + 1) / 2 * D + C₂ * h * ((r : ℝ) ^ 2 * (ν + 1) ^ 2) / 25 := by
    rw [hch]; field_simp; ring
  rw [hLHS, h_step_40416]
  have aux_sym_6804 : (0 : ℝ) ≤ N₀ := by linarith
  have hs1 : 1 ≤ Real.sqrt (m + 1) := Real.one_le_sqrt.mpr (by linarith)
  have hs0 : 1 ≤ Real.sqrt N₀ := Real.one_le_sqrt.mpr hN₀
  have h_step_31800 : ν + 1 ≤ 3 * Real.sqrt (m + 1) * Real.sqrt N₀ := by
    have a1 : ε * Real.sqrt N₀ ≤ Real.sqrt N₀ := mul_le_of_le_one_left (Real.sqrt_nonneg _) aux_sym_3785
    have a2 : Real.sqrt N₀ ≤ Real.sqrt (m + 1) * Real.sqrt N₀ := le_mul_of_one_le_left (Real.sqrt_nonneg _) hs1
    have a3 : ν ≤ ε * Real.sqrt N₀ + Real.sqrt (m + 1) * Real.sqrt N₀ := by linarith [hν, add_mul ε (Real.sqrt (m + 1)) (Real.sqrt N₀)]
    linarith
  have h_step_38248 : (ν + 1) ^ 2 ≤ 9 * (nn + 1) * N₀ := by
    have h1 : (ν + 1) ^ 2 ≤ (3 * Real.sqrt (m + 1) * Real.sqrt N₀) ^ 2 := pow_le_pow_left₀ (by linarith) h_step_31800 2
    have h2 : (3 * Real.sqrt (m + 1) * Real.sqrt N₀) ^ 2 = 9 * (m + 1) * N₀ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
    have h3 : 9 * (m + 1) * N₀ ≤ 9 * (nn + 1) * N₀ := mul_le_mul_of_nonneg_right (by linarith) aux_sym_6804
    linarith
  have h_step_39528 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
  have hQ : 0 ≤ h * ((r : ℝ) + 1) * N₀ := mul_nonneg (mul_nonneg hh h_step_39528) aux_sym_6804
  have h_step_22423 : 0 ≤ h * ((r : ℝ) + 1) * N₀ * nn ^ 2 := mul_nonneg hQ (by positivity)
  have h_step_12133 : 0 ≤ h * ((r : ℝ) + 1) * N₀ * X := mul_nonneg hQ hX
  have hA : ((r : ℝ) + 1) / 2 * D ≤ ((r : ℝ) + 1) / 2 * (h * W * e) + ((r : ℝ) + 1) / 2 * (h * W * (4 * nn * L)) +
      h * ((r : ℝ) + 1) * N₀ * X / 2 := by
    have h1 : h * W * s ≤ h * W * (e + 4 * nn * L) := mul_le_mul_of_nonneg_left hs (mul_nonneg hh h_step_30850)
    have h2 : ((r : ℝ) + 1) / 2 * D ≤ ((r : ℝ) + 1) / 2 * (h * W * (e + 4 * nn * L) + h * N₀ * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : ((r : ℝ) + 1) / 2 * (h * W * (e + 4 * nn * L) + h * N₀ * X) = ((r : ℝ) + 1) / 2 * (h * W * e) +
        ((r : ℝ) + 1) / 2 * (h * W * (4 * nn * L)) + h * ((r : ℝ) + 1) * N₀ * X / 2 := by ring
    linarith
  have hB : ((r : ℝ) + 1) / 2 * (h * W * (4 * nn * L)) ≤ 2 * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) := by
    have h1 : W * L ≤ N₀ * nn := le_trans (mul_le_of_le_one_right h_step_30850 hL) hW
    have h2 : h * ((r : ℝ) + 1) * nn * (W * L) ≤ h * ((r : ℝ) + 1) * nn * (N₀ * nn) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hh h_step_39528) (by linarith))
    calc ((r : ℝ) + 1) / 2 * (h * W * (4 * nn * L)) = 2 * (h * ((r : ℝ) + 1) * nn * (W * L)) := by ring
      _ ≤ 2 * (h * ((r : ℝ) + 1) * nn * (N₀ * nn)) := by linarith
      _ = 2 * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) := by ring
  have h_step_9951 : C₂ * h * ((r : ℝ) ^ 2 * (ν + 1) ^ 2) / 25 ≤ C₂ * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) := by
    have h1 : (r : ℝ) ^ 2 * (ν + 1) ^ 2 ≤ (r : ℝ) ^ 2 * (9 * (nn + 1) * N₀) :=
      mul_le_mul_of_nonneg_left h_step_38248 (by positivity)
    have aux_sym_8407 : (r : ℝ) ^ 2 ≤ ((r : ℝ) + 1) * nn := by
      calc (r : ℝ) ^ 2 = (r : ℝ) * r := by ring
        _ ≤ ((r : ℝ) + 1) * nn := mul_le_mul (by linarith) hrn (by positivity) h_step_39528
    have h2 : (r : ℝ) ^ 2 * (nn + 1) ≤ 2 * ((r : ℝ) + 1) * nn ^ 2 := by
      calc (r : ℝ) ^ 2 * (nn + 1) ≤ (((r : ℝ) + 1) * nn) * (nn + 1) := mul_le_mul_of_nonneg_right aux_sym_8407 (by linarith)
        _ ≤ (((r : ℝ) + 1) * nn) * (2 * nn) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h_step_39528 (by linarith))
        _ = 2 * ((r : ℝ) + 1) * nn ^ 2 := by ring
    have h3 : (r : ℝ) ^ 2 * (9 * (nn + 1) * N₀) ≤ 9 * N₀ * (2 * ((r : ℝ) + 1) * nn ^ 2) := by
      calc (r : ℝ) ^ 2 * (9 * (nn + 1) * N₀) = 9 * N₀ * ((r : ℝ) ^ 2 * (nn + 1)) := by ring
        _ ≤ 9 * N₀ * (2 * ((r : ℝ) + 1) * nn ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : C₂ * h * ((r : ℝ) ^ 2 * (ν + 1) ^ 2) ≤ C₂ * h * (9 * N₀ * (2 * ((r : ℝ) + 1) * nn ^ 2)) :=
      mul_le_mul_of_nonneg_left (le_trans h1 h3) (mul_nonneg hC₂ hh)
    have h5 : 0 ≤ C₂ * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) := mul_nonneg hC₂ h_step_22423
    have aux_sym_10106 : C₂ * h * (9 * N₀ * (2 * ((r : ℝ) + 1) * nn ^ 2)) = 18 * (C₂ * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2)) := by
      ring
    linarith
  have hE : aux_sym_6077 ≤ h * ((r : ℝ) + 1) * N₀ * nn ^ 2 := by
    have h1 : 1 ≤ ((r : ℝ) + 1) * N₀ * nn ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hN₀) (one_le_pow₀ hnn)
    have h2 : h * 1 ≤ h * (((r : ℝ) + 1) * N₀ * nn ^ 2) := mul_le_mul_of_nonneg_left h1 hh
    have h3 : h * (((r : ℝ) + 1) * N₀ * nn ^ 2) = h * ((r : ℝ) + 1) * N₀ * nn ^ 2 := by ring
    linarith
  have hK : (C₂ + 3) * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) ≤ C * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) :=
    mul_le_mul_of_nonneg_right hC h_step_22423
  have hKX : (1 / 2 : ℝ) * (h * ((r : ℝ) + 1) * N₀ * X) ≤ C * (h * ((r : ℝ) + 1) * N₀ * X) :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_12133
  have hR : h * (((r : ℝ) + 1) / 2 * W) * e + C * h * (N₀ * ((r : ℝ) + 1)) * (X + nn ^ 2) =
      ((r : ℝ) + 1) / 2 * (h * W * e) + C * (h * ((r : ℝ) + 1) * N₀ * X) +
        C * (h * ((r : ℝ) + 1) * N₀ * nn ^ 2) := by ring
  rw [hR]
  linarith

theorem sqrt_le_lem_83 {ν ε m N₀ : ℝ} (hm : 0 ≤ m) (hN₀ : 1 ≤ N₀) (aux_sym_3785 : ε ≤ 1)
    (hν : ν ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt N₀) : ν + 1 ≤ 3 * Real.sqrt (m + 1) * Real.sqrt N₀ := by
  have hs1 : 1 ≤ Real.sqrt (m + 1) := Real.one_le_sqrt.mpr (by linarith)
  have hs0 : 1 ≤ Real.sqrt N₀ := Real.one_le_sqrt.mpr hN₀
  have a1 : ε * Real.sqrt N₀ ≤ Real.sqrt N₀ := mul_le_of_le_one_left (Real.sqrt_nonneg _) aux_sym_3785
  have a2 : Real.sqrt N₀ ≤ Real.sqrt (m + 1) * Real.sqrt N₀ := le_mul_of_one_le_left (Real.sqrt_nonneg _) hs1
  have a3 : ν ≤ ε * Real.sqrt N₀ + Real.sqrt (m + 1) * Real.sqrt N₀ := by
    linarith [hν, add_mul ε (Real.sqrt (m + 1)) (Real.sqrt N₀)]
  linarith

theorem exp_le_lem_33 {η : ℝ} (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 10000) : Real.exp (((logDef_54 η : ℤ) : ℝ) * η) ≤ 2 := by
  have a1 : ((logDef_54 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by unfold logDef_54; exact Int.ceil_lt_add_one _
  have a2 : ((logDef_54 η : ℤ) : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right a1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have a3 : Real.log 1.8 + 1 / 10 ≤ Real.log 2 := by
    have b := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2 / 1.8)
    rw [Real.log_div (by norm_num) (by norm_num)] at b
    norm_num at b ⊢
    linarith
  calc Real.exp (((logDef_54 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = 2 := Real.exp_log (by norm_num)

end aux_sym_10207.AuxNs259.AuxNs1498.ExpLogNs21
