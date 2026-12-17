module
public import Proofs.Measure.MeasureLogSqrt5
public import Proofs.Measure.MeasureZmodDistDefs

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs4777.AuxNs4210

theorem sqrt_le_lem_39 {x a₄ ρ T B c c' L R : ℝ} (hx : 10000 ≤ x) (hB : 100 * |B| ≤ x) (aux_sym_9572 : 1 ≤ T)
    (hX1 : 1 ≤ x ^ a₄) (hρ : ρ ≤ x ^ a₄) (hc1 : 1 ≤ c) (hc : c ≤ x ^ a₄ * (2 * x)) (h_step_14888 : 1 ≤ c')
    (hc' : c' ≤ x ^ a₄ * x) (h_step_14704 : 0 ≤ L) (hL : L ≤ |B| * x) (hR : x ^ (3 * a₄ + 10) ≤ R) :
    ρ * Real.sqrt c + 1 / T + 100 * Real.sqrt (c' * x ^ 4) * L ≤ R := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have hB0 := abs_nonneg B
  have hsq : ∀ y : ℝ, 1 ≤ y → Real.sqrt y ≤ y := fun y hy =>
    (Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y); linarith)).trans
      (Real.sqrt_sq (by linarith)).le
  have h_step_31342 : x ^ (3 * a₄ + 10) = (x ^ a₄) ^ 3 * x ^ 10 := by
    rw [Real.rpow_add hxpos, show (3 : ℝ) * a₄ = a₄ * ((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hxpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h_step_31342] at hR
  have h_step_22640 : 0 ≤ ρ ∨ ρ < 0 := le_or_gt 0 ρ
  have e1 : ρ * Real.sqrt c ≤ x ^ a₄ * (x ^ a₄ * (2 * x)) := by
    rcases h_step_22640 with h_step_22640 | h_step_22640
    · exact mul_le_mul hρ ((hsq _ hc1).trans hc) (Real.sqrt_nonneg _) (by positivity)
    · have : ρ * Real.sqrt c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h_step_22640.le (Real.sqrt_nonneg _)
      have : 0 ≤ x ^ a₄ * (x ^ a₄ * (2 * x)) := by positivity
      linarith
  have aux_sym_4074 : (1 : ℝ) ≤ c' * x ^ 4 := one_le_mul_of_one_le_of_one_le h_step_14888 (one_le_pow₀ hx1)
  have e2 : Real.sqrt (c' * x ^ 4) ≤ x ^ a₄ * x * x ^ 4 :=
    (hsq _ aux_sym_4074).trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  have aux_sym_7858 : 100 * Real.sqrt (c' * x ^ 4) * L ≤ 100 * (x ^ a₄ * x * x ^ 4) * (|B| * x) :=
    mul_le_mul (by linarith) hL h_step_14704 (by positivity)
  have aux_sym_755 : 100 * |B| * (x ^ a₄ * x ^ 6) ≤ x * (x ^ a₄ * x ^ 6) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  have aux_sym_6595 : 1 / T ≤ 1 := (div_le_one aux_sym_4786).mpr aux_sym_9572
  have hX2 : (x ^ a₄) ^ 2 ≤ (x ^ a₄) ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_step_26865 : x ^ a₄ ≤ (x ^ a₄) ^ 3 := by simpa using pow_le_pow_right₀ hX1 (by norm_num : 1 ≤ 3)
  have h13 : (1 : ℝ) ≤ (x ^ a₄) ^ 3 := one_le_pow₀ hX1
  have f1 := mul_le_mul_of_nonneg_right hX2 (by positivity : (0 : ℝ) ≤ 2 * x)
  have f2 := mul_le_mul_of_nonneg_right h_step_26865 (by positivity : (0 : ℝ) ≤ x ^ 7)
  have aux_sym_2616 := mul_le_mul_of_nonneg_right h13 (by positivity : (0 : ℝ) ≤ x)
  have g1 : 3 * x ≤ x ^ 2 := by nlinarith
  have g2 : 2 * x ^ 9 ≤ x ^ 10 := by nlinarith [pow_nonneg hxpos.le 9]
  have h_step_42554 : 3 * x + x ^ 7 ≤ x ^ 10 := by
    linarith [pow_le_pow_right₀ hx1 (show 2 ≤ 9 by norm_num), pow_le_pow_right₀ hx1 (show 7 ≤ 9 by norm_num)]
  have aux_sym_9157 := mul_le_mul_of_nonneg_left h_step_42554 (by positivity : (0 : ℝ) ≤ (x ^ a₄) ^ 3)
  linarith

theorem sqrt_le_lem_81 {x A ε o T Φ F c c' w aux_sym_9003 : ℝ} (aux_sym_8442 a : ℕ) (hx : 10000 ≤ x) (aux_sym_9572 : 1 ≤ T)
    (hw : x ^ (aux_sym_8442 + a + 6) ≤ w) (h_step_41654 : w ≤ T) (aux_sym_5848 : w ≤ Real.sqrt T) (hε0 : 0 ≤ ε) (aux_sym_3785 : ε ≤ x ^ (-(A + 1)))
    (hA : A ≤ aux_sym_8442) (ho : o ≤ w⁻¹) (h_step_6791 : aux_sym_9003 = w⁻¹) (h_step_7447 : 1 ≤ Φ) (h_step_12193 : Φ ≤ x ^ a * x) (hF : F ≤ Φ)
    (hc' : 0 < c') (hcc : c ≤ 4 * c') :
    o + 2 * (1 / T) + 5 * (1 / T) + (ε * Real.sqrt (c / c') + aux_sym_9003 + aux_sym_9003 + F / Real.sqrt T) * Real.sqrt Φ +
      2 * Φ / T ≤ x ^ (-A) * Real.sqrt Φ := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have hw0 : 0 < w := lt_of_lt_of_le (pow_pos hxpos _) hw
  have h_step_6991 : 0 ≤ w⁻¹ := by positivity
  have h_step_13103 : 0 < Real.sqrt T := Real.sqrt_pos.mpr aux_sym_4786
  have h_step_1054 : 0 < x ^ (-A) := Real.rpow_pos_of_pos hxpos _
  have h_step_37252 : (x ^ aux_sym_8442)⁻¹ ≤ x ^ (-A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hxpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hA)
  have h_step_55761 : ε ≤ x ^ (-A) / x := by
    refine aux_sym_3785.trans (le_of_eq ?_)
    rw [show -(A + 1) = -A - 1 by ring, Real.rpow_sub hxpos, Real.rpow_one]
  have h_step_28292 : c / c' ≤ 4 := by
    rw [div_le_iff₀ hc']
    exact hcc
  have hsr : Real.sqrt (c / c') ≤ 2 := by
    calc _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h_step_28292
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hε₁ : ε * Real.sqrt (c / c') + aux_sym_9003 + aux_sym_9003 ≤ x ^ (-A) / 4 + 2 * w⁻¹ := by
    have h1 := mul_le_mul h_step_55761 hsr (Real.sqrt_nonneg _) (by positivity)
    have h2 : x ^ (-A) / x * 2 ≤ x ^ (-A) / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hxpos (by norm_num)]
      have := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ x by linarith) h_step_1054.le
      linarith
    rw [h_step_6791]
    linarith
  have h_step_33833 : 1 / T ≤ w⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hw0 h_step_41654
  have h_step_33908 : F / Real.sqrt T ≤ Φ * w⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hF (inv_anti₀ hw0 aux_sym_5848) (by positivity) (by linarith)
  have h_step_30361 : 2 * Φ / T ≤ 2 * Φ * w⁻¹ := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h_step_33833 (by linarith)
  have h_step_2030 : 26 * Φ * x ^ aux_sym_8442 ≤ w := by
    refine le_trans ?_ hw
    rw [pow_add, pow_add]
    have h_step_27729 : 26 * x ≤ x ^ 6 := by
      have h2 : 26 * x ≤ x ^ 2 := by nlinarith
      linarith [pow_le_pow_right₀ hx1 (show 2 ≤ 6 by norm_num)]
    have h1 : 26 * Φ ≤ x ^ a * x ^ 6 := by
      have := mul_le_mul_of_nonneg_left h_step_27729 (by positivity : (0 : ℝ) ≤ x ^ a)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ x ^ aux_sym_8442)
    linarith
  have h_step_27586 : 13 * Φ * w⁻¹ ≤ x ^ (-A) / 2 := by
    have hxA : 0 < x ^ aux_sym_8442 := by positivity
    have h1 : 13 * Φ * w⁻¹ ≤ (x ^ aux_sym_8442)⁻¹ / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hw0]
      have h2 : (x ^ aux_sym_8442)⁻¹ / 2 * (26 * Φ * x ^ aux_sym_8442) ≤ (x ^ aux_sym_8442)⁻¹ / 2 * w :=
        mul_le_mul_of_nonneg_left h_step_2030 (by positivity)
      have h3 : (x ^ aux_sym_8442)⁻¹ / 2 * (26 * Φ * x ^ aux_sym_8442) = 13 * Φ := by
        field_simp
        ring
      linarith
    linarith
  have h_step_34249 : (1 : ℝ) ≤ Real.sqrt Φ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt h_step_7447
  have hsum : ε * Real.sqrt (c / c') + aux_sym_9003 + aux_sym_9003 + F / Real.sqrt T ≤ x ^ (-A) / 4 + 2 * w⁻¹ + Φ * w⁻¹ := by
    linarith
  have g1 := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ Real.sqrt Φ)
  have g2 : o + 2 * (1 / T) + 5 * (1 / T) ≤ 8 * w⁻¹ * Real.sqrt Φ := by
    have := le_mul_of_one_le_right h_step_6991 h_step_34249
    linarith
  have aux_sym_8244 : 2 * Φ * w⁻¹ ≤ 2 * Φ * w⁻¹ * Real.sqrt Φ := le_mul_of_one_le_right (by positivity) h_step_34249
  have aux_sym_10718 : (x ^ (-A) / 4 + 13 * Φ * w⁻¹) * Real.sqrt Φ ≤ x ^ (-A) * Real.sqrt Φ :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have aux_sym_1654 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_7447 h_step_6991) (Real.sqrt_nonneg Φ)
  linarith

theorem aux_lem_23859 {H T : ℝ} {ω : aux_sym_9833.AuxNs26} (hT : 10 ^ 12 ≤ T) (hH : T ^ 3 ≤ H) (hΛ : (H * T) ^ 280 ≤ ω.Λ) :
    aux_sym_10207.AuxNs207.AuxStruct74 ((H * T) ^ 2) T (1 / T) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_6656 : 1 ≤ H := le_trans (one_le_pow₀ aux_sym_9572) hH
  have h_step_10558 : T ≤ H * T := le_mul_of_one_le_left aux_sym_4786.le h_step_6656
  have h_step_34713 : 1 ≤ H * T := aux_sym_9572.trans h_step_10558
  have h_step_24087 : H * T ≤ (H * T) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_step_34713 (by linarith : (0 : ℝ) ≤ H * T)
    linarith
  refine ⟨le_trans (by norm_num) (hT.trans (h_step_10558.trans h_step_24087)), le_trans (by norm_num) hT, h_step_10558.trans h_step_24087, ?_,
    le_rfl, (div_le_one aux_sym_4786).mpr aux_sym_9572, ⟨ω, ?_⟩⟩
  · calc T ^ 8 = (T ^ 3) ^ 2 * T ^ 2 := by ring
      _ ≤ H ^ 2 * T ^ 2 := by gcongr
      _ = (H * T) ^ 2 := by ring
  · calc ((H * T) ^ 2) ^ 140 = (H * T) ^ 280 := by ring
      _ ≤ ω.Λ := hΛ

theorem aux_le_lem_5235 {x T : ℝ} (hx1 : 1 ≤ x) (aux_sym_4786 : 0 < T) (k n : ℕ) (hn : n ≠ 0) (h : x ^ (k * n) ≤ T) :
    x ^ k ≤ T ^ ((n : ℝ)⁻¹) := by
  have h1 : (x ^ k) ^ n ≤ (T ^ ((n : ℝ)⁻¹)) ^ n := by
    rw [← pow_mul, Real.rpow_inv_natCast_pow aux_sym_4786.le hn]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn).mp h1

theorem aux_le_lem_2111 {T : ℝ} (aux_sym_4786 : 0 < T) (hu : 4 ≤ T ^ (1 / 1000 : ℝ)) : 3 * T ^ (1 / 1000 : ℝ) ≤ T := by
  have h_step_10942 : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h2 : (T ^ (1 / 1000 : ℝ)) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [h_step_10942] at h2
  have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ T ^ (1 / 1000 : ℝ) by linarith)
    (by linarith : (0 : ℝ) ≤ T ^ (1 / 1000 : ℝ))
  nlinarith

theorem sqrt_le_lem_82 {x A ε o T Φ F c c' aux_sym_9003 : ℝ} (aux_sym_8442 a : ℕ) (hx : 10000 ≤ x) (aux_sym_9572 : 1 ≤ T)
    (hw : x ^ (aux_sym_8442 + a + 6) ≤ T ^ (1 / 243 : ℝ)) (hε0 : 0 ≤ ε) (aux_sym_3785 : ε ≤ x ^ (-(A + 1))) (hA : A ≤ aux_sym_8442)
    (ho : o ≤ T ^ (-(1 / 2 : ℝ))) (h_step_6791 : aux_sym_9003 = T ^ (-((1 / 3 : ℝ) ^ 5))) (h_step_7447 : 1 ≤ Φ) (h_step_12193 : Φ ≤ x ^ a * x)
    (hF : F ≤ Φ) (hc' : 0 < c') (hcc : c ≤ 4 * c') :
    o + 2 * (1 / T) + 5 * (1 / T) + (ε * Real.sqrt (c / c') + aux_sym_9003 + aux_sym_9003 + F / Real.sqrt T) * Real.sqrt Φ +
      2 * Φ / T ≤ x ^ (-A) * Real.sqrt Φ := by
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have hw0 : 0 < T ^ (1 / 243 : ℝ) := by positivity
  have h_step_41654 : T ^ (1 / 243 : ℝ) ≤ T := by
    calc T ^ (1 / 243 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = T := Real.rpow_one _
  have aux_sym_5848 : T ^ (1 / 243 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_54339 : aux_sym_9003 = (T ^ (1 / 243 : ℝ))⁻¹ := by
    rw [h_step_6791, show ((1 / 3 : ℝ) ^ 5) = 1 / 243 by norm_num, Real.rpow_neg aux_sym_4786.le]
  have ho' : o ≤ (T ^ (1 / 243 : ℝ))⁻¹ := by
    refine ho.trans ?_
    rw [Real.rpow_neg aux_sym_4786.le]
    exact inv_anti₀ hw0 aux_sym_5848
  refine sqrt_le_lem_81 aux_sym_8442 a hx aux_sym_9572 hw h_step_41654 ?_ hε0 aux_sym_3785 hA ho' h_step_54339 h_step_7447 h_step_12193 hF hc' hcc
  rw [Real.sqrt_eq_rpow]
  exact aux_sym_5848

end aux_sym_10207.AuxNs4777.AuxNs4210
