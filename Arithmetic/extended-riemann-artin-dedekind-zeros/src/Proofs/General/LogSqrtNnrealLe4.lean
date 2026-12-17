module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Proofs.Metric.DistLogNnreal8

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.LogSqrtNs9

open aux_sym_9833


theorem aux_le_lem_447 {q₀ : ℕ} (hq₀ : 2 ≤ q₀) {A : ℝ} (hA : 1 ≤ A) :
    ∃ k : ℕ, A ≤ (q₀ : ℝ) ^ k ∧ (q₀ : ℝ) ^ k ≤ q₀ * A := by
  classical
  have aux_sym_1386 : (1 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hex : ∃ k : ℕ, A ≤ (q₀ : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt A aux_sym_1386
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]
    nlinarith
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : ¬ A ≤ (q₀ : ℝ) ^ j := Nat.find_min hex (by omega)
    rw [hj, pow_succ]
    have aux_sym_2439 : (0 : ℝ) ≤ q₀ := by positivity
    nlinarith [not_le.mp hlt]

theorem sqrt_le_lem_85 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    Real.binEntropy p ≤ 4 * Real.sqrt p := by
  rcases h0.eq_or_lt with hp | hp
  · subst hp; simp
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt h0
  have hs1 : Real.sqrt p ≤ 1 := by
    have := Real.sqrt_le_sqrt (show p ≤ 1 by linarith)
    rwa [Real.sqrt_one] at this
  have aux_sym_2720 : p ≤ Real.sqrt p := by nlinarith
  have key : Real.binEntropy p = p * Real.log p⁻¹ + (1 - p) * Real.log (1 - p)⁻¹ := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    simp only [Real.log_inv]
    ring
  rw [key]
  have hA : p * Real.log p⁻¹ ≤ 2 * Real.sqrt p := by
    have hl : Real.log p⁻¹ = 2 * Real.log (Real.sqrt p)⁻¹ := by
      rw [Real.log_inv, Real.log_inv, Real.log_sqrt h0]; ring
    have hle := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    rw [hl]
    have h1 : p * (2 * Real.log (Real.sqrt p)⁻¹) ≤ p * (2 * ((Real.sqrt p)⁻¹ - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    have h3 : p * (Real.sqrt p)⁻¹ = Real.sqrt p := by
      field_simp
      nlinarith [hsq]
    nlinarith
  have hB : (1 - p) * Real.log (1 - p)⁻¹ ≤ p := by
    have h_step_46913 : 0 < 1 - p := by linarith
    have hle := Real.log_le_sub_one_of_pos (inv_pos.2 h_step_46913)
    have h4 : (1 - p) * Real.log (1 - p)⁻¹ ≤ (1 - p) * ((1 - p)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hle h_step_46913.le
    have h3 : (1 - p) * ((1 - p)⁻¹ - 1) = p := by field_simp; ring
    linarith
  linarith


theorem sqrt_le_lem_89 {T T' e' p : ℝ} {c₁ cF : ℕ} (hT : 100 ≤ T) (hT' : T' = T ^ (2 * c₁ + 10))
    (aux_sym_7719 : e' = (T' ^ (cF + 3))⁻¹) (hp0 : 0 ≤ p) (hp : p ≤ (T ^ (4 * (4 * c₁ + 16)))⁻¹) :
    2 * T ^ (c₁ + 2) * (1 / T' + 1000 * e' * T' + 50 * e' * Real.sqrt T' +
        2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) + 2 * T / (2 * T ^ (c₁ + 2)) +
      50 * e' * (1 + T ^ (c₁ + 2)) * Real.sqrt (2 * T) ≤ (T ^ c₁)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have aux_sym_4153 : 1 ≤ T ^ c₁ := one_le_pow₀ aux_sym_9572
  set D := T ^ c₁ * T with hD
  have hD0 : 0 < D := by positivity
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le aux_sym_4153 aux_sym_9572
  have hΛ : T ^ (c₁ + 2) = D * T := by rw [hD, pow_add]; ring
  have h_step_19466 : T' = D ^ 2 * T ^ 8 := by rw [hT', hD]; ring
  have h_step_9608 : T ^ (4 * (4 * c₁ + 16)) = (D ^ 4 * T ^ 12) ^ 4 := by rw [hD]; ring
  have ha : (T ^ c₁)⁻¹ = T / D := by rw [hD]; field_simp
  have h_step_44833 : 1 ≤ T ^ 8 := one_le_pow₀ aux_sym_9572
  have h_step_44204 : 1 ≤ T' := by rw [h_step_19466]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) h_step_44833
  have h_step_21873 : 0 < T' := by linarith
  have h_step_28532 : e' ≤ (T' ^ 3)⁻¹ := by
    rw [aux_sym_7719]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h_step_44204 (by omega))
  have he'0 : 0 ≤ e' := by rw [aux_sym_7719]; positivity
  have hs : Real.sqrt T' ≤ T' := by
    rw [Real.sqrt_le_iff]; exact ⟨h_step_21873.le, by nlinarith⟩
  have hr : Real.sqrt (2 * T) ≤ 2 * T := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  set X := D ^ 4 * T ^ 12 with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) (one_le_pow₀ aux_sym_9572)
  have h_step_54353 : 0 < X := by linarith
  have hpX : p ≤ (X ^ 4)⁻¹ := by rw [← h_step_9608]; exact hp
  have h_step_47599 : p ≤ 1 / 2 := by
    refine hpX.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (le_trans hT (le_trans (le_self_pow₀ aux_sym_9572
      (by omega : (12 : ℕ) ≠ 0)) (le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hD1))
      (le_self_pow₀ hX1 (by omega : (4 : ℕ) ≠ 0))))))
  have h_step_24100 := sqrt_le_lem_85 hp0 h_step_47599
  have aux_sym_2720 : Real.sqrt p ≤ (X ^ 2)⁻¹ := by
    calc Real.sqrt p ≤ Real.sqrt ((X ^ 4)⁻¹) := Real.sqrt_le_sqrt hpX
      _ = (X ^ 2)⁻¹ := by
        rw [Real.sqrt_inv, show X ^ 4 = (X ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hh : Real.sqrt (Real.binEntropy p) ≤ 2 * X⁻¹ := by
    have h4 : Real.binEntropy p ≤ 4 * (X ^ 2)⁻¹ := h_step_24100.trans (by linarith)
    calc Real.sqrt (Real.binEntropy p) ≤ Real.sqrt (4 * (X ^ 2)⁻¹) := Real.sqrt_le_sqrt h4
      _ = 2 * X⁻¹ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_inv, Real.sqrt_sq h_step_54353.le,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have aux_sym_8602 : 0 ≤ Real.sqrt (Real.binEntropy p) := Real.sqrt_nonneg _
  have hs0 : 0 ≤ Real.sqrt T' := Real.sqrt_nonneg _
  have hr0 : 0 ≤ Real.sqrt (2 * T) := Real.sqrt_nonneg _
  have h_step_6786 : 2 ≤ T ^ 7 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ aux_sym_9572 (by omega)))
  have aux_sym_9278 : 16 ≤ T ^ 3 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ aux_sym_9572 (by omega)))
  have aux_sym_10464 : 10000 ≤ T ^ 2 := by nlinarith
  have h_step_17508 : 2000 ≤ T ^ 15 := le_trans (by linarith) (le_trans aux_sym_10464 (pow_le_pow_right₀ aux_sym_9572 (by norm_num)))
  have h_step_19930 : 200 ≤ T ^ 22 := le_trans (by linarith) (le_trans aux_sym_10464 (pow_le_pow_right₀ aux_sym_9572 (by norm_num)))
  have aux_sym_5308 : D ≤ D ^ 3 := le_self_pow₀ hD1 (by norm_num)
  have aux_sym_1621 : D ≤ D ^ 5 := le_self_pow₀ hD1 (by norm_num)
  have h_step_24382 : 1 ≤ D * T := one_le_mul_of_one_le_of_one_le hD1 aux_sym_9572
  have aux_sym_6470 : 2 * (D * T) * (1 / T') ≤ 1 / D := by
    have e1 : 2 * (D * T) * (1 / T') = 2 / (D * T ^ 7) := by rw [h_step_19466]; field_simp; try ring
    rw [e1, div_le_div_iff₀ (by positivity) hD0]
    have := mul_le_mul_of_nonneg_left h_step_6786 hD0.le
    linarith
  have aux_sym_1948 : 2 * (D * T) * (1000 * e' * T') ≤ 1 / D := by
    have m1 : 2 * (D * T) * (1000 * e' * T') ≤ 2 * (D * T) * (1000 * (T' ^ 3)⁻¹ * T') := by gcongr
    have e1 : 2 * (D * T) * (1000 * (T' ^ 3)⁻¹ * T') = 2000 / (D ^ 3 * T ^ 15) := by
      rw [h_step_19466]; field_simp; try ring
    have h2 : 2000 / (D ^ 3 * T ^ 15) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul aux_sym_5308 h_step_17508 (by norm_num) (by positivity)
      linarith
    linarith
  have aux_sym_2812 : 2 * (D * T) * (50 * e' * Real.sqrt T') ≤ 1 / D := by
    have m1 : 2 * (D * T) * (50 * e' * Real.sqrt T') ≤ 2 * (D * T) * (50 * (T' ^ 3)⁻¹ * T') := by gcongr
    have e1 : 2 * (D * T) * (50 * (T' ^ 3)⁻¹ * T') = 100 / (D ^ 3 * T ^ 15) := by
      rw [h_step_19466]; field_simp; try ring
    have h2 : 100 / (D ^ 3 * T ^ 15) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul aux_sym_5308 h_step_17508 (by norm_num) (by positivity)
      linarith
    linarith
  have aux_sym_8294 : 2 * (D * T) * (2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) ≤ 1 / D := by
    have m1 : 2 * (D * T) * (2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) ≤
        2 * (D * T) * (2 * (2 * T') * (2 * X⁻¹)) := by gcongr
    have e1 : 2 * (D * T) * (2 * (2 * T') * (2 * X⁻¹)) = 16 / (D * T ^ 3) := by
      rw [h_step_19466, hX]; field_simp; try ring
    have h2 : 16 / (D * T ^ 3) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul_of_nonneg_left aux_sym_9278 hD0.le
      linarith
    linarith
  have aux_sym_410 : 2 * T / (2 * (D * T)) = 1 / D := by field_simp
  have aux_sym_987 : 50 * e' * (1 + D * T) * Real.sqrt (2 * T) ≤ 1 / D := by
    have h1 : 1 + D * T ≤ 2 * (D * T) := by linarith
    have m1 : 50 * e' * (1 + D * T) * Real.sqrt (2 * T) ≤ 50 * (T' ^ 3)⁻¹ * (2 * (D * T)) * (2 * T) := by
      gcongr
    have e1 : 50 * (T' ^ 3)⁻¹ * (2 * (D * T)) * (2 * T) = 200 / (D ^ 5 * T ^ 22) := by
      rw [h_step_19466]; field_simp; try ring
    have h2 : 200 / (D ^ 5 * T ^ 22) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul aux_sym_1621 h_step_19930 (by norm_num) (by positivity)
      linarith
    linarith
  rw [hΛ, ha]
  have hsum : 6 / D ≤ T / D := div_le_div_of_nonneg_right (by linarith) hD0.le
  have expand : 2 * (D * T) * (1 / T' + 1000 * e' * T' + 50 * e' * Real.sqrt T' +
      2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) =
      2 * (D * T) * (1 / T') + 2 * (D * T) * (1000 * e' * T') + 2 * (D * T) * (50 * e' * Real.sqrt T') +
      2 * (D * T) * (2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) := by ring
  have aux_sym_843 : 1 / D + 1 / D + 1 / D + 1 / D + 1 / D + 1 / D = 6 / D := by ring
  rw [expand]
  linarith [aux_sym_6470, aux_sym_1948, aux_sym_2812, aux_sym_8294, aux_sym_410, aux_sym_987]

theorem sqrt_le_lem_52 {T e x : ℝ} {c₁ : ℕ} (hT : 100 ≤ T) (he0 : 0 ≤ e)
    (he : e ≤ (T ^ (4 * (c₁ + 5)))⁻¹) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ (4 * (c₁ + 5)))⁻¹) :
    (T ^ (c₁ + 1))⁻¹ + Real.sqrt T * (20 * e + 20 * aux_sym_2300 x T) ≤ (T ^ c₁)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  set a := T ^ c₁ with ha
  have aux_sym_4153 : 1 ≤ a := one_le_pow₀ aux_sym_9572
  have ha0 : 0 < a := by linarith
  set Y := a * T ^ 5 with hY
  have aux_sym_8951 : 1 ≤ T ^ 5 := one_le_pow₀ aux_sym_9572
  have h_step_40752 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le aux_sym_4153 aux_sym_8951
  have h_step_33655 : 0 < Y := by linarith
  have h_step_27748 : T ≤ Y := le_trans (le_self_pow₀ aux_sym_9572 (by norm_num)) (le_mul_of_one_le_left (by positivity) aux_sym_4153)
  have hTK : T ^ (4 * (c₁ + 5)) = Y ^ 4 := by rw [hY, ha]; ring
  rw [hTK] at he hx
  have h_step_38062 : 2 ≤ Y ^ 4 := le_trans (by norm_num) (le_trans hT (le_trans h_step_27748 (le_self_pow₀ h_step_40752 (by norm_num))))
  have hx12 : x ≤ 1 / 2 := hx.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h_step_38062)
  have h_step_24100 := sqrt_le_lem_85 hx0 hx12
  have hsx : Real.sqrt x ≤ (Y ^ 2)⁻¹ := by
    calc Real.sqrt x ≤ Real.sqrt ((Y ^ 4)⁻¹) := Real.sqrt_le_sqrt hx
      _ = (Y ^ 2)⁻¹ := by
        rw [Real.sqrt_inv, show Y ^ 4 = (Y ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h_step_14262 : x * T ≤ (Y ^ 2)⁻¹ := by
    have h1 : x * T ≤ (Y ^ 4)⁻¹ * Y := mul_le_mul hx h_step_27748 aux_sym_4786.le (by positivity)
    have h2 : (Y ^ 4)⁻¹ * Y ≤ (Y ^ 2)⁻¹ := by
      rw [show (Y ^ 4)⁻¹ * Y = ((Y ^ 2)⁻¹) * (Y / Y ^ 2) by field_simp; try ring]
      have : Y / Y ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have h0 : 0 ≤ (Y ^ 2)⁻¹ := by positivity
      nlinarith
    linarith
  have hf : aux_sym_2300 x T ≤ 3 * Y⁻¹ := by
    unfold aux_sym_2300
    have h5 : Real.binEntropy x + x * T ≤ (3 * Y⁻¹) ^ 2 := by
      have : (3 * Y⁻¹) ^ 2 = 9 * (Y ^ 2)⁻¹ := by field_simp; try ring
      have h_step_33477 : 0 ≤ (Y ^ 2)⁻¹ := by positivity
      rw [this]; linarith
    calc Real.sqrt (Real.binEntropy x + x * T) ≤ Real.sqrt ((3 * Y⁻¹) ^ 2) := Real.sqrt_le_sqrt h5
      _ = 3 * Y⁻¹ := Real.sqrt_sq (by positivity)
  have h_step_52113 : e ≤ Y⁻¹ := he.trans (inv_anti₀ h_step_33655 (le_self_pow₀ h_step_40752 (by norm_num)))
  have h_step_53037 : Real.sqrt T ≤ T := by rw [Real.sqrt_le_iff]; exact ⟨aux_sym_4786.le, by nlinarith⟩
  have aux_sym_7472 : 20 * e + 20 * aux_sym_2300 x T ≤ 80 * Y⁻¹ := by linarith
  have h_step_5343 : 0 ≤ 20 * e + 20 * aux_sym_2300 x T := by
    have : 0 ≤ aux_sym_2300 x T := Real.sqrt_nonneg _
    linarith
  have m1 : Real.sqrt T * (20 * e + 20 * aux_sym_2300 x T) ≤ T * (80 * Y⁻¹) :=
    mul_le_mul h_step_53037 aux_sym_7472 h_step_5343 aux_sym_4786.le
  have e1 : T * (80 * Y⁻¹) = 80 / (a * T ^ 4) := by rw [hY]; field_simp; try ring
  have e2 : (T ^ (c₁ + 1))⁻¹ = 1 / (a * T) := by rw [ha, pow_succ]; field_simp
  have aux_sym_7858 : (T ^ c₁)⁻¹ = 1 / a := by rw [ha, one_div]
  rw [e2, aux_sym_7858]
  have aux_sym_2708 : 100 * T ≤ T ^ 4 := by
    have : T ≤ T ^ 3 := le_self_pow₀ aux_sym_9572 (by norm_num)
    nlinarith
  have aux_sym_5336 : 80 / (a * T ^ 4) ≤ 1 / (a * T) * (4 / 5) := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have aux_sym_5555 : 1 / (a * T) ≤ 1 / a * (1 / 100) := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have aux_sym_3657 : 0 ≤ 1 / a := by positivity
  nlinarith

end aux_sym_10207.AuxNs204.LogSqrtNs9
