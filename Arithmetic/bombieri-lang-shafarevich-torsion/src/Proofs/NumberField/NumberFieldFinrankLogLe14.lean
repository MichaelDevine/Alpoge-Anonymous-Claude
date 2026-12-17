import Proofs.NumberField.NumberFieldPlaceMvpoly40

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058

private lemma aux_le_lem_5928 {q r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) ^ 2 + 6 * q + 2 * (r : ℝ) ^ 4 + 4 * r + 14 ≤ 27 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s : ℝ := (q : ℝ) + r with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ≤ s ^ 5 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
  have h2 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h4 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
  have aux_sym_5010 : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have h_step_45546 : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith

private lemma log_le_lem_602 {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have aux_sym_5417 : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤ ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (aux_le_lem_5928 (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have aux_sym_10106 : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith

theorem aux_lem_21981 (hC : numberFieldFinrankLogDef_63) (hL : AuxNs1995) : numberFieldMvpolyDef_11 := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH h_step_35954 R
  obtain ⟨hD, hμ, h_step_40942, hΛ, h_step_30974⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ numberFieldLogDef_15 F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h_step_14704 : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have h_step_14446 : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have h_step_13621 : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤ auxDef_10380 F * (2 + Real.log ((q : ℝ) + 1)) := by
    have aux_sym_1538 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have h_step_27884 : 1 + Real.log (finrank ℚ F) ≤ auxDef_10380 F := by
      unfold auxDef_10380
      linarith
    exact (h_step_30974 q).trans (mul_le_mul_of_nonneg_right h_step_27884 (by linarith))
  have hE := log_le_lem_602 hr hH hΛ h_step_40942 h_step_13621
  have ho : numberFieldFinrankLogDef_23 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + auxDef_10380 F) := rfl
  rw [← ho] at hE
  have h_step_46449 : 0 ≤ (q : ℝ) * numberFieldLogDef_15 F := mul_nonneg hq hℓ
  have h_step_32178 : 0 ≤ (r : ℝ) * numberFieldLogDef_15 F := mul_nonneg (by linarith) hℓ
  have h_step_31085 : 0 ≤ (r : ℝ) ^ 4 * numberFieldLogDef_15 F := mul_nonneg (by positivity) hℓ
  have h_step_960 : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq h_step_14704
  have h_step_6475 : 0 ≤ numberFieldFinrankLogDef_23 q r F H := by linarith
  have aux_sym_8602 : 0 ≤ h := h_step_6475.trans h_step_35954
  have h_step_19629 : 0 ≤ (q : ℝ) * h := mul_nonneg hq aux_sym_8602
  have h_step_49821 : 0 ≤ (q : ℝ) * numberFieldFinrankLogDef_23 q r F H := mul_nonneg hq h_step_6475
  have h_step_29070 : 0 ≤ (K : ℝ) * h := mul_nonneg hK aux_sym_8602
  have h_step_7753 : 0 ≤ (K : ℝ) * numberFieldFinrankLogDef_23 q r F H := mul_nonneg hK h_step_6475
  obtain ⟨h_step_37854, h_step_44914, -⟩ := hL F (aux_sym_8792 j G z) (aux_sym_8792 j G z) R.aux_sym_6685 R.aux_sym_6685
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, aux_sym_10106, h_step_21241, h_step_256, hu⟩ := R.sizes
  have hφ := R.fld_2701
  have h_step_44835 : aux_sym_2211 (z (.inl 2)) ≤ r * aux_sym_2211 (z (.inl 2)) :=
    le_mul_of_one_le_left (aux_le_lem_8466 _) (by linarith)
  have h_step_46259 : aux_sym_2211 (z (.inl 0)) ≤ h + numberFieldFinrankLogDef_23 q r F H := by linarith
  have h_step_52409 : (K : ℝ) * aux_sym_2211 (z (.inl 0)) ≤ K * (h + numberFieldFinrankLogDef_23 q r F H) := mul_le_mul_of_nonneg_left h_step_46259 hK
  have h_step_46708 : h - numberFieldFinrankLogDef_23 q r F H ≤ aux_sym_4393 (z (.inl 0)) := by linarith
  have h_step_21385 : (K : ℝ) * (h - numberFieldFinrankLogDef_23 q r F H) ≤ K * aux_sym_4393 (z (.inl 0)) := mul_le_mul_of_nonneg_left h_step_46708 hK
  have h_step_37872 : (r : ℝ) * aux_sym_2211 s₀ ≤ r * (2 * numberFieldLogDef_15 F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have aux_sym_3389 : aux_sym_2211 (z (.inl 0)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_8407 : aux_sym_2211 (z (.inl 1)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_6691 : aux_sym_2211 (z (.inl 2)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_5404 : aux_sym_2211 (z (.inl 3)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_3940 : aux_sym_2211 (z (.inl 7)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_9087 : aux_sym_2211 (z (.inl 4)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_7089 : aux_sym_2211 (z (.inl 5)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_4226 : aux_sym_2211 (z (.inl 6)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have h_step_40029 : aux_sym_2211 (z (.inl 8)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  have aux_sym_1136 : aux_sym_2211 (z (.inl 9)) ≤ (K + q + 1) * (h + numberFieldFinrankLogDef_23 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith, fun i => by linarith [R.coeff i]⟩,
    ⟨h_step_37854, by linarith⟩, ⟨h_step_46259, by linarith, h_step_46708⟩, ⟨by linarith, by linarith⟩, by linarith [R.aux_sym_5421], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029, aux_sym_1136]
  · linarith [hu i]

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
