import Proofs.WittSubspace.Data2Log42

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm

private lemma core_arithmetic_le_lem_3882 {q r : ℕ} (hr : 2 ≤ r) :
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
  have norm_le_lem_540 : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have h_step_hyp_51420 : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith

private lemma log_le_lem_1114 {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have diff_on_diff_exists_lem_8 : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤ ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3882 (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have core_arithmetic_eq_lem_23628 : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith

theorem core_arithmetic_eq_lem_16938 (hC : FinrankLogStruct8) (hL : CoreArithmeticNs1100) : MvpolyPolyStruct228 := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH h_le_hyp_10100 R
  obtain ⟨hD, hμ, h_le_hyp_11404, hΛ, h_eq_hyp_5380⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ logDef_42 F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h_le_hyp_4022 : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have h_finrank_le_hyp_46 : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have h_log_hyp_128 : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤ mvpolyPolyFinrankDef F * (2 + Real.log ((q : ℝ) + 1)) := by
    have core_arithmetic_eq_lem_3242 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have h_le_hyp_7794 : 1 + Real.log (finrank ℚ F) ≤ mvpolyPolyFinrankDef F := by
      unfold mvpolyPolyFinrankDef
      linarith
    exact (h_eq_hyp_5380 q).trans (mul_le_mul_of_nonneg_right h_le_hyp_7794 (by linarith))
  have hE := log_le_lem_1114 hr hH hΛ h_le_hyp_11404 h_log_hyp_128
  have ho : finrankLogDef_2 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + mvpolyPolyFinrankDef F) := rfl
  rw [← ho] at hE
  have h_le_hyp_12908 : 0 ≤ (q : ℝ) * logDef_42 F := mul_nonneg hq hℓ
  have h_le_hyp_9002 : 0 ≤ (r : ℝ) * logDef_42 F := mul_nonneg (by linarith) hℓ
  have h_le_hyp_8686 : 0 ≤ (r : ℝ) ^ 4 * logDef_42 F := mul_nonneg (by positivity) hℓ
  have h_ne_zero_hyp_30 : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq h_le_hyp_4022
  have h_le_hyp_1724 : 0 ≤ finrankLogDef_2 q r F H := by linarith
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := h_le_hyp_1724.trans h_le_hyp_10100
  have h_le_hyp_5456 : 0 ≤ (q : ℝ) * h := mul_nonneg hq infPlaceFinPlaceDiscrDef
  have h_step_hyp_56282 : 0 ≤ (q : ℝ) * finrankLogDef_2 q r F H := mul_nonneg hq h_le_hyp_1724
  have h_le_hyp_8098 : 0 ≤ (K : ℝ) * h := mul_nonneg hK infPlaceFinPlaceDiscrDef
  have h_step_hyp_8816 : 0 ≤ (K : ℝ) * finrankLogDef_2 q r F H := mul_nonneg hK h_le_hyp_1724
  obtain ⟨h_ne_zero_hyp_1368, h_le_hyp_12510, -⟩ := hL F (mvpolyPolyDef_1154 j G z) (mvpolyPolyDef_1154 j G z) R.schemes_curves_iff_lem_148 R.schemes_curves_iff_lem_148
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, core_arithmetic_eq_lem_23628, h_dvd_hyp_98, h_eq_hyp_32, hu⟩ := R.sizes
  have hφ := R.val_fld_6106
  have h_step_hyp_50636 : logHeightFinrankDef_2 (z (.inl 2)) ≤ r * logHeightFinrankDef_2 (z (.inl 2)) :=
    le_mul_of_one_le_left (log_height_ne_zero_lem_4 _) (by linarith)
  have h_lt_hyp_1910 : logHeightFinrankDef_2 (z (.inl 0)) ≤ h + finrankLogDef_2 q r F H := by linarith
  have h_le_hyp_14488 : (K : ℝ) * logHeightFinrankDef_2 (z (.inl 0)) ≤ K * (h + finrankLogDef_2 q r F H) := mul_le_mul_of_nonneg_left h_lt_hyp_1910 hK
  have h_step_hyp_52752 : h - finrankLogDef_2 q r F H ≤ logNorm (z (.inl 0)) := by linarith
  have h_ideal_norm_ideal_ne_zero_hyp_6 : (K : ℝ) * (h - finrankLogDef_2 q r F H) ≤ K * logNorm (z (.inl 0)) := mul_le_mul_of_nonneg_left h_step_hyp_52752 hK
  have h_le_hyp_10620 : (r : ℝ) * logHeightFinrankDef_2 s₀ ≤ r * (2 * logDef_42 F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have matrix_linear_eq_lem_4104 : logHeightFinrankDef_2 (z (.inl 0)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have mvpoly_poly_eq_lem_1986 : logHeightFinrankDef_2 (z (.inl 1)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have polynomial_rings_eq_lem_4406 : logHeightFinrankDef_2 (z (.inl 2)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have polynomial_rings_eq_lem_3516 : logHeightFinrankDef_2 (z (.inl 3)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have val_fld_2352 : logHeightFinrankDef_2 (z (.inl 7)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have polynomial_rings_exists_lem_690 : logHeightFinrankDef_2 (z (.inl 4)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have core_arithmetic_le_lem_4402 : logHeightFinrankDef_2 (z (.inl 5)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have val_fld_2500 : logHeightFinrankDef_2 (z (.inl 6)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have h_eq_hyp_6982 : logHeightFinrankDef_2 (z (.inl 8)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  have coreArithmeticDef_306 : logHeightFinrankDef_2 (z (.inl 9)) ≤ (K + q + 1) * (h + finrankLogDef_2 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith, fun i => by linarith [R.coeff i]⟩,
    ⟨h_ne_zero_hyp_1368, by linarith⟩, ⟨h_lt_hyp_1910, by linarith, h_step_hyp_52752⟩, ⟨by linarith, by linarith⟩, by linarith [R.wittSubspaceDef_534], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982, coreArithmeticDef_306]
  · linarith [hu i]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
