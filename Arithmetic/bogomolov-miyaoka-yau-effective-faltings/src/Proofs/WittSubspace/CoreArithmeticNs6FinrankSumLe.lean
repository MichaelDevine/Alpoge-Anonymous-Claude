import Proofs.PolynomialRings.CoreArithmeticNs6IdealFinitePrime

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6
open MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

namespace WittSubspaceNs1198

variable {F : Type} [Field F] [NumberField F]

variable {x : F} {θ : ℝ} {a b : 𝓞 F} {r : ℕ} {f : WittSubspaceNs76 r} {S : Finset (HeightOneSpectrum (𝓞 F))}
  {m y : HeightOneSpectrum (𝓞 F) → ℕ}

theorem finrank_sum_le_of_prime_spectrum_lem (hB : CoreArithmeticValuesNs x θ a b) {g : HeightOneSpectrum (𝓞 F) → ℕ}
    (hg : ∀ v ∈ S, g v ≤ 2 * nat_deg_exists_lem v (a * b * (a + b))) :
    ∑ v ∈ S, (g v : ℝ) * mass_2 v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have h_sum_hyp_258 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ mass_2 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have habc := ideal_norm_ideal_le_of_fin_place_lem_44 h0
  have val_fld_1682 := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.core_arithmetic_eq_lem_19088 F (a * b) (a + b)).1
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.core_arithmetic_eq_lem_19088 F a b).1
  obtain ⟨la, lb, lc, -⟩ := hB.le
  calc ∑ v ∈ S, (g v : ℝ) * mass_2 v ≤ ∑ v ∈ S, 2 * ((nat_deg_exists_lem v (a * b * (a + b)) : ℝ) * mass_2 v) := by
        refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_
        have h7 : (g v : ℝ) ≤ 2 * (nat_deg_exists_lem v (a * b * (a + b)) : ℝ) := by exact_mod_cast hg v core_arithmetic_eq_lem_15176
        nlinarith [h_sum_hyp_258 v]
    _ = 2 * ∑ v ∈ S, (nat_deg_exists_lem v (a * b * (a + b)) : ℝ) * mass_2 v := by rw [Finset.mul_sum]
    _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
        have := ideal_norm_ideal_le_of_prime_spectrum_lem_34 h0 S
        nlinarith

theorem matrix_linear_exists_lem_444 (hP : WittSubspaceNs124) (hB : CoreArithmeticValuesNs x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ nat_deg_exists_lem v (![a, b, a + b] f.matrixDef_10) = nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) + m v ∧
      MatrixLinearNs364 f (m v) (idealPrimeSpectrumDef v) (y v)) :
    ∃ π : 𝓞 F, π ≠ 0 ∧ logHeightFinrankDef_2 π ≤ 7 * θ ∧ (∀ v ∈ S, nat_deg_exists_lem v π = y v) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ idealDef_192 F → π ∈ v.asIdeal ^ j := by
  have hθ := polynomial_rings_le_lem_10 hB
  obtain ⟨-, h0⟩ := hB.eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_le_hyp_10736 := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086 F).1
  choose ϖ h_ne_zero_hyp_1776 hϖ using fun v : HeightOneSpectrum (𝓞 F) => val_eq_lem_114 v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : idealDef_192 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have h_sum_hyp_258 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ mass_2 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have h_exp_le_hyp_28 : 0 ≤ Real.log (Ideal.absNorm (idealDef_192 F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * mass_2 v + Real.log (Ideal.absNorm (idealDef_192 F)) = W :=
    ⟨_, rfl⟩
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (h_sum_hyp_258 v)) h_exp_le_hyp_28
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨z, h_step_hyp_21172, h_step_hyp_3496, h_step_hyp_14474, h_step_hyp_7002⟩ := hP F S (fun v => ϖ v ^ y v) (fun v => y v + 1) (idealDef_192 F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  refine ⟨z, h_step_hyp_21172, ?_, fun v core_arithmetic_eq_lem_15176 => ?_, h_step_hyp_14474⟩
  ·
    have hcR := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086 F).2.1
    have h_lt_hyp_468 : 0 ≤ W / finrank ℚ F := div_nonneg h_prod_ne_zero_hyp_6 hd.le
    have h_step_hyp_35344 : ∀ w : InfinitePlace F, w (z : F) ≤ 3 * finrankExpDef_4 F * Real.exp (W / finrank ℚ F) := fun w => by
      simpa [map_one] using h_step_hyp_7002 w
    have h1 := log_le_of_inf_place_lem_30 (by nlinarith [Real.one_le_exp h_lt_hyp_468]) h_step_hyp_35344
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp] at h1
    have hsum : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * mass_2 v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
      have habc := ideal_norm_ideal_le_of_fin_place_lem_44 h0
      have val_fld_1682 := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.core_arithmetic_eq_lem_19088 F (a * b) (a + b)).1
      have polynomial_rings_mem_of_mvpoly_poly_lem_170 := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.core_arithmetic_eq_lem_19088 F a b).1
      obtain ⟨la, lb, lc, -⟩ := hB.le
      calc ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * mass_2 v ≤ ∑ v ∈ S, 2 * ((nat_deg_exists_lem v (a * b * (a + b)) : ℝ) * mass_2 v) := by
            refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_
            obtain ⟨hmem, hm, -, -, h_step_hyp_56996, -⟩ := hS v core_arithmetic_eq_lem_15176
            obtain ⟨-, -, -, -, matrix_eq_lem_1888⟩ := prime_spectrum_le_lem_4 hB f.matrixDef_10
            have h3 := polynomial_rings_le_of_prime_spectrum_lem hB v
            have h4 : 1 ≤ nat_deg_exists_lem v (a * b * (a + b)) := (poly_ideal_iff_lem v h0 1).1 (by rwa [pow_one])
            have h5 := matrix_eq_lem_1888 v
            have core_arithmetic_eq_lem_23628 : y v + 1 ≤ 2 * nat_deg_exists_lem v (a * b * (a + b)) := by
              rcases le_max_iff.1 h_step_hyp_56996 with h | h <;> omega
            have h7 : ((y v + 1 : ℕ) : ℝ) ≤ 2 * (nat_deg_exists_lem v (a * b * (a + b)) : ℝ) := by exact_mod_cast core_arithmetic_eq_lem_23628
            nlinarith [h_sum_hyp_258 v]
        _ = 2 * ∑ v ∈ S, (nat_deg_exists_lem v (a * b * (a + b)) : ℝ) * mass_2 v := by rw [Finset.mul_sum]
        _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
            have := ideal_norm_ideal_le_of_prime_spectrum_lem_34 h0 S
            nlinarith
    have diff_on_diff_exists_lem_8 := ideal_norm_ideal_finrank_le_lem_16 (F := F)
    have h_le_hyp_9018 : W / finrank ℚ F ≤ 6 * θ + 2 * discrFinrankLogDef_4 F := by
      rw [div_le_iff₀ hd, ← hW]
      nlinarith
    have h_log_hyp_26 : Real.log (finrankExpDef_4 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by
      unfold finrankExpDef_4
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
        Real.log_pow]
      push_cast
      ring
    have h_log_le_hyp_836 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have core_arithmetic_eq_lem_23628 : Real.log 3 + Real.log 2 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have matrix_eq_lem_1888 := hB.le.2.2.2
    unfold idealFinrankLogDef_2 at matrix_eq_lem_1888
    push_cast at matrix_eq_lem_1888
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  ·
    have hc : ϖ v ^ y v ≠ 0 := pow_ne_zero _ (h_ne_zero_hyp_1776 v)
    have ho : nat_deg_exists_lem v (ϖ v ^ y v) = y v := by rw [artin_galois_eq_lem_18 v (h_ne_zero_hyp_1776 v), hϖ v, mul_one]
    have := witt_subspace_eq_of_prime_spectrum_ideal_lem_6 v hc (by rw [ho]; exact h_step_hyp_3496 v core_arithmetic_eq_lem_15176)
    rw [this.2, ho]

theorem log_sum_ne_zero_lem (hP : WittSubspaceNs124) (hB : CoreArithmeticValuesNs x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ nat_deg_exists_lem v (![a, b, a + b] f.matrixDef_10) = nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) + m v ∧
      MatrixLinearNs364 f (m v) (idealPrimeSpectrumDef v) (y v)) (hs : f.shift = true) :
    ∃ A : 𝓞 F, ![a, b, a + b] f.matrixDef_10 - A * ![b, a, a] f.matrixDef_10 ≠ 0 ∧
      logHeightFinrankDef_2 (![a, b, a + b] f.matrixDef_10 - A * ![b, a, a] f.matrixDef_10) ≤ 8 * θ ∧ logHeightFinrankDef_2 A ≤ 7 * θ ∧
      (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ idealDef_192 F → A ∈ v.asIdeal ^ j) ∧
      ∀ v ∈ S, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ idealPrimeSpectrumDef v ∧ 0 < N ∧
          A - z ^ N ∈ v.asIdeal ^ (idealPrimeSpectrumDef v + 1)) ∧
        nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) + 1 ≤ nat_deg_exists_lem v (![a, b, a + b] f.matrixDef_10 - A * ![b, a, a] f.matrixDef_10) ∧
        nat_deg_exists_lem v (![a, b, a + b] f.matrixDef_10 - A * ![b, a, a] f.matrixDef_10) ≤ nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) + idealPrimeSpectrumDef v + 1 := by
  have hθ := polynomial_rings_le_lem_10 hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨h_ne_zero_hyp_608, h_ne_zero_hyp_656, h_le_hyp_7220, h_step_hyp_29242, -⟩ := prime_spectrum_le_lem_4 hB f.matrixDef_10
  rcases S.eq_empty_or_nonempty with hS0 | ⟨v0, abs_sum_le_lem_246⟩
  · subst hS0
    refine ⟨0, by rwa [zero_mul, sub_zero], by rw [zero_mul, sub_zero]; linarith, by rw [log_height_eq_zero_lem_14]; linarith,
      fun v _ j _ => Submodule.zero_mem _, fun v core_arithmetic_eq_lem_15176 => by simp at core_arithmetic_eq_lem_15176⟩
  have hloc : ∀ v ∈ S, nat_deg_exists_lem v (![a, b, a + b] f.matrixDef_10) = nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) := fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨-, hm, -, -, -, h_coeff_eq_hyp_48⟩ := hS v core_arithmetic_eq_lem_15176
    simp only [hs, if_true] at h_coeff_eq_hyp_48
    rw [hm, h_coeff_eq_hyp_48.1, add_zero]
  have hex : ∀ v ∈ S, ∃ c : 𝓞 F, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ idealPrimeSpectrumDef v ∧ 0 < N ∧
      c - z ^ N ∈ v.asIdeal ^ (idealPrimeSpectrumDef v + 1)) ∧ ![a, b, a + b] f.matrixDef_10 - c * ![b, a, a] f.matrixDef_10 ≠ 0 ∧
      nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) + 1 ≤ nat_deg_exists_lem v (![a, b, a + b] f.matrixDef_10 - c * ![b, a, a] f.matrixDef_10) ∧
      nat_deg_exists_lem v (![a, b, a + b] f.matrixDef_10 - c * ![b, a, a] f.matrixDef_10) ≤ nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) + idealPrimeSpectrumDef v + 1 :=
    fun v core_arithmetic_eq_lem_15176 => ideal_exists_of_prime_spectrum_lem_2 v (idealPrimeSpectrumDef v) h_ne_zero_hyp_608 h_ne_zero_hyp_656 (hloc v core_arithmetic_eq_lem_15176)
  choose! c h_step_hyp_9130 h_ne_zero_hyp_144 hc1 norm_le_lem_26 using hex
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_le_hyp_10736 := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086 F).1
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : idealDef_192 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have h_sum_hyp_258 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ mass_2 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have h_exp_le_hyp_28 : 0 ≤ Real.log (Ideal.absNorm (idealDef_192 F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((idealPrimeSpectrumDef v + 2 : ℕ) : ℝ) * mass_2 v +
      Real.log (Ideal.absNorm (idealDef_192 F)) = W := ⟨_, rfl⟩
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (h_sum_hyp_258 v)) h_exp_le_hyp_28
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨A, -, h_step_hyp_146, h_step_hyp_21264, h_step_hyp_19580⟩ := hP F S c (fun v => idealPrimeSpectrumDef v + 2) (idealDef_192 F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  have h_step_hyp_30152 : ∀ v ∈ S, ![a, b, a + b] f.matrixDef_10 - A * ![b, a, a] f.matrixDef_10 ≠ 0 ∧
      nat_deg_exists_lem v (![a, b, a + b] f.matrixDef_10 - A * ![b, a, a] f.matrixDef_10) =
        nat_deg_exists_lem v (![a, b, a + b] f.matrixDef_10 - c v * ![b, a, a] f.matrixDef_10) := fun v core_arithmetic_eq_lem_15176 => by
    refine witt_subspace_eq_of_prime_spectrum_ideal_lem_6 v (h_ne_zero_hyp_144 v core_arithmetic_eq_lem_15176) ?_
    have h1 : -((A - c v) * ![b, a, a] f.matrixDef_10) ∈ v.asIdeal ^ (idealPrimeSpectrumDef v + 2 + nat_deg_exists_lem v (![b, a, a] f.matrixDef_10)) := by
      rw [Ideal.neg_mem_iff, pow_add]
      exact Ideal.mul_mem_mul (h_step_hyp_146 v core_arithmetic_eq_lem_15176) ((poly_ideal_iff_lem v h_ne_zero_hyp_656 _).2 le_rfl)
    rw [show ![a, b, a + b] f.matrixDef_10 - A * ![b, a, a] f.matrixDef_10 - (![a, b, a + b] f.matrixDef_10 - c v * ![b, a, a] f.matrixDef_10) =
      -((A - c v) * ![b, a, a] f.matrixDef_10) by ring]
    exact Ideal.pow_le_pow_right (by have := norm_le_lem_26 v core_arithmetic_eq_lem_15176; omega) h1
  have hcR := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086 F).2.1
  have h_lt_hyp_468 : 0 ≤ W / finrank ℚ F := div_nonneg h_prod_ne_zero_hyp_6 hd.le
  have h_step_hyp_35344 : ∀ w : InfinitePlace F, w (A : F) ≤ 3 * finrankExpDef_4 F * Real.exp (W / finrank ℚ F) := fun w => by
    simpa [map_one] using h_step_hyp_19580 w
  have h1 := log_le_of_inf_place_lem_30 (by nlinarith [Real.one_le_exp h_lt_hyp_468]) h_step_hyp_35344
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp] at h1
  have hsum := finrank_sum_le_of_prime_spectrum_lem (S := S) hB (g := fun v => idealPrimeSpectrumDef v + 2) fun v core_arithmetic_eq_lem_15176 => by
    have h3 := polynomial_rings_le_of_prime_spectrum_lem hB v
    have h4 : 1 ≤ nat_deg_exists_lem v (a * b * (a + b)) := (poly_ideal_iff_lem v h0 1).1 (by rw [pow_one]; exact (hS v core_arithmetic_eq_lem_15176).1)
    omega
  beta_reduce at hsum
  have diff_on_diff_exists_lem_8 := ideal_norm_ideal_finrank_le_lem_16 (F := F)
  have h_le_hyp_9018 : W / finrank ℚ F ≤ 6 * θ + 2 * discrFinrankLogDef_4 F := by
    rw [div_le_iff₀ hd, ← hW]
    nlinarith
  have h_log_hyp_26 : Real.log (finrankExpDef_4 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by
    unfold finrankExpDef_4
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Real.log_pow]
    push_cast
    ring
  have h_log_le_hyp_836 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have core_arithmetic_eq_lem_23628 : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have matrix_eq_lem_1888 := hB.le.2.2.2
  unfold idealFinrankLogDef_2 at matrix_eq_lem_1888
  push_cast at matrix_eq_lem_1888
  have h_le_hyp_15290 : logHeightFinrankDef_2 A ≤ 6 * θ + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * discrFinrankLogDef_4 F) := by
    linarith
  have h_step_hyp_47216 : Real.log 2 + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * discrFinrankLogDef_4 F) ≤ θ := by
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_log_le_hyp_540 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨A, (h_step_hyp_30152 v0 abs_sum_le_lem_246).1, ?_, by linarith, h_step_hyp_21264, fun v core_arithmetic_eq_lem_15176 => ⟨?_, ?_, ?_⟩⟩
  · have h7 := log_le_lem_426 (![a, b, a + b] f.matrixDef_10) (A * ![b, a, a] f.matrixDef_10)
    have h_dvd_hyp_98 := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.core_arithmetic_eq_lem_19088 F A (![b, a, a] f.matrixDef_10)).1
    have h_eq_hyp_32 := max_le_iff.2 (⟨by linarith, by linarith⟩ : logHeightFinrankDef_2 (![a, b, a + b] f.matrixDef_10) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * discrFinrankLogDef_4 F) ∧
      logHeightFinrankDef_2 (A * ![b, a, a] f.matrixDef_10) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * discrFinrankLogDef_4 F))
    linarith
  · obtain ⟨z, N, hN, val_fld_4070, hz⟩ := h_step_hyp_9130 v core_arithmetic_eq_lem_15176
    refine ⟨z, N, hN, val_fld_4070, ?_⟩
    rw [show A - z ^ N = (A - c v) + (c v - z ^ N) by ring]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) (h_step_hyp_146 v core_arithmetic_eq_lem_15176)) hz
  · rw [(h_step_hyp_30152 v core_arithmetic_eq_lem_15176).2]
    exact hc1 v core_arithmetic_eq_lem_15176
  · rw [(h_step_hyp_30152 v core_arithmetic_eq_lem_15176).2]
    exact norm_le_lem_26 v core_arithmetic_eq_lem_15176


theorem witt_subspace_ne_zero_of_ideal_lem (hP : WittSubspaceNs124) (hB : CoreArithmeticValuesNs x θ a b) (hS1 : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal)
    {π L : 𝓞 F} (hπ : π ≠ 0) (h_le_hyp_4022 : L ≠ 0)
    (h_le_hyp_9456 : logHeightFinrankDef_2 π ≤ 7 * θ) (polynomialRingsDef_94 : logHeightFinrankDef_2 L ≤ 8 * θ)
    (h_step_hyp_30152 : ∀ v ∈ S, nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) + f.k * nat_deg_exists_lem v π ≤ nat_deg_exists_lem v L) :
    ∃ n E : 𝓞 F, n ≠ 0 ∧ E ≠ 0 ∧ n * L = π ^ f.k * (E * ![b, a, a] f.matrixDef_10) ∧
      logHeightFinrankDef_2 n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ logHeightFinrankDef_2 E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧
      (∀ v ∈ S, nat_deg_exists_lem v n = idealPrimeSpectrumDef v + 1) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ idealDef_192 F → n ∈ v.asIdeal ^ j ∧ E ∈ v.asIdeal ^ j := by
  have hθ := polynomial_rings_le_lem_10 hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨-, h_ne_zero_hyp_656, -, h_step_hyp_29242, -⟩ := prime_spectrum_le_lem_4 hB f.matrixDef_10
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_le_hyp_10736 := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086 F).1
  obtain ⟨Q, h_step_hyp_55996⟩ : ∃ Q, π ^ f.k * ![b, a, a] f.matrixDef_10 = Q := ⟨_, rfl⟩
  have h_ne_zero_hyp_604 : Q ≠ 0 := h_step_hyp_55996 ▸ mul_ne_zero (pow_ne_zero _ hπ) h_ne_zero_hyp_656
  have h_le_hyp_7830 : logHeightFinrankDef_2 Q ≤ (7 * f.k + 1) * θ := by
    have h1 := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.core_arithmetic_eq_lem_19088 F (π ^ f.k) (![b, a, a] f.matrixDef_10)).1
    have h2 := abs_le_lem_486 π f.k
    have h3 : (f.k : ℝ) * logHeightFinrankDef_2 π ≤ f.k * (7 * θ) := mul_le_mul_of_nonneg_left h_le_hyp_9456 (by positivity)
    rw [← h_step_hyp_55996]
    nlinarith
  choose ϖ h_ne_zero_hyp_1776 hϖ using fun v : HeightOneSpectrum (𝓞 F) => val_eq_lem_114 v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have h_le_hyp_1704 : idealDef_192 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have hQs : Ideal.span {Q} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI : Ideal.span {Q} * idealDef_192 F ≠ ⊥ := mul_ne_zero hQs h_le_hyp_1704
  have h_sum_hyp_258 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ mass_2 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((idealPrimeSpectrumDef v + 2 : ℕ) : ℝ) * mass_2 v +
      Real.log (Ideal.absNorm (Ideal.span {Q} * idealDef_192 F)) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (w ((L : F) / Q)) = W := ⟨_, rfl⟩
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨n, core_arithmetic_le_lem_1142, hnS, h_step_hyp_47692, h_step_hyp_29862⟩ := hP F S (fun v => ϖ v ^ (idealPrimeSpectrumDef v + 1)) (fun v => idealPrimeSpectrumDef v + 2)
    (Ideal.span {Q} * idealDef_192 F) ((L : F) / Q) (W / finrank ℚ F) hI (by rw [hν, ← hW])
  have hon : ∀ v ∈ S, nat_deg_exists_lem v n = idealPrimeSpectrumDef v + 1 := fun v core_arithmetic_eq_lem_15176 => by
    have hc : ϖ v ^ (idealPrimeSpectrumDef v + 1) ≠ 0 := pow_ne_zero _ (h_ne_zero_hyp_1776 v)
    have ho : nat_deg_exists_lem v (ϖ v ^ (idealPrimeSpectrumDef v + 1)) = idealPrimeSpectrumDef v + 1 := by rw [artin_galois_eq_lem_18 v (h_ne_zero_hyp_1776 v), hϖ v, mul_one]
    have := witt_subspace_eq_of_prime_spectrum_ideal_lem_6 v hc (by rw [ho]; exact hnS v core_arithmetic_eq_lem_15176)
    rw [this.2, ho]
  have h_step_hyp_47014 : ∀ v, nat_deg_exists_lem v Q = f.k * nat_deg_exists_lem v π + nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) := fun v => by
    rw [← h_step_hyp_55996, artin_galois_ne_zero_lem_4 v (pow_ne_zero _ hπ) h_ne_zero_hyp_656, artin_galois_eq_lem_18 v hπ]
  have h_le_hyp_4534 : ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ idealDef_192 F → n ∈ v.asIdeal ^ (nat_deg_exists_lem v Q + j) := fun v core_arithmetic_eq_lem_15176 j hj =>
    h_step_hyp_47692 v core_arithmetic_eq_lem_15176 _ (by rw [pow_add]; exact mul_dvd_mul (pow_multiplicity_dvd _ _) hj)
  have log_height_le_lem_26 : Q ∣ n * L := ideal_ne_lem_18 h_ne_zero_hyp_604 (mul_ne_zero core_arithmetic_le_lem_1142 h_le_hyp_4022) fun v => by
    rw [artin_galois_ne_zero_lem_4 v core_arithmetic_le_lem_1142 h_le_hyp_4022]
    by_cases core_arithmetic_eq_lem_15176 : v ∈ S
    · rw [h_step_hyp_47014 v, hon v core_arithmetic_eq_lem_15176]
      have := h_step_hyp_30152 v core_arithmetic_eq_lem_15176
      omega
    · have := (poly_ideal_iff_lem v core_arithmetic_le_lem_1142 _).1 (h_le_hyp_4534 v core_arithmetic_eq_lem_15176 0 (by simp))
      omega
  obtain ⟨E, hE⟩ := log_height_le_lem_26
  have h_step_hyp_4904 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero core_arithmetic_le_lem_1142 h_le_hyp_4022 hE
  have hEF : ((E : 𝓞 F) : F) = (n : F) * ((L : F) / Q) := by
    have hQF : ((Q : 𝓞 F) : F) ≠ 0 := by exact_mod_cast h_ne_zero_hyp_604
    have := congrArg (fun t : 𝓞 F => (t : F)) hE
    simp only [map_mul] at this
    rw [mul_div_assoc', eq_div_iff hQF]
    linear_combination -this
  have hcR := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086 F).2.1
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := by
    rw [← hW]
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (h_sum_hyp_258 v))
      (Real.log_nonneg ?_)) (Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (Real.posLog_nonneg))
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI)
  have h_le_hyp_9018 : W / finrank ℚ F ≤ (7 * f.k + 15) * θ + 2 * discrFinrankLogDef_4 F := by
    have h1 := finrank_sum_le_of_prime_spectrum_lem (S := S) hB (g := fun v => idealPrimeSpectrumDef v + 2) fun v core_arithmetic_eq_lem_15176 => by
      have h3 := polynomial_rings_le_of_prime_spectrum_lem hB v
      have h4 : 1 ≤ nat_deg_exists_lem v (a * b * (a + b)) := (poly_ideal_iff_lem v h0 1).1 (by rw [pow_one]; exact hS1 v core_arithmetic_eq_lem_15176)
      omega
    beta_reduce at h1
    have h2 := inf_place_ideal_norm_le_of_sum_lem (L := L) h_ne_zero_hyp_604
    have h3 := ideal_norm_ideal_finrank_le_lem_16 (F := F)
    have h_ne_zero_hyp_118 : 0 < Ideal.absNorm (Ideal.span {Q}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have h_ne_zero_hyp_354 : 0 < Ideal.absNorm (idealDef_192 F) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have h5 : (finrank ℚ F : ℝ) * (logHeightFinrankDef_2 L + logHeightFinrankDef_2 Q) ≤ finrank ℚ F * ((7 * f.k + 9) * θ) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    rw [div_le_iff₀ hd, ← hW, map_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  have h_lt_hyp_468 : 0 ≤ W / finrank ℚ F := div_nonneg h_prod_ne_zero_hyp_6 hd.le
  have log_height_finrank_log_le_lem_8 : ∀ w : InfinitePlace F, w (n : F) ≤ 3 * finrankExpDef_4 F * Real.exp (W / finrank ℚ F) ∧
      w (E : F) ≤ 3 * finrankExpDef_4 F * Real.exp (W / finrank ℚ F) := fun w => by
    have h := h_step_hyp_29862 w
    have hw0 : 0 ≤ w (n : F) := apply_nonneg w _
    have hm1 := le_max_left 1 (w ((L : F) / Q))
    have matrix_linear_eq_zero_lem_508 := le_max_right 1 (w ((L : F) / Q))
    constructor
    · nlinarith
    · rw [hEF, map_mul]
      nlinarith
  have hcR := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086 F).2.1
  have h_log_hyp_26 : Real.log (finrankExpDef_4 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by
    unfold finrankExpDef_4
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Real.log_pow]
    push_cast
    ring
  have h_log_le_hyp_836 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have core_arithmetic_eq_lem_23628 : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have matrix_eq_lem_1888 := hB.le.2.2.2
  unfold idealFinrankLogDef_2 at matrix_eq_lem_1888
  push_cast at matrix_eq_lem_1888
  have h_le_hyp_10016 : 0 ≤ (f.k : ℝ) * θ := by positivity
  have hB1 : 1 ≤ 3 * finrankExpDef_4 F * Real.exp (W / finrank ℚ F) := by nlinarith [Real.one_le_exp h_lt_hyp_468]
  have h_log_le_hyp_354 : Real.log (3 * finrankExpDef_4 F * Real.exp (W / finrank ℚ F)) =
      Real.log 3 + Real.log (finrankExpDef_4 F) + W / finrank ℚ F := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp]
  have hsn := log_le_of_inf_place_lem_30 hB1 fun w => (log_height_finrank_log_le_lem_8 w).1
  have h_le_hyp_566 := log_le_of_inf_place_lem_30 hB1 fun w => (log_height_finrank_log_le_lem_8 w).2
  rw [h_log_le_hyp_354] at hsn h_le_hyp_566
  refine ⟨n, E, core_arithmetic_le_lem_1142, h_step_hyp_4904, by rw [hE, ← h_step_hyp_55996]; ring, ?_, ?_, hon, fun v core_arithmetic_eq_lem_15176 j hj => ⟨?_, ?_⟩⟩
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · exact Ideal.pow_le_pow_right (Nat.le_add_left _ _) (h_le_hyp_4534 v core_arithmetic_eq_lem_15176 j hj)
  · have h1 := (poly_ideal_iff_lem v core_arithmetic_le_lem_1142 _).1 (h_le_hyp_4534 v core_arithmetic_eq_lem_15176 j hj)
    have h2 := congrArg (nat_deg_exists_lem v) hE
    rw [artin_galois_ne_zero_lem_4 v core_arithmetic_le_lem_1142 h_le_hyp_4022, artin_galois_ne_zero_lem_4 v h_ne_zero_hyp_604 h_step_hyp_4904] at h2
    exact (poly_ideal_iff_lem v h_step_hyp_4904 _).2 (by omega)


theorem witt_subspace_ne_zero_of_prime_spectrum_ideal_lem (hR : AbelianHeightsStruct108) (hT : SchemesCurvesNs710) (hL : AbelianHeightsNs228) (hP : WittSubspaceNs124) {x : F} {θ : ℝ}
    {a b : 𝓞 F} {r : ℕ} {f : WittSubspaceNs76 r} {S : Finset (HeightOneSpectrum (𝓞 F))} {m y : HeightOneSpectrum (𝓞 F) → ℕ}
    (hB : CoreArithmeticValuesNs x θ a b) (hf : f.isLeft)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ nat_deg_exists_lem v (![a, b, a + b] f.matrixDef_10) = nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) + m v ∧
      MatrixLinearNs364 f (m v) (idealPrimeSpectrumDef v) (y v)) :
    ∃ π A n E L : 𝓞 F, π ≠ 0 ∧ n ≠ 0 ∧ E ≠ 0 ∧ L ≠ 0 ∧
      L = (if f.shift then ![a, b, a + b] f.matrixDef_10 - A * ![b, a, a] f.matrixDef_10 else ![a, b, a + b] f.matrixDef_10) ∧
      (f.shift = false → A = 0) ∧ n * L = π ^ f.k * (E * ![b, a, a] f.matrixDef_10) ∧
      logHeightFinrankDef_2 π ≤ 7 * θ ∧ logHeightFinrankDef_2 E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧ logHeightFinrankDef_2 n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ logHeightFinrankDef_2 A ≤ 7 * θ ∧
      logHeightFinrankDef_2 L ≤ ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧
      SumStruct134 2 (π ^ f.e) ∧ SumStruct134 2 E ∧ SumStruct134 2 n ∧ SumStruct134 2 A ∧
      ∀ v ∈ S, nat_deg_exists_lem v π = y v ∧ nat_deg_exists_lem v n = idealPrimeSpectrumDef v + 1 ∧
        (f.shift = true → nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) + 1 ≤ nat_deg_exists_lem v L ∧
          nat_deg_exists_lem v L ≤ nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) + idealPrimeSpectrumDef v + 1) := by
  have hθ := polynomial_rings_le_lem_10 hB
  obtain ⟨h_ne_zero_hyp_608, h_ne_zero_hyp_656, h_le_hyp_7220, h_step_hyp_29242, -⟩ := prime_spectrum_le_lem_4 hB f.matrixDef_10
  obtain ⟨π, hπ, h_le_hyp_9456, h_step_hyp_17928, h_step_hyp_27554⟩ := matrix_linear_exists_lem_444 hP hB hS
  obtain ⟨A, h_ne_zero_hyp_1368, h_step_hyp_28892, polynomialRingsDef_94, coreArithmeticDef_2880, coreArithmeticDef_1330, h_step_hyp_62280⟩ : ∃ A : 𝓞 F, (f.shift = false → A = 0) ∧
      (if f.shift then ![a, b, a + b] f.matrixDef_10 - A * ![b, a, a] f.matrixDef_10 else ![a, b, a + b] f.matrixDef_10) ≠ 0 ∧
      logHeightFinrankDef_2 (if f.shift then ![a, b, a + b] f.matrixDef_10 - A * ![b, a, a] f.matrixDef_10 else ![a, b, a + b] f.matrixDef_10) ≤
        ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧ logHeightFinrankDef_2 A ≤ 7 * θ ∧ SumStruct134 2 A ∧
      ∀ v ∈ S, f.shift = true → nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) + 1 ≤
          nat_deg_exists_lem v (if f.shift then ![a, b, a + b] f.matrixDef_10 - A * ![b, a, a] f.matrixDef_10 else ![a, b, a + b] f.matrixDef_10) ∧
        nat_deg_exists_lem v (if f.shift then ![a, b, a + b] f.matrixDef_10 - A * ![b, a, a] f.matrixDef_10 else ![a, b, a + b] f.matrixDef_10) ≤
          nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) + idealPrimeSpectrumDef v + 1 := by
    cases hs : f.shift
    · refine ⟨0, fun _ => rfl, by simpa using h_ne_zero_hyp_608, by simpa using h_le_hyp_7220, by rw [log_height_eq_zero_lem_14]; linarith,
        by simpa using (hR (𝓞 F) 2).1 0, fun _ _ h => absurd h (by simp)⟩
    · obtain ⟨A, h1, h2, h3, h4, h5⟩ := log_sum_ne_zero_lem hP hB hS hs
      refine ⟨A, fun h => absurd h (by simp), by simpa using h1, by simpa using h2, h3, ?_,
        fun v core_arithmetic_eq_lem_15176 _ => by simpa using (h5 v core_arithmetic_eq_lem_15176).2⟩
      refine polynomial_rings_prop_of_prime_spectrum_ideal_lem hT hL A fun v e hd _ => ?_
      by_cases core_arithmetic_eq_lem_15176 : v ∈ S
      · obtain ⟨z, N, hN, val_fld_4070, hz⟩ := (h5 v core_arithmetic_eq_lem_15176).1
        have he := polynomial_rings_le_of_prime_spectrum_ideal_lem v e hd
        exact ⟨z, N, Ideal.pow_le_pow_right (by omega) hN, val_fld_4070, Ideal.pow_le_pow_right he hz⟩
      · obtain ⟨N, hN, val_fld_4070⟩ := ideal_lt_of_prime_spectrum_lem_4 v (e - 1)
        exact ⟨0, N, hN, val_fld_4070, by rw [zero_pow val_fld_4070.ne', sub_zero]; exact h4 v core_arithmetic_eq_lem_15176 e hd⟩
  have h_step_hyp_45976 : ∀ v ∈ S, nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) + f.k * nat_deg_exists_lem v π ≤
      nat_deg_exists_lem v (if f.shift then ![a, b, a + b] f.matrixDef_10 - A * ![b, a, a] f.matrixDef_10 else ![a, b, a + b] f.matrixDef_10) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨-, hm, -, -, -, h_coeff_eq_hyp_48⟩ := hS v core_arithmetic_eq_lem_15176
    rw [h_step_hyp_17928 v core_arithmetic_eq_lem_15176]
    cases hs : f.shift
    · simp only [hs, Bool.false_eq_true, if_false] at h_coeff_eq_hyp_48 ⊢
      rw [hm]
      generalize f.k * y v = Q at h_coeff_eq_hyp_48 ⊢
      omega
    · simp only [hs, if_true] at h_coeff_eq_hyp_48
      obtain ⟨-, -, hk, hy⟩ := h_coeff_eq_hyp_48
      rw [hk, hy]
      have := (h_step_hyp_62280 v core_arithmetic_eq_lem_15176 hs).1
      simp only [hs, if_true] at this ⊢
      omega
  have h_dvd_hyp_98 : ((if f.shift then 8 else 1 : ℕ) : ℝ) ≤ 8 := by split_ifs <;> norm_num
  obtain ⟨n, E, hn, hE, hrel, linear_recurrence_exists_of_matrix_lem_4, artinGaloisDef_678, on, h_step_hyp_50338⟩ :=
    witt_subspace_ne_zero_of_ideal_lem hP hB (fun v core_arithmetic_eq_lem_15176 => (hS v core_arithmetic_eq_lem_15176).1) hπ h_step_hyp_28892 h_le_hyp_9456 (le_trans polynomialRingsDef_94 (mul_le_mul_of_nonneg_right h_dvd_hyp_98 hθ)) h_step_hyp_45976
  have he1 := prime_spectrum_ideal_abs_le_lem f
  refine ⟨π, A, n, E, _, hπ, hn, hE, h_step_hyp_28892, rfl, h_ne_zero_hyp_1368, hrel, h_le_hyp_9456, artinGaloisDef_678, linear_recurrence_exists_of_matrix_lem_4, coreArithmeticDef_2880, polynomialRingsDef_94, ?_, ?_, ?_, coreArithmeticDef_1330,
    fun v core_arithmetic_eq_lem_15176 => ⟨h_step_hyp_17928 v core_arithmetic_eq_lem_15176, on v core_arithmetic_eq_lem_15176, h_step_hyp_62280 v core_arithmetic_eq_lem_15176⟩⟩
  · refine ideal_norm_ideal_ne_zero_lem_12 hT hL _ fun v e hd _ => ?_
    by_cases core_arithmetic_eq_lem_15176 : v ∈ S
    · have he := polynomial_rings_le_of_prime_spectrum_ideal_lem v e hd
      obtain ⟨-, -, -, h_step_hyp_43492, -⟩ := hS v core_arithmetic_eq_lem_15176
      refine (poly_ideal_iff_lem v (pow_ne_zero _ hπ) e).2 ?_
      rw [artin_galois_eq_lem_18 v hπ, h_step_hyp_17928 v core_arithmetic_eq_lem_15176]
      omega
    · exact Ideal.pow_mem_of_mem _ (h_step_hyp_27554 v core_arithmetic_eq_lem_15176 e hd) _ he1
  · refine ideal_norm_ideal_ne_zero_lem_12 hT hL _ fun v e hd _ => ?_
    by_cases core_arithmetic_eq_lem_15176 : v ∈ S
    · have he := polynomial_rings_le_of_prime_spectrum_ideal_lem v e hd
      have h1 := h_step_hyp_45976 v core_arithmetic_eq_lem_15176
      have h2 := congrArg (nat_deg_exists_lem v) hrel
      rw [artin_galois_ne_zero_lem_4 v hn h_step_hyp_28892, artin_galois_ne_zero_lem_4 v (pow_ne_zero _ hπ) (mul_ne_zero hE h_ne_zero_hyp_656), artin_galois_eq_lem_18 v hπ,
        artin_galois_ne_zero_lem_4 v hE h_ne_zero_hyp_656, on v core_arithmetic_eq_lem_15176] at h2
      refine (poly_ideal_iff_lem v hE e).2 ?_
      generalize f.k * nat_deg_exists_lem v π = Q at h1 h2
      omega
    · exact (h_step_hyp_50338 v core_arithmetic_eq_lem_15176 e hd).2
  · refine ideal_norm_ideal_ne_zero_lem_12 hT hL _ fun v e hd _ => ?_
    by_cases core_arithmetic_eq_lem_15176 : v ∈ S
    · have he := polynomial_rings_le_of_prime_spectrum_ideal_lem v e hd
      refine (poly_ideal_iff_lem v hn e).2 ?_
      rw [on v core_arithmetic_eq_lem_15176]
      exact he
    · exact (h_step_hyp_50338 v core_arithmetic_eq_lem_15176 e hd).1

end WittSubspaceNs1198

end Arithmetic2.Flat.CoreArithmeticNs6
