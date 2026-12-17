import Proofs.NumberField.NumberFieldPlaceMvpolyMem5
import Proofs.NumberField.NumberFieldPlaceFinrankLe3
import Proofs.NumberField.NumberFieldFinrankExpLt

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat
open aux_sym_4249 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module
open aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42.AuxNs1492 (aux_le_lem_1985 aux_le_lem_2355)

theorem aux_lem_25869 : auxDef_2018 := by
  intro h_step_10328 h_step_31046 F _ _ n hn
  obtain ⟨hL, h_step_55639, h_step_17757, -, -⟩ := aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_19497 F
  unfold aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.numberFieldLogDef_15 aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.auxDef_10380 at h_step_17757
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := (differentIdeal ℤ (𝓞 F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hD0
  have h_step_40507 : (finrank ℚ F : ℝ) * numberFieldFinrankLogDef_102 F = Real.log |(discr F : ℝ)| := by
    unfold numberFieldFinrankLogDef_102; field_simp
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (numberFieldFinrankLogDef_102 F) ^ w.mult := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, h_step_40507, Real.exp_log hdisc, hI,
      FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)]
    simp [Nat.cast_natAbs]
  obtain ⟨h_step_22018, h_step_26819, h_step_14157⟩ := h_step_31046 F I (fun _ => Real.exp (numberFieldFinrankLogDef_102 F)) hI0 (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, h_step_17996, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp h_step_26819
  have hμ : 0 < finrankExpDef F := by linarith
  have aux_sym_6035 : δ ≠ 0 := by
    rintro rfl
    obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have h := (h_step_14157 (InfinitePlace.mk σ)).1
    rw [map_zero, map_zero] at h
    have : 0 < finrankExpDef F * Real.exp (numberFieldFinrankLogDef_102 F) := mul_pos hμ (Real.exp_pos _)
    linarith
  set B : ℝ := 3 * finrankExpDef F * Real.exp (numberFieldFinrankLogDef_102 F) with h_step_18648
  have hB1 : 1 ≤ B := by
    have : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp hL
    rw [h_step_18648]; nlinarith
  have hm : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  have hlh : aux_sym_2211 (δ ^ n ^ 3) ≤ (n : ℝ) ^ 3 * (Real.log (3 * finrankExpDef F) + numberFieldFinrankLogDef_102 F) := by
    have h := aux_le_lem_2355 (x := δ ^ n ^ 3) (one_le_pow₀ hB1 : 1 ≤ B ^ n ^ 3)
      (aux_le_lem_1985 (x := ((δ ^ n ^ 3 : 𝓞 F) : F)) fun w => ?_)
    · rw [Real.log_pow, h_step_18648, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h
      push_cast at h
      exact h
    · change w (algebraMap (𝓞 F) F (δ ^ n ^ 3)) ≤ B ^ n ^ 3
      rw [map_pow]
      calc w (algebraMap (𝓞 F) F δ ^ n ^ 3) = w (algebraMap (𝓞 F) F δ) ^ n ^ 3 := w.1.map_pow _ _
        _ ≤ B ^ n ^ 3 := pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (h_step_14157 w).2 _
  refine ⟨δ ^ n ^ 3, pow_ne_zero _ aux_sym_6035, fun x => h_step_10328 F n δ x h_step_17996, ?_, ?_⟩
  · unfold numberFieldFinrankLogDef_47
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ finrank ℚ F by exact_mod_cast Module.finrank_pos])
    set m : ℝ := (n : ℝ) ^ 3
    have h1 : m * Real.log (3 * finrankExpDef F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F)) :=
      mul_le_mul_of_nonneg_left h_step_17757 (by linarith)
    have h2 : 2 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F)) :=
      le_mul_of_one_le_left (by linarith) hm
    have h3 : 0 ≤ m * Real.log (finrank ℚ F) := mul_nonneg (by linarith) hl
    have h4 : 0 ≤ m * Real.log (finrank ℚ F) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h5 : 0 ≤ m * numberFieldFinrankLogDef_102 F := mul_nonneg (by linarith) hL
    nlinarith
  · unfold numberFieldFinrankLogDef_47
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have hX : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + numberFieldFinrankLogDef_102 F := by nlinarith
    have := one_le_mul_of_one_le_of_one_le hm hX
    nlinarith

end aux_sym_5167.Flat
