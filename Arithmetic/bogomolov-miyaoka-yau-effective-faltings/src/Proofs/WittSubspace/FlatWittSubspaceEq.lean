import Proofs.WittSubspace.FlatExt
import Proofs.WittSubspace.WittSubspaceNs10FinrankLe226
import Proofs.CoreArithmetic.Data2ExpLt4

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module
open Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10.WittSubspaceNs224 (witt_subspace_le_of_inf_place_lem_12 log_exp_le_lem_52)

theorem witt_subspace_eq_lem_2746 : IsWittSubspaceEqPred210 := by
  intro h_finite_hyp_38 h_step_hyp_35208 F _ _ n hn
  obtain ⟨hL, h_le_hyp_15306, h_log_le_hyp_354, -, -⟩ := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086 F
  unfold Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.logDef_42 Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.mvpolyPolyFinrankDef at h_log_le_hyp_354
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := (differentIdeal ℤ (𝓞 F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hD0
  have h_finrank_le_hyp_120 : (finrank ℚ F : ℝ) * discrFinrankLogDef_4 F = Real.log |(discr F : ℝ)| := by
    unfold discrFinrankLogDef_4; field_simp
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (discrFinrankLogDef_4 F) ^ w.mult := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, h_finrank_le_hyp_120, Real.exp_log hdisc, hI,
      FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)]
    simp [Nat.cast_natAbs]
  obtain ⟨h_matrix_hyp_14, h_step_hyp_30384, h_step_hyp_16040⟩ := h_step_hyp_35208 F I (fun _ => Real.exp (discrFinrankLogDef_4 F)) hI0 (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, h_norm_le_hyp_60, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp h_step_hyp_30384
  have hμ : 0 < finrankExpDef_4 F := by linarith
  have prop_fld_1244 : δ ≠ 0 := by
    rintro rfl
    obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have h := (h_step_hyp_16040 (InfinitePlace.mk σ)).1
    rw [map_zero, map_zero] at h
    have : 0 < finrankExpDef_4 F * Real.exp (discrFinrankLogDef_4 F) := mul_pos hμ (Real.exp_pos _)
    linarith
  set B : ℝ := 3 * finrankExpDef_4 F * Real.exp (discrFinrankLogDef_4 F) with h_step_hyp_21066
  have hB1 : 1 ≤ B := by
    have : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp hL
    rw [h_step_hyp_21066]; nlinarith
  have hm : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  have hlh : logHeightFinrankDef_2 (δ ^ n ^ 3) ≤ (n : ℝ) ^ 3 * (Real.log (3 * finrankExpDef_4 F) + discrFinrankLogDef_4 F) := by
    have h := log_exp_le_lem_52 (x := δ ^ n ^ 3) (one_le_pow₀ hB1 : 1 ≤ B ^ n ^ 3)
      (witt_subspace_le_of_inf_place_lem_12 (x := ((δ ^ n ^ 3 : 𝓞 F) : F)) fun w => ?_)
    · rw [Real.log_pow, h_step_hyp_21066, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h
      push_cast at h
      exact h
    · change w (algebraMap (𝓞 F) F (δ ^ n ^ 3)) ≤ B ^ n ^ 3
      rw [map_pow]
      calc w (algebraMap (𝓞 F) F δ ^ n ^ 3) = w (algebraMap (𝓞 F) F δ) ^ n ^ 3 := w.1.map_pow _ _
        _ ≤ B ^ n ^ 3 := pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (h_step_hyp_16040 w).2 _
  refine ⟨δ ^ n ^ 3, pow_ne_zero _ prop_fld_1244, fun x => h_finite_hyp_38 F n δ x h_norm_le_hyp_60, ?_, ?_⟩
  · unfold idealFinrankLogDef_2
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ finrank ℚ F by exact_mod_cast Module.finrank_pos])
    set m : ℝ := (n : ℝ) ^ 3
    have h1 : m * Real.log (3 * finrankExpDef_4 F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F)) :=
      mul_le_mul_of_nonneg_left h_log_le_hyp_354 (by linarith)
    have h2 : 2 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F)) :=
      le_mul_of_one_le_left (by linarith) hm
    have h3 : 0 ≤ m * Real.log (finrank ℚ F) := mul_nonneg (by linarith) hl
    have h4 : 0 ≤ m * Real.log (finrank ℚ F) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h5 : 0 ≤ m * discrFinrankLogDef_4 F := mul_nonneg (by linarith) hL
    nlinarith
  · unfold idealFinrankLogDef_2
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have hX : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + discrFinrankLogDef_4 F := by nlinarith
    have := one_le_mul_of_one_le_of_one_le hm hX
    nlinarith

end Arithmetic2.Flat
