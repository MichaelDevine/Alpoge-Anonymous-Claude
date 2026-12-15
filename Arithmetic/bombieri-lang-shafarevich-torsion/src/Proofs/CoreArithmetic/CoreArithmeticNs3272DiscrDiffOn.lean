import Mathlib
import Proofs.CombinatoricsGraph.PMatrixLinearNs1222
import Proofs.MatrixLinear.MatrixLinearNs1150ArtinGalois52

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.J.CoreArithmeticNs3272

open UpperHalfPlane ModularForm Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem discr_diff_on_diff_eq_lem_4 : DifferentiableOn ℂ (fun z => E₄ (ofComplex z)) MatrixLinearNs4 :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)

theorem discr_diff_on_diff_eq_lem_2 : DifferentiableOn ℂ (fun z => discriminant (ofComplex z)) MatrixLinearNs4 :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo CuspForm.discriminant)

theorem discr_diff_on_diff_eq_lem_6 : DifferentiableOn ℂ artinGaloisDef_834 MatrixLinearNs4 :=
  (discr_diff_on_diff_eq_lem_4.pow 3).div discr_diff_on_diff_eq_lem_2 (fun _ _ => discriminant_ne_zero _)

theorem discr_matrix_eq_lem (γ : SL(2, ℤ)) (τ : ℍ) : discrDef_12 (γ • τ) = discrDef_12 τ ∧
    discriminant (γ • τ) =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ := by
  have hd : denom (γ : GL (Fin 2) ℝ) τ = (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by simp [denom]
  have hE : E₄ (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (4 : ℤ) * E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' E₄ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have hD : discriminant (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (12 : ℤ) * discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have coeff_ne_zero_of_val_lem : denom (γ : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ _
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  simp only [zpow_ofNat] at hE hD
  refine ⟨?_, ?_⟩
  · unfold discrDef_12
    rw [hE, hD]
    field_simp
  · rw [hD, hd]

theorem tensor_liouville_exists_of_ideal_lem (sumDef_200 : ℝ) (hy0 : 0 < sumDef_200) : ∃ C : ℝ, ∀ τ : ℍ, sumDef_200 ≤ τ.im →
    ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := by
  set F := UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) with h_step_hyp_33128
  have h_diff_hyp_104 : DifferentiableOn ℂ F (ball 0 1) := fun q hq =>
    (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  have hF0 : F 0 = 0 :=
    CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  set r := Real.exp (-2 * Real.pi * sumDef_200) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi * sumDef_200 < 0 by nlinarith [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hg : ContinuousOn (dslope F 0) (closedBall 0 r) :=
    (continuousOn_dslope (closedBall_mem_nhds (0 : ℂ) (Real.exp_pos _))).mpr
      ⟨h_diff_hyp_104.continuousOn.mono (closedBall_subset_ball hr1),
        ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
          one_mem_strictPeriods_SL (by simp)⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hg
  refine ⟨M, fun τ hτ => ?_⟩
  set q := Function.Periodic.qParam 1 (τ : ℂ) with h_step_hyp_4582
  have hq : ‖q‖ = Real.exp (-2 * Real.pi * τ.im) := by
    rw [h_step_hyp_4582, Function.Periodic.norm_qParam]
    simp
  have hqr : q ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, hq, hr, Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  have heq : discriminant τ = F q :=
    (SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
      one_ne_zero).symm
  have polynomial_rings_eq_lem_5442 : F q = q * dslope F 0 q := by
    have := sub_smul_dslope F 0 q
    simp only [sub_zero, hF0, smul_eq_mul] at this
    exact this.symm
  rw [heq, polynomial_rings_eq_lem_5442, norm_mul, hq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _ hqr) (Real.exp_pos _).le

def G (q : ℂ) : ℂ :=
  UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) q /
    UpperHalfPlane.cuspFunction 1 (⇑E₄) q ^ 3

theorem convex_measure_eq_of_prime_lem_8 (q : ℂ) (hq : q ≠ 0) : PolynomialRingsNs360.P.convexMeasureDef_844 q = G q := by
  simp only [PolynomialRingsNs360.P.convexMeasureDef_844, G, UpperHalfPlane.cuspFunction,
    Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq, Function.comp_apply]
  rfl

theorem core_arithmetic_eq_lem_24534 : UpperHalfPlane.cuspFunction 1 (⇑E₄) 0 = 1 := by
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)]
  exact AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.tendsto_eq_lem_622.limUnder_eq

theorem discr_eq_zero_lem : AnalyticAt ℂ G 0 :=
  (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL).div
    ((ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL).pow 3)
    (by rw [core_arithmetic_eq_lem_24534]; norm_num)

theorem MatrixLinearNs1222 : G 0 = 0 := by
  simp only [G, core_arithmetic_eq_lem_24534, CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL, zero_div]

theorem sum_eq_zero_lem_204 : PolynomialRingsNs360.P.convexMeasureDef_844 0 = 0 := by
  have h1 : PolynomialRingsNs360.P.convexMeasureDef_844 0 = limUnder (𝓝[≠] (0 : ℂ)) PolynomialRingsNs360.P.convexMeasureDef_844 :=
    Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne _ _
  rw [h1]
  apply Tendsto.limUnder_eq
  have hG : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    have := discr_eq_zero_lem.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    rwa [MatrixLinearNs1222] at this
  exact hG.congr' (eventually_nhdsWithin_of_forall fun q hq => (convex_measure_eq_of_prime_lem_8 q hq).symm)

theorem core_arithmetic_eq_zero_lem_772 : PolynomialRingsNs360.P.convexMeasureDef_844 = G := by
  funext q
  by_cases hq : q = 0
  · rw [hq, sum_eq_zero_lem_204, MatrixLinearNs1222]
  · exact convex_measure_eq_of_prime_lem_8 q hq

theorem norm_exists_lem_178 : AnalyticAt ℂ PolynomialRingsNs360.P.convexMeasureDef_844 0 := by
  rw [core_arithmetic_eq_zero_lem_772]
  exact discr_eq_zero_lem

end

end PolynomialRingsNs360.J.CoreArithmeticNs3272

namespace PolynomialRingsNs360.J.CoreArithmeticNs3272

open UpperHalfPlane ModularForm Filter Topology Metric

noncomputable section

theorem norm_le_lem_188 : ∃ A : ℝ, ∀ τ : ℍ, A ≤ τ.im → (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := by
  have h := AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.tendsto_eq_lem_622.eventually
    (ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp h
  refine ⟨A, fun τ hτ => ?_⟩
  have h1 : dist (E₄ τ) 1 < 1 / 2 := hA τ hτ
  rw [Complex.dist_eq, ← norm_sub_rev] at h1
  have h2 := norm_sub_norm_le (1 : ℂ) (E₄ τ)
  rw [norm_one] at h2
  linarith

theorem computable_eq_lem_18 : ∃ IsPolynomialRingsExistsPred146 C : ℝ, ∀ z : ℂ, IsPolynomialRingsExistsPred146 ≤ z.im →
    artinGaloisDef_834 z * PolynomialRingsNs360.P.convexMeasureDef_844 (complexAnalyticDef_42 z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖artinGaloisDef_834 z‖ := by
  obtain ⟨A, hA⟩ := norm_le_lem_188
  obtain ⟨C1, val_fld_5610⟩ := tensor_liouville_exists_of_ideal_lem 1 one_pos
  refine ⟨max A 1, Real.log (8 * C1), fun z hz => ?_⟩
  have matrix_linear_eq_lem_13028 : 1 ≤ z.im := le_trans (le_max_right _ _) hz
  have hzpos : 0 < z.im := by linarith
  set τ : ℍ := ⟨z, hzpos⟩ with hτ
  have h_step_hyp_52704 : τ.im = z.im := rfl
  have h_step_hyp_21996 : artinGaloisDef_834 z = discrDef_12 τ := by
    unfold artinGaloisDef_834
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hzpos]
  have hE : (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := hA τ (le_trans (le_max_left _ _) hz)
  have h_nat_deg_ne_zero_hyp_8 : E₄ τ ≠ 0 := fun h => by
    rw [h, norm_zero] at hE
    norm_num at hE
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  have hq : complexAnalyticDef_42 z = Function.Periodic.qParam 1 (τ : ℂ) := PolynomialRingsNs360.artin_galois_mem_lem_100 z
  have hh : PolynomialRingsNs360.P.convexMeasureDef_844 (complexAnalyticDef_42 z) = discriminant τ / E₄ τ ^ 3 := by
    rw [hq, convex_measure_eq_of_prime_lem_8 _ (Function.Periodic.qParam_ne_zero _), G,
      SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
        one_ne_zero,
      SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero]
    rfl
  refine ⟨?_, ?_⟩
  · rw [h_step_hyp_21996, hh]
    unfold discrDef_12
    field_simp
  · rw [h_step_hyp_21996]
    have hD := val_fld_5610 τ (by rw [h_step_hyp_52704]; exact matrix_linear_eq_lem_13028)
    rw [h_step_hyp_52704] at hD
    have h_lt_hyp_780 : 0 < ‖discriminant τ‖ := norm_pos_iff.mpr hΔ
    have matrix_linear_eq_lem_5150 := Real.exp_pos (-2 * Real.pi * z.im)
    have h_lt_hyp_1034 : 0 < C1 := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith
    have val_fld_2138 : (1 / 8 : ℝ) ≤ ‖E₄ τ‖ ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hE 3
      norm_num at this ⊢
      linarith
    have hnj : ‖discrDef_12 τ‖ = ‖E₄ τ‖ ^ 3 / ‖discriminant τ‖ := by
      unfold discrDef_12
      rw [norm_div, norm_pow]
    have h_lt_hyp_36 := Real.exp_pos (2 * Real.pi * z.im)
    have h_eq_hyp_322 : Real.exp (2 * Real.pi * z.im) / (8 * C1) ≤ ‖discrDef_12 τ‖ := by
      rw [hnj, div_le_div_iff₀ (by positivity) h_lt_hyp_780]
      have hm : Real.exp (2 * Real.pi * z.im) * Real.exp (-2 * Real.pi * z.im) = 1 := by
        rw [← Real.exp_add, show 2 * Real.pi * z.im + -2 * Real.pi * z.im = 0 by ring,
          Real.exp_zero]
      calc Real.exp (2 * Real.pi * z.im) * ‖discriminant τ‖
          ≤ Real.exp (2 * Real.pi * z.im) * (C1 * Real.exp (-2 * Real.pi * z.im)) :=
            mul_le_mul_of_nonneg_left hD h_lt_hyp_36.le
        _ = C1 := by rw [mul_left_comm, hm, mul_one]
        _ ≤ ‖E₄ τ‖ ^ 3 * (8 * C1) := by nlinarith
    have diff_on_diff_exists_lem_8 := Real.log_le_log (by positivity) h_eq_hyp_322
    rw [Real.log_div h_lt_hyp_36.ne' (by positivity), Real.log_exp] at diff_on_diff_exists_lem_8
    linarith

theorem core_arithmetic_eq_lem_9840 : PolynomialRingsNs360.P.CoreArithmeticNs820 := by
  intro c
  obtain ⟨τ, hτ⟩ := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_8354 c
  refine ⟨τ, ?_⟩
  unfold discrDef_12
  rw [hτ, mul_div_assoc, div_self (discriminant_ne_zero τ), mul_one]

end

end PolynomialRingsNs360.J.CoreArithmeticNs3272

namespace PolynomialRingsNs360.J

theorem matrix_linear_eq_lem_2860 : PolynomialRingsNs360.P.ConvexMeasureNs1344 :=
  ⟨⟨CoreArithmeticNs3272.discr_diff_on_diff_eq_lem_6, CoreArithmeticNs3272.discr_diff_on_diff_eq_lem_2⟩, CoreArithmeticNs3272.discr_matrix_eq_lem, CoreArithmeticNs3272.tensor_liouville_exists_of_ideal_lem,
    CoreArithmeticNs3272.norm_exists_lem_178, CoreArithmeticNs3272.sum_eq_zero_lem_204, CoreArithmeticNs3272.computable_eq_lem_18⟩

theorem matrix_linear_mem_lem_374 : PolynomialRingsNs360.P.CoreArithmeticNs820 := CoreArithmeticNs3272.core_arithmetic_eq_lem_9840

end PolynomialRingsNs360.J
