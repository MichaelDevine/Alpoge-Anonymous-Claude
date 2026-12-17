import Mathlib
import Proofs.Polynomial.PolyMatrixRingHom5
import Proofs.Polynomial.PolyMatrixSubmodule2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.J.MatrixComplexNs16

open UpperHalfPlane ModularForm Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem complex_deriv_lem_100 : DifferentiableOn ℂ (fun z => E₄ (ofComplex z)) AuxNs14 :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)

theorem complex_deriv_lem_29 : DifferentiableOn ℂ (fun z => discriminant (ofComplex z)) AuxNs14 :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo CuspForm.discriminant)

theorem complex_deriv_lem_189 : DifferentiableOn ℂ aux_sym_5590 AuxNs14 :=
  (complex_deriv_lem_100.pow 3).div complex_deriv_lem_29 (fun _ _ => discriminant_ne_zero _)

theorem matrix_complex_eq_lem_4 (γ : SL(2, ℤ)) (τ : ℍ) : aux_sym_8934 (γ • τ) = aux_sym_8934 τ ∧
    discriminant (γ • τ) =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ := by
  have hd : denom (γ : GL (Fin 2) ℝ) τ = (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by simp [denom]
  have hE : E₄ (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (4 : ℤ) * E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' E₄ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have hD : discriminant (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (12 : ℤ) * discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have aux_sym_8036 : denom (γ : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ _
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  simp only [zpow_ofNat] at hE hD
  refine ⟨?_, ?_⟩
  · unfold aux_sym_8934
    rw [hE, hD]
    field_simp
  · rw [hD, hd]

theorem aux_lem_379 (aux_sym_3129 : ℝ) (hy0 : 0 < aux_sym_3129) : ∃ C : ℝ, ∀ τ : ℍ, aux_sym_3129 ≤ τ.im →
    ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := by
  set F := UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) with h_step_29193
  have h_step_55963 : DifferentiableOn ℂ F (ball 0 1) := fun q hq =>
    (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  have hF0 : F 0 = 0 :=
    CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  set r := Real.exp (-2 * Real.pi * aux_sym_3129) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi * aux_sym_3129 < 0 by nlinarith [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hg : ContinuousOn (dslope F 0) (closedBall 0 r) :=
    (continuousOn_dslope (closedBall_mem_nhds (0 : ℂ) (Real.exp_pos _))).mpr
      ⟨h_step_55963.continuousOn.mono (closedBall_subset_ball hr1),
        ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
          one_mem_strictPeriods_SL (by simp)⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hg
  refine ⟨M, fun τ hτ => ?_⟩
  set q := Function.Periodic.qParam 1 (τ : ℂ) with h_step_4024
  have hq : ‖q‖ = Real.exp (-2 * Real.pi * τ.im) := by
    rw [h_step_4024, Function.Periodic.norm_qParam]
    simp
  have hqr : q ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, hq, hr, Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  have heq : discriminant τ = F q :=
    (SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
      one_ne_zero).symm
  have aux_sym_8119 : F q = q * dslope F 0 q := by
    have := sub_smul_dslope F 0 q
    simp only [sub_zero, hF0, smul_eq_mul] at this
    exact this.symm
  rw [heq, aux_sym_8119, norm_mul, hq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _ hqr) (Real.exp_pos _).le

def G (q : ℂ) : ℂ :=
  UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) q /
    UpperHalfPlane.cuspFunction 1 (⇑E₄) q ^ 3

theorem aux_lem_4977 (q : ℂ) (hq : q ≠ 0) : aux_sym_1422.P.aux_sym_10283 q = G q := by
  simp only [aux_sym_1422.P.aux_sym_10283, G, UpperHalfPlane.cuspFunction,
    Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq, Function.comp_apply]
  rfl

theorem aux_eq_lem_15797 : UpperHalfPlane.cuspFunction 1 (⇑E₄) 0 = 1 := by
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)]
  exact aux_sym_8266.aux_sym_6392.PolyMatrixNs14.tendsto_nhds_lem_302.limUnder_eq

theorem aux_lem_6033 : AnalyticAt ℂ G 0 :=
  (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL).div
    ((ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL).pow 3)
    (by rw [aux_eq_lem_15797]; norm_num)

theorem aux_sym_4746 : G 0 = 0 := by
  simp only [G, aux_eq_lem_15797, CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL, zero_div]

theorem aux_eq_zero_lem_1539 : aux_sym_1422.P.aux_sym_10283 0 = 0 := by
  have h1 : aux_sym_1422.P.aux_sym_10283 0 = limUnder (𝓝[≠] (0 : ℂ)) aux_sym_1422.P.aux_sym_10283 :=
    Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne _ _
  rw [h1]
  apply Tendsto.limUnder_eq
  have hG : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    have := aux_lem_6033.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    rwa [aux_sym_4746] at this
  exact hG.congr' (eventually_nhdsWithin_of_forall fun q hq => (aux_lem_4977 q hq).symm)

theorem aux_eq_lem_12040 : aux_sym_1422.P.aux_sym_10283 = G := by
  funext q
  by_cases hq : q = 0
  · rw [hq, aux_eq_zero_lem_1539, aux_sym_4746]
  · exact aux_lem_4977 q hq

theorem complex_analytic_lem_113 : AnalyticAt ℂ aux_sym_1422.P.aux_sym_10283 0 := by
  rw [aux_eq_lem_12040]
  exact aux_lem_6033

end

end aux_sym_1422.J.MatrixComplexNs16

namespace aux_sym_1422.J.MatrixComplexNs16

open UpperHalfPlane ModularForm Filter Topology Metric

noncomputable section

theorem norm_le_lem_49 : ∃ A : ℝ, ∀ τ : ℍ, A ≤ τ.im → (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := by
  have h := aux_sym_8266.aux_sym_6392.PolyMatrixNs14.tendsto_nhds_lem_302.eventually
    (ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp h
  refine ⟨A, fun τ hτ => ?_⟩
  have h1 : dist (E₄ τ) 1 < 1 / 2 := hA τ hτ
  rw [Complex.dist_eq, ← norm_sub_rev] at h1
  have h2 := norm_sub_norm_le (1 : ℂ) (E₄ τ)
  rw [norm_one] at h2
  linarith

theorem aux_decl_195 : ∃ aux_sym_3415 C : ℝ, ∀ z : ℂ, aux_sym_3415 ≤ z.im →
    aux_sym_5590 z * aux_sym_1422.P.aux_sym_10283 (aux_sym_2758 z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖aux_sym_5590 z‖ := by
  obtain ⟨A, hA⟩ := norm_le_lem_49
  obtain ⟨C1, aux_sym_9197⟩ := aux_lem_379 1 one_pos
  refine ⟨max A 1, Real.log (8 * C1), fun z hz => ?_⟩
  have aux_sym_10234 : 1 ≤ z.im := le_trans (le_max_right _ _) hz
  have hzpos : 0 < z.im := by linarith
  set τ : ℍ := ⟨z, hzpos⟩ with hτ
  have h_step_46661 : τ.im = z.im := rfl
  have h_step_19445 : aux_sym_5590 z = aux_sym_8934 τ := by
    unfold aux_sym_5590
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hzpos]
  have hE : (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := hA τ (le_trans (le_max_left _ _) hz)
  have h_step_39519 : E₄ τ ≠ 0 := fun h => by
    rw [h, norm_zero] at hE
    norm_num at hE
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  have hq : aux_sym_2758 z = Function.Periodic.qParam 1 (τ : ℂ) := aux_sym_1422.eq_of_complex_lem_73 z
  have hh : aux_sym_1422.P.aux_sym_10283 (aux_sym_2758 z) = discriminant τ / E₄ τ ^ 3 := by
    rw [hq, aux_lem_4977 _ (Function.Periodic.qParam_ne_zero _), G,
      SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
        one_ne_zero,
      SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero]
    rfl
  refine ⟨?_, ?_⟩
  · rw [h_step_19445, hh]
    unfold aux_sym_8934
    field_simp
  · rw [h_step_19445]
    have hD := aux_sym_9197 τ (by rw [h_step_46661]; exact aux_sym_10234)
    rw [h_step_46661] at hD
    have h_step_19598 : 0 < ‖discriminant τ‖ := norm_pos_iff.mpr hΔ
    have aux_sym_4200 := Real.exp_pos (-2 * Real.pi * z.im)
    have h_step_25861 : 0 < C1 := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith
    have aux_sym_3652 : (1 / 8 : ℝ) ≤ ‖E₄ τ‖ ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hE 3
      norm_num at this ⊢
      linarith
    have hnj : ‖aux_sym_8934 τ‖ = ‖E₄ τ‖ ^ 3 / ‖discriminant τ‖ := by
      unfold aux_sym_8934
      rw [norm_div, norm_pow]
    have h_step_1284 := Real.exp_pos (2 * Real.pi * z.im)
    have h_step_2030 : Real.exp (2 * Real.pi * z.im) / (8 * C1) ≤ ‖aux_sym_8934 τ‖ := by
      rw [hnj, div_le_div_iff₀ (by positivity) h_step_19598]
      have hm : Real.exp (2 * Real.pi * z.im) * Real.exp (-2 * Real.pi * z.im) = 1 := by
        rw [← Real.exp_add, show 2 * Real.pi * z.im + -2 * Real.pi * z.im = 0 by ring,
          Real.exp_zero]
      calc Real.exp (2 * Real.pi * z.im) * ‖discriminant τ‖
          ≤ Real.exp (2 * Real.pi * z.im) * (C1 * Real.exp (-2 * Real.pi * z.im)) :=
            mul_le_mul_of_nonneg_left hD h_step_1284.le
        _ = C1 := by rw [mul_left_comm, hm, mul_one]
        _ ≤ ‖E₄ τ‖ ^ 3 * (8 * C1) := by nlinarith
    have aux_sym_5417 := Real.log_le_log (by positivity) h_step_2030
    rw [Real.log_div h_step_1284.ne' (by positivity), Real.log_exp] at aux_sym_5417
    linarith

theorem aux_sym_4350 : aux_sym_1422.P.aux_sym_2033 := by
  intro c
  obtain ⟨τ, hτ⟩ := aux_sym_8266.aux_sym_6392.aux_lem_19717 c
  refine ⟨τ, ?_⟩
  unfold aux_sym_8934
  rw [hτ, mul_div_assoc, div_self (discriminant_ne_zero τ), mul_one]

end

end aux_sym_1422.J.MatrixComplexNs16

namespace aux_sym_1422.J

theorem aux_lem_6848 : aux_sym_1422.P.aux_sym_6704 :=
  ⟨⟨MatrixComplexNs16.complex_deriv_lem_189, MatrixComplexNs16.complex_deriv_lem_29⟩, MatrixComplexNs16.matrix_complex_eq_lem_4, MatrixComplexNs16.aux_lem_379,
    MatrixComplexNs16.complex_analytic_lem_113, MatrixComplexNs16.aux_eq_zero_lem_1539, MatrixComplexNs16.aux_decl_195⟩

theorem aux_lem_4689 : aux_sym_1422.P.aux_sym_2033 := MatrixComplexNs16.aux_sym_4350

end aux_sym_1422.J
