module

public import Proofs.Complex.ComplexMod11
public import Proofs.General.CoeffEq
public import Proofs.Polynomial.PolyComplexDeriv4

@[expose] public section

open UpperHalfPlane Filter Topology EisensteinSeries
open scoped MatrixGroups Manifold

noncomputable section

namespace ModularForm

private def aux_sym_9459 (τ : ℍ) : ℂ := Function.Periodic.qParam 1 τ * aux_sym_7873 τ

private lemma aux_sym_5313 (τ : ℍ) : aux_sym_9459 τ = E₄ τ ^ 3 / ∏' n, (1 - eta_q n τ) ^ 24 := by
  have hP : ∏' n, (1 - eta_q n τ) ^ 24 ≠ 0 := by
    have := discriminant_ne_zero τ
    rw [discriminant_eq_q_prod] at this
    exact right_ne_zero_of_mul this
  have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [aux_sym_9459, aux_sym_7873, discriminant_eq_q_prod]
  field_simp

private lemma tendsto_nhds_lem_222 : Tendsto aux_sym_9459 atImInfty (𝓝 1) := by
  have hE : Tendsto (fun τ : ℍ ↦ E₄ τ) atImInfty (𝓝 1) := by
    have h := ModularFormClass.tendsto_atImInfty E₄ one_pos one_mem_strictPeriods_SL
    rwa [E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at h
  have h := (hE.pow 3).div tendsto_atImInfty_tprod_one_sub_eta_q_pow one_ne_zero
  rw [one_pow, div_one] at h
  exact h.congr fun τ ↦ (aux_sym_5313 τ).symm

private lemma aux_eq_lem_14521 (τ : ℍ) : aux_sym_9459 ((1 : ℝ) +ᵥ τ) = aux_sym_9459 τ := by
  have hE := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods E₄ τ one_mem_strictPeriods_SL
  have hΔ := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods CuspForm.discriminant τ
    one_mem_strictPeriods_SL
  rw [CuspForm.coe_discriminant] at hΔ
  have hq : Function.Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) := by
    simp [Function.Periodic.qParam, mul_add, Complex.exp_add, UpperHalfPlane.coe_vadd]
  simp only [aux_sym_9459, aux_sym_7873, hq, hE, hΔ]

private lemma aux_lem_3794 : MDiff aux_sym_9459 := by
  have hq : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (Function.Periodic.differentiable_qParam (h := 1)).differentiableOn.congr
      fun z hz ↦ by simp [ofComplex_apply_of_im_pos hz]
  exact hq.mul (((ModularFormClass.holo E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) discriminant_ne_zero)

private lemma complex_analytic_lem_147 : AnalyticAt ℂ (cuspFunction 1 aux_sym_9459) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (UpperHalfPlane.periodic_comp_ofComplex aux_eq_lem_14521) aux_lem_3794
    (tendsto_nhds_lem_222.isBigO_one ℝ)

private lemma coeff_lem_52 (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion 1 aux_sym_9459).coeff m * Function.Periodic.qParam 1 τ ^ m)
      (aux_sym_9459 τ) := by
  simpa using UpperHalfPlane.hasSum_qExpansion one_pos
    (UpperHalfPlane.periodic_comp_ofComplex aux_eq_lem_14521) aux_lem_3794
    (tendsto_nhds_lem_222.isBigO_one ℝ) τ

private lemma complex_analytic_lem_22 :
    AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

private lemma power_series_eq_lem_15 :
    qExpansion 1 aux_sym_9459 * qExpansion 1 discriminant = PowerSeries.X * qExpansion 1 E₄ ^ 3 := by
  rw [← UpperHalfPlane.qExpansion_mul complex_analytic_lem_147
    complex_analytic_lem_22]
  have han : AnalyticAt ℂ (cuspFunction 1 (aux_sym_9459 * discriminant)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul complex_analytic_lem_147.continuousAt
      complex_analytic_lem_22.continuousAt]
    exact complex_analytic_lem_147.mul complex_analytic_lem_22
  have hsum : ∀ τ : ℍ, HasSum (fun m ↦ (PowerSeries.X * qExpansion 1 E₄ ^ 3).coeff m •
      Function.Periodic.qParam 1 τ ^ m) ((aux_sym_9459 * discriminant) τ) := by
    intro τ
    have hE := ModularForm.hasSum_qExpansion (E₄.pow 3) one_pos one_mem_strictPeriods_SL τ
    rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, coe_pow] at hE
    have aux_sym_1515 : (aux_sym_9459 * discriminant) τ = Function.Periodic.qParam 1 τ * E₄ τ ^ 3 := by
      simp only [Pi.mul_apply, aux_sym_9459, aux_sym_7873]
      field_simp [discriminant_ne_zero τ]
    rw [aux_sym_1515, ← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_succ_X_mul, smul_eq_mul]
    convert hE.mul_left (Function.Periodic.qParam 1 τ) using 1
    · ext m
      ring
    · simp
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 (aux_sym_9459 * discriminant))
      (.ofScalars ℂ fun m ↦ (qExpansion 1 (aux_sym_9459 * discriminant)).coeff m) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa using congr_arg (FormalMultilinearSeries.coeff · m) (h2.eq_formalMultilinearSeries h1)

private lemma coeff_eq_zero_lem_14 : (qExpansion 1 discriminant).coeff 0 = 0 := by
  rw [UpperHalfPlane.qExpansion_coeff_zero one_pos complex_analytic_lem_22
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL)]
  exact discriminant_isZeroAtImInfty.valueAtInfty_eq_zero

private lemma coeff_eq_lem_122 : (qExpansion 1 E₄).coeff 2 = 2160 := by
  have hσ : ArithmeticFunction.sigma 3 2 = 9 := by decide
  norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, show bernoulli 4 = -1 / 30 by decide +kernel, hσ]

private lemma coeff_eq_lem_29 : (qExpansion 1 E₆).coeff 2 = -16632 := by
  have hσ : ArithmeticFunction.sigma 5 2 = 33 := by decide
  norm_num [E_qExpansion_coeff _ ⟨3, rfl⟩, show bernoulli 6 = 1 / 42 by decide +kernel, hσ]

private lemma coeff_eq_lem_91 : (qExpansion 1 discriminant).coeff 2 = -24 := by
  have h_step_55675 : ((ModularForm.mcast (by decide) (E₄.pow 3) -
      ModularForm.mcast (by decide) (E₆.pow 2) : ModularForm 𝒮ℒ 12) : ℍ → ℂ) =
      (1728 : ℂ) • ⇑CuspForm.discriminant := by
    ext τ
    simp only [FunLike.coe_sub, coe_mcast, coe_pow, Pi.sub_apply, Pi.pow_apply, Pi.smul_apply,
      smul_eq_mul, CuspForm.coe_discriminant, discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hq := congrArg (fun f ↦ (qExpansion 1 f).coeff 2) h_step_55675
  simp only [FunLike.coe_sub, coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    CuspForm.coe_discriminant, UpperHalfPlane.qExpansion_smul complex_analytic_lem_22,
    PowerSeries.coeff_smul, smul_eq_mul] at hq
  norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E_qExpansion_coeff_zero _ ⟨3, rfl⟩,
    E₄_qExpansion_coeff_one, E₆_qExpansion_coeff_one, coeff_eq_lem_122,
    coeff_eq_lem_29] at hq
  linear_combination -hq / 1728

theorem complex_eq_lem_59 :
    ∃ c : ℕ → ℤ, c 0 = 1 ∧ c 1 = 744 ∧ ∀ τ : ℍ,
      HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
        (Function.Periodic.qParam 1 τ * aux_sym_7873 τ) := by
  choose aux_sym_9322 h_step_24935 using coeff_eq_lem_130
  choose aux_sym_3994 h_step_7548 using coeff_eq_lem_53
  set D : PowerSeries ℤ := PowerSeries.mk fun n ↦ aux_sym_9322 (n + 1) with hD
  set E : PowerSeries ℤ := PowerSeries.mk aux_sym_3994 with h_step_41183
  have aux_sym_1538 : aux_sym_9322 1 = 1 := by
    have h := discriminant_qExpansion_coeff_one
    rw [h_step_24935] at h
    exact_mod_cast h
  have aux_sym_5488 : aux_sym_9322 2 = -24 := by
    have h := coeff_eq_lem_91
    rw [h_step_24935] at h
    exact_mod_cast h
  have he0 : aux_sym_3994 0 = 1 := by
    have h := E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
    rw [h_step_7548] at h
    exact_mod_cast h
  have he1 : aux_sym_3994 1 = 240 := by
    have h := E₄_qExpansion_coeff_one
    rw [h_step_7548] at h
    exact_mod_cast h
  have hD0 : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ) := by
    simp [hD, aux_sym_1538]
  set C : PowerSeries ℤ := E ^ 3 * PowerSeries.invOfUnit D 1 with hC
  have hCD : C * D = E ^ 3 := by
    rw [hC, mul_assoc, mul_comm (PowerSeries.invOfUnit D 1), PowerSeries.mul_invOfUnit D 1 hD0,
      mul_one]
  let φ := PowerSeries.map (Int.castRingHom ℂ)
  have h_step_3192 : φ E = qExpansion 1 E₄ := by
    ext n
    simp [φ, h_step_41183, h_step_7548]
  have h_step_47238 : qExpansion 1 discriminant = PowerSeries.X * φ D := by
    ext n
    rcases n with _ | n
    · simp [coeff_eq_zero_lem_14]
    · simp [PowerSeries.coeff_succ_X_mul, φ, hD, h_step_24935]
  have hA : qExpansion 1 aux_sym_9459 = φ C := by
    have h1 := power_series_eq_lem_15
    rw [h_step_47238, ← h_step_3192] at h1
    have h2 : φ C * φ D = φ E ^ 3 := by rw [← map_mul, hCD, map_pow]
    have h_step_11639 : φ D ≠ 0 := fun h ↦ by
      have := congrArg (fun p ↦ p.coeff 0) h
      simp [φ, hD, aux_sym_1538] at this
    refine mul_right_cancel₀ h_step_11639 (mul_left_cancel₀ PowerSeries.X_ne_zero ?_)
    rw [h2]
    linear_combination h1
  have hc0 : C.coeff 0 = 1 := by
    have h := congrArg (fun p ↦ p.coeff 0) hCD
    simpa [PowerSeries.coeff_mul, pow_succ, hD, h_step_41183, aux_sym_1538, he0] using h
  refine ⟨fun n ↦ C.coeff n, hc0, ?_, fun τ ↦ ?_⟩
  · have h := congrArg (fun p ↦ p.coeff 1) hCD
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, pow_succ, hD, h_step_41183, aux_sym_1538, aux_sym_5488,
      he0, he1, hc0] at h
    linarith
  · simpa [aux_sym_9459, hA, φ] using coeff_lem_52 τ

end ModularForm
