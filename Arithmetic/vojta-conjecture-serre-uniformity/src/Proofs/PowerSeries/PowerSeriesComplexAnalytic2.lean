module
public import Proofs.PowerSeries.PowerSeriesZmodComplex
public import Proofs.Polynomial.PolyComplexDeriv4

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Complex Real Filter Topology ModularForm
open scoped MatrixGroups Manifold

private noncomputable def aux_sym_4012 (τ : ℍ) : ℂ :=
  Function.Periodic.qParam 1 τ / discriminant τ

private lemma aux_sym_9760 (τ : ℍ) : aux_sym_4012 τ = (∏' n, (1 - eta_q n τ) ^ 24)⁻¹ := by
  have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [aux_sym_4012, discriminant_eq_q_prod, div_mul_eq_div_div, div_self hq, one_div]

private lemma tendsto_nhds_lem_141 : Tendsto aux_sym_4012 atImInfty (𝓝 1) := by
  have h := tendsto_atImInfty_tprod_one_sub_eta_q_pow.inv₀ one_ne_zero
  rw [inv_one] at h
  exact h.congr fun τ ↦ (aux_sym_9760 τ).symm

private lemma aux_eq_lem_1814 (τ : ℍ) : aux_sym_4012 ((1 : ℝ) +ᵥ τ) = aux_sym_4012 τ := by
  have hΔ := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods CuspForm.discriminant τ
    one_mem_strictPeriods_SL
  rw [CuspForm.coe_discriminant] at hΔ
  have hq : Function.Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) := by
    simp [Function.Periodic.qParam, mul_add, Complex.exp_add, UpperHalfPlane.coe_vadd]
  simp only [aux_sym_4012, hq, hΔ]

private lemma aux_lem_17560 : MDiff aux_sym_4012 := by
  have hq : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (Function.Periodic.differentiable_qParam (h := 1)).differentiableOn.congr
      fun z hz ↦ by simp [ofComplex_apply_of_im_pos hz]
  exact hq.div (ModularFormClass.holo CuspForm.discriminant) discriminant_ne_zero

private lemma complex_analytic_lem_144 : AnalyticAt ℂ (cuspFunction 1 aux_sym_4012) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (UpperHalfPlane.periodic_comp_ofComplex aux_eq_lem_1814) aux_lem_17560
    (tendsto_nhds_lem_141.isBigO_one ℝ)

private lemma coeff_lem_50 (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion 1 aux_sym_4012).coeff m * Function.Periodic.qParam 1 τ ^ m)
      (aux_sym_4012 τ) := by
  simpa using UpperHalfPlane.hasSum_qExpansion one_pos
    (UpperHalfPlane.periodic_comp_ofComplex aux_eq_lem_1814) aux_lem_17560
    (tendsto_nhds_lem_141.isBigO_one ℝ) τ

private lemma complex_analytic_lem_90 : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

private lemma power_series_eq_lem_29 :
    qExpansion 1 aux_sym_4012 * qExpansion 1 discriminant = PowerSeries.X := by
  rw [← UpperHalfPlane.qExpansion_mul complex_analytic_lem_144
    complex_analytic_lem_90]
  have han : AnalyticAt ℂ (cuspFunction 1 (aux_sym_4012 * discriminant)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul complex_analytic_lem_144.continuousAt
      complex_analytic_lem_90.continuousAt]
    exact complex_analytic_lem_144.mul complex_analytic_lem_90
  have hsum : ∀ τ : ℍ, HasSum (fun m ↦ (PowerSeries.X : PowerSeries ℂ).coeff m •
      Function.Periodic.qParam 1 τ ^ m) ((aux_sym_4012 * discriminant) τ) := by
    intro τ
    have aux_sym_1515 : (aux_sym_4012 * discriminant) τ = Function.Periodic.qParam 1 τ := by
      simp only [Pi.mul_apply, aux_sym_4012]
      field_simp [discriminant_ne_zero τ]
    rw [aux_sym_1515]
    convert hasSum_single (f := fun m ↦ (PowerSeries.X : PowerSeries ℂ).coeff m •
      Function.Periodic.qParam 1 τ ^ m) 1 fun m hm ↦ by simp [PowerSeries.coeff_X, hm] using 1
    simp
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 (aux_sym_4012 * discriminant))
      (.ofScalars ℂ fun m ↦ (qExpansion 1 (aux_sym_4012 * discriminant)).coeff m) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa using congr_arg (FormalMultilinearSeries.coeff · m) (h2.eq_formalMultilinearSeries h1)

private lemma coeff_eq_zero_lem_36 : (qExpansion 1 discriminant).coeff 0 = 0 := by
  rw [UpperHalfPlane.qExpansion_coeff_zero one_pos complex_analytic_lem_90
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL)]
  exact discriminant_isZeroAtImInfty.valueAtInfty_eq_zero

private lemma power_series_complex_eq_lem_8 : ∃ e : PowerSeries ℤ, PowerSeries.constantCoeff e = 1 ∧
    ∀ τ : ℍ, HasSum (fun m ↦ (e.coeff m : ℂ) * Function.Periodic.qParam 1 τ ^ m) (aux_sym_4012 τ) := by
  choose aux_sym_9322 h_step_24935 using coeff_eq_lem_130
  set D : PowerSeries ℤ := PowerSeries.mk fun n ↦ aux_sym_9322 (n + 1) with hD
  have aux_sym_1538 : aux_sym_9322 1 = 1 := by
    have h := discriminant_qExpansion_coeff_one
    rw [h_step_24935] at h
    exact_mod_cast h
  have hD0 : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ) := by simp [hD, aux_sym_1538]
  set e : PowerSeries ℤ := PowerSeries.invOfUnit D 1 with he
  let φ := PowerSeries.map (Int.castRingHom ℂ)
  have h_step_47238 : qExpansion 1 discriminant = PowerSeries.X * φ D := by
    ext n
    rcases n with _ | n
    · simp [coeff_eq_zero_lem_36]
    · simp [PowerSeries.coeff_succ_X_mul, φ, hD, h_step_24935]
  have hA : qExpansion 1 aux_sym_4012 = φ e := by
    have h1 := power_series_eq_lem_29
    rw [h_step_47238] at h1
    have h_step_48525 : qExpansion 1 aux_sym_4012 * φ D = 1 :=
      mul_left_cancel₀ PowerSeries.X_ne_zero (by linear_combination h1)
    have h2 : φ e * φ D = 1 := by
      rw [← map_mul, mul_comm, he, PowerSeries.mul_invOfUnit D 1 hD0, map_one]
    have h_step_11639 : φ D ≠ 0 := fun h ↦ by
      have := congrArg (fun p ↦ p.coeff 0) h
      simp [φ, hD, aux_sym_1538] at this
    exact mul_right_cancel₀ h_step_11639 (h_step_48525.trans h2.symm)
  refine ⟨e, by simp [he], fun τ ↦ ?_⟩
  simpa [hA, φ] using coeff_lem_50 τ

private lemma aux_eq_lem_1991 (p : ℕ) (hp : 0 < p) (z : ℂ) :
    Function.Periodic.qParam p z ^ p = Function.Periodic.qParam 1 z := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem power_series_complex_eq_lem (p : ℕ) (hp : 0 < p) :
    ∃ d : PowerSeries ℤ, PowerSeries.constantCoeff d = 1 ∧
      AuxNs1619 p p (fun τ => (ModularForm.discriminant τ)⁻¹)
        (PowerSeries.map (Int.castRingHom ℂ) d) := by
  obtain ⟨e, he0, he⟩ := power_series_complex_eq_lem_8
  refine ⟨PowerSeries.mk fun n ↦ if p ∣ n then e.coeff (n / p) else 0, by simpa using he0,
    fun τ ↦ ?_⟩
  have hT := aux_eq_lem_1991 p hp τ
  have hinj : Function.Injective (fun m : ℕ ↦ p * m) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left hp h
  rw [← hinj.hasSum_iff]
  · convert he τ using 1
    · ext m
      simp [pow_mul, hT, Nat.mul_div_cancel_left _ hp]
    · rw [hT, aux_sym_4012, div_eq_mul_inv]
  · intro n hn
    have hnd : ¬ p ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    simp [hnd]

end AuxNs3019
