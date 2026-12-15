module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNs868
public import Proofs.CoreArithmetic.ModularFormProd136

@[expose] public section

namespace Corollaries

open UpperHalfPlane Complex Real Filter Topology ModularForm
open scoped MatrixGroups Manifold

private noncomputable def discrProdDef_2 (τ : ℍ) : ℂ :=
  Function.Periodic.qParam 1 τ / discriminant τ

private lemma prod_ne_zero_lem_66 (τ : ℍ) : discrProdDef_2 τ = (∏' n, (1 - eta_q n τ) ^ 24)⁻¹ := by
  have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [discrProdDef_2, discriminant_eq_q_prod, div_mul_eq_div_div, div_self hq, one_div]

private lemma tendsto_eq_lem_270 : Tendsto discrProdDef_2 atImInfty (𝓝 1) := by
  have h := tendsto_atImInfty_tprod_one_sub_eta_q_pow.inv₀ one_ne_zero
  rw [inv_one] at h
  exact h.congr fun τ ↦ (prod_ne_zero_lem_66 τ).symm

private lemma core_arithmetic_eq_lem_2618 (τ : ℍ) : discrProdDef_2 ((1 : ℝ) +ᵥ τ) = discrProdDef_2 τ := by
  have hΔ := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods CuspForm.discriminant τ
    one_mem_strictPeriods_SL
  rw [CuspForm.coe_discriminant] at hΔ
  have hq : Function.Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) := by
    simp [Function.Periodic.qParam, mul_add, Complex.exp_add, UpperHalfPlane.coe_vadd]
  simp only [discrProdDef_2, hq, hΔ]

private lemma core_arithmetic_eq_lem_13596 : MDiff discrProdDef_2 := by
  have hq : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (Function.Periodic.differentiable_qParam (h := 1)).differentiableOn.congr
      fun z hz ↦ by simp [ofComplex_apply_of_im_pos hz]
  exact hq.div (ModularFormClass.holo CuspForm.discriminant) discriminant_ne_zero

private lemma has_sum_coeff_eq_lem_14 : AnalyticAt ℂ (cuspFunction 1 discrProdDef_2) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (UpperHalfPlane.periodic_comp_ofComplex core_arithmetic_eq_lem_2618) core_arithmetic_eq_lem_13596
    (tendsto_eq_lem_270.isBigO_one ℝ)

private lemma has_sum_coeff_prop_lem_2 (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion 1 discrProdDef_2).coeff m * Function.Periodic.qParam 1 τ ^ m)
      (discrProdDef_2 τ) := by
  simpa using UpperHalfPlane.hasSum_qExpansion one_pos
    (UpperHalfPlane.periodic_comp_ofComplex core_arithmetic_eq_lem_2618) core_arithmetic_eq_lem_13596
    (tendsto_eq_lem_270.isBigO_one ℝ) τ

private lemma discr_eq_lem_54 : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

private lemma discr_eq_lem_82 :
    qExpansion 1 discrProdDef_2 * qExpansion 1 discriminant = PowerSeries.X := by
  rw [← UpperHalfPlane.qExpansion_mul has_sum_coeff_eq_lem_14
    discr_eq_lem_54]
  have han : AnalyticAt ℂ (cuspFunction 1 (discrProdDef_2 * discriminant)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul has_sum_coeff_eq_lem_14.continuousAt
      discr_eq_lem_54.continuousAt]
    exact has_sum_coeff_eq_lem_14.mul discr_eq_lem_54
  have hsum : ∀ τ : ℍ, HasSum (fun m ↦ (PowerSeries.X : PowerSeries ℂ).coeff m •
      Function.Periodic.qParam 1 τ ^ m) ((discrProdDef_2 * discriminant) τ) := by
    intro τ
    have zmodDef_48 : (discrProdDef_2 * discriminant) τ = Function.Periodic.qParam 1 τ := by
      simp only [Pi.mul_apply, discrProdDef_2]
      field_simp [discriminant_ne_zero τ]
    rw [zmodDef_48]
    convert hasSum_single (f := fun m ↦ (PowerSeries.X : PowerSeries ℂ).coeff m •
      Function.Periodic.qParam 1 τ ^ m) 1 fun m hm ↦ by simp [PowerSeries.coeff_X, hm] using 1
    simp
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 (discrProdDef_2 * discriminant))
      (.ofScalars ℂ fun m ↦ (qExpansion 1 (discrProdDef_2 * discriminant)).coeff m) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa using congr_arg (FormalMultilinearSeries.coeff · m) (h2.eq_formalMultilinearSeries h1)

private lemma discr_has_sum_coeff_exists_lem_2 : (qExpansion 1 discriminant).coeff 0 = 0 := by
  rw [UpperHalfPlane.qExpansion_coeff_zero one_pos discr_eq_lem_54
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL)]
  exact discriminant_isZeroAtImInfty.valueAtInfty_eq_zero

private lemma has_sum_coeff_prop_lem_4 : ∃ e : PowerSeries ℤ, PowerSeries.constantCoeff e = 1 ∧
    ∀ τ : ℍ, HasSum (fun m ↦ (e.coeff m : ℂ) * Function.Periodic.qParam 1 τ ^ m) (discrProdDef_2 τ) := by
  choose mvpoly_poly_tot_deg_le_lem_236 h_norm_lt_hyp_44 using discr_coeff_eq_lem_2
  set D : PowerSeries ℤ := PowerSeries.mk fun n ↦ mvpoly_poly_tot_deg_le_lem_236 (n + 1) with hD
  have core_arithmetic_eq_lem_3242 : mvpoly_poly_tot_deg_le_lem_236 1 = 1 := by
    have h := discriminant_qExpansion_coeff_one
    rw [h_norm_lt_hyp_44] at h
    exact_mod_cast h
  have hD0 : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ) := by simp [hD, core_arithmetic_eq_lem_3242]
  set e : PowerSeries ℤ := PowerSeries.invOfUnit D 1 with he
  let φ := PowerSeries.map (Int.castRingHom ℂ)
  have h_step_hyp_53342 : qExpansion 1 discriminant = PowerSeries.X * φ D := by
    ext n
    rcases n with _ | n
    · simp [discr_has_sum_coeff_exists_lem_2]
    · simp [PowerSeries.coeff_succ_X_mul, φ, hD, h_norm_lt_hyp_44]
  have hA : qExpansion 1 discrProdDef_2 = φ e := by
    have h1 := discr_eq_lem_82
    rw [h_step_hyp_53342] at h1
    have h_eq_hyp_8490 : qExpansion 1 discrProdDef_2 * φ D = 1 :=
      mul_left_cancel₀ PowerSeries.X_ne_zero (by linear_combination h1)
    have h2 : φ e * φ D = 1 := by
      rw [← map_mul, mul_comm, he, PowerSeries.mul_invOfUnit D 1 hD0, map_one]
    have h_ne_zero_hyp_396 : φ D ≠ 0 := fun h ↦ by
      have := congrArg (fun p ↦ p.coeff 0) h
      simp [φ, hD, core_arithmetic_eq_lem_3242] at this
    exact mul_right_cancel₀ h_ne_zero_hyp_396 (h_eq_hyp_8490.trans h2.symm)
  refine ⟨e, by simp [he], fun τ ↦ ?_⟩
  simpa [hA, φ] using has_sum_coeff_prop_lem_2 τ

private lemma core_arithmetic_eq_lem_2896 (p : ℕ) (hp : 0 < p) (z : ℂ) :
    Function.Periodic.qParam p z ^ p = Function.Periodic.qParam 1 z := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem discr_eq_lem_12 (p : ℕ) (hp : 0 < p) :
    ∃ d : PowerSeries ℤ, PowerSeries.constantCoeff d = 1 ∧
      CoreArithmeticNs868 p p (fun τ => (ModularForm.discriminant τ)⁻¹)
        (PowerSeries.map (Int.castRingHom ℂ) d) := by
  obtain ⟨e, he0, he⟩ := has_sum_coeff_prop_lem_4
  refine ⟨PowerSeries.mk fun n ↦ if p ∣ n then e.coeff (n / p) else 0, by simpa using he0,
    fun τ ↦ ?_⟩
  have hT := core_arithmetic_eq_lem_2896 p hp τ
  have hinj : Function.Injective (fun m : ℕ ↦ p * m) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left hp h
  rw [← hinj.hasSum_iff]
  · convert he τ using 1
    · ext m
      simp [pow_mul, hT, Nat.mul_div_cancel_left _ hp]
    · rw [hT, discrProdDef_2, div_eq_mul_inv]
  · intro n hn
    have hnd : ¬ p ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    simp [hnd]

end Corollaries
