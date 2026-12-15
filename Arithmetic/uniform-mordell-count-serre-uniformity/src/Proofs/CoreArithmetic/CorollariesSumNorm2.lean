module
public import Proofs.AbelianHeights.CorollariesMatrixSumPrime

@[expose] public section

namespace Corollaries

open UpperHalfPlane Function Filter Topology
open scoped MatrixGroups ModularForm Manifold

private lemma has_sum_prop_of_norm_lem_2 {F : ℍ → ℂ} {h : ℝ} (hh : 0 < h) {c : ℕ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (F τ)) {q : ℂ}
    (hq : ‖q‖ < 1) (polynomial_rings_eq_lem_1442 : q ≠ 0) :
    HasSum (fun m ↦ c m * q ^ m) (cuspFunction h F q) := by
  have h1 := Periodic.im_invQParam_pos_of_norm_lt_one hh hq polynomial_rings_eq_lem_1442
  let τ : ℍ := ⟨Periodic.invQParam h q, h1⟩
  have h2 : cuspFunction h F q = F τ := by
    simpa [cuspFunction, UpperHalfPlane.ofComplex_apply_of_im_pos h1] using
      Periodic.cuspFunction_eq_of_nonzero h (F ∘ ofComplex) polynomial_rings_eq_lem_1442
  have h3 : Periodic.qParam h (τ : ℂ) = q := Periodic.qParam_right_inv hh.ne' polynomial_rings_eq_lem_1442
  rw [h2]
  simpa only [h3] using hF τ

private lemma core_arithmetic_prop_of_has_sum_lem {F : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    {c : ℕ → ℂ} (hF : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (F τ)) :
    HasFPowerSeriesOnBall (update (cuspFunction h F) 0 (c 0))
      (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr'
    · simp
    · lift r to NNReal using hr.ne_top
      let : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
      apply FormalMultilinearSeries.le_radius_of_summable
      simpa [norm_mul, mul_comm, mul_left_comm, mul_assoc] using
        (has_sum_prop_of_norm_lem_2 hh hF (q := r) (by simpa using hr)
          (mod_cast hr')).summable.norm
  · simp
  · intro y hy
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
    rcases eq_or_ne y 0 with rfl | hy'
    · simpa +contextual [zero_pow_eq] using hasSum_ite_eq 0 (c 0)
    · simpa [update_of_ne hy', mul_comm] using has_sum_prop_of_norm_lem_2 hh hF hy hy'

private lemma core_arithmetic_prop_of_has_sum_lem_4 {F : ℍ → ℂ} {h : ℝ} (hh : 0 < h) {c : ℕ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (F τ)) :
    Periodic (F ∘ ofComplex) h := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ (hF _).unique ?_
  have : Periodic.qParam h ((h +ᵥ τ : ℍ) : ℂ) = Periodic.qParam h τ := by
    rw [coe_vadd, add_comm, Periodic.qParam, Periodic.qParam, mul_add, add_div,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hh.ne'), Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  simpa only [this] using hF τ

private lemma core_arithmetic_prop_of_has_sum_lem_6 {F : ℍ → ℂ} {h : ℝ} (hh : 0 < h) {c : ℕ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (F τ)) : MDiff F := by
  have hU := (core_arithmetic_prop_of_has_sum_lem hh hF).differentiableOn
  have hper := core_arithmetic_prop_of_has_sum_lem_4 hh hF
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hq := Periodic.norm_qParam_lt_one hh hz
  have polynomial_rings_eq_lem_1442 : Periodic.qParam h z ≠ 0 := Periodic.qParam_ne_zero z
  have hdiff : DifferentiableAt ℂ (cuspFunction h F) (Periodic.qParam h z) := by
    have hmem : Periodic.qParam h z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff]
      exact hq
    have h_step_hyp_3952 : DifferentiableAt ℂ (update (cuspFunction h F) 0 (c 0)) (Periodic.qParam h z) :=
      (hU _ hmem).differentiableAt (Metric.isOpen_eball.mem_nhds hmem)
    refine h_step_hyp_3952.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds polynomial_rings_eq_lem_1442] with w hw using (update_of_ne hw _ _).symm
  refine ((hdiff.comp z (Periodic.differentiable_qParam z)).differentiableWithinAt).congr
    (fun w hw ↦ ?_) ?_
  · have := Periodic.eq_cuspFunction hh.ne' hper w
    simpa [cuspFunction] using this.symm
  · have := Periodic.eq_cuspFunction hh.ne' hper z
    simpa [cuspFunction] using this.symm

private lemma core_arithmetic_eq_of_has_sum_lem {F : ℍ → ℂ} {h : ℝ} (hh : 0 < h) {c : ℕ → ℂ}
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ c m * Periodic.qParam h τ ^ m) (F τ)) :
    AnalyticAt ℂ (cuspFunction h F) 0 ∧ qExpansion h F = PowerSeries.mk c := by
  have hF' : ∀ τ : ℍ, HasSum (fun m ↦ c m • Periodic.qParam h τ ^ m) (F τ) := hF
  have hA : AnalyticAt ℂ (cuspFunction h F) 0 :=
    analyticAt_cuspFunction_zero hh (core_arithmetic_prop_of_has_sum_lem_4 hh hF) (core_arithmetic_prop_of_has_sum_lem_6 hh hF)
      (isBoundedAtImInfty_of_hasSum_qExpansion hh hF')
  refine ⟨hA, PowerSeries.ext fun m ↦ ?_⟩
  have h1 := (hasFPowerSeriesOnBall_cuspFunction hh hA hF').hasFPowerSeriesAt
  have h3 := congr_arg (FormalMultilinearSeries.coeff · m)
    (h1.eq_formalMultilinearSeries hA.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h3
  rw [PowerSeries.coeff_mk, qExpansion_coeff, h3, div_eq_mul_inv, mul_comm]

theorem core_arithmetic_eq_lem_15310 : IsHasSumExistsPred := by
  intro N k f c hN hc h_step_hyp_16958 hΓ
  have : NeZero N := ⟨by omega⟩
  have hh : (0 : ℝ) < N := by exact_mod_cast hN
  have h_ne_zero_hyp_934 : ∀ γ : SL(2, ℤ), f 1 ∣[k] γ = f γ := fun γ ↦ by simpa using h_step_hyp_16958 1 γ
  let g : ModularForm (CongruenceSubgroup.Gamma N) k :=
    { toFun := f 1
      slash_action_eq' := by
        intro A hA
        obtain ⟨A, (hA : A ∈ CongruenceSubgroup.Gamma N), rfl⟩ := hA
        have := h_ne_zero_hyp_934 A
        rw [ModularForm.SL_slash] at this
        rw [show (Matrix.SpecialLinearGroup.mapGL ℝ A) = (A : GL (Fin 2) ℝ) from rfl, this,
          hΓ A hA]
      holo' := core_arithmetic_prop_of_has_sum_lem_6 hh (hc 1)
      bdd_at_cusps' := by
        intro c' hc'
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc'
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc']
        intro γ _
        rw [h_ne_zero_hyp_934]
        exact isBoundedAtImInfty_of_hasSum_qExpansion hh (by simpa only [smul_eq_mul] using hc γ) }
  refine ⟨g, rfl, fun γ ↦ ?_⟩
  have : (g : ℍ → ℂ) ∣[k] γ = f γ := h_ne_zero_hyp_934 γ
  rw [this]
  exact core_arithmetic_eq_of_has_sum_lem hh (hc γ)

end Corollaries
