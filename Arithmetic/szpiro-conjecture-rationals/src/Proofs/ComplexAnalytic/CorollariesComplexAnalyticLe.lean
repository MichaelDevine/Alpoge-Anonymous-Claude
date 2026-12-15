module
public import Proofs.AbelianHeights.CorollariesMatrixDet74

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold

namespace ComplexAnalyticNs118

open FormalMultilinearSeries in
theorem complex_analytic_le_of_has_sum_lem {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) :
    1 ≤ (ofScalars ℂ c).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  lift r to NNReal using hr.ne_top
  have hq : ‖((r : ℝ) : ℂ)‖ < 1 := by simpa using hr
  have polynomial_rings_eq_lem_1442 : ((r : ℝ) : ℂ) ≠ 0 := by simpa using hr0
  let τ : ℍ := ⟨Function.Periodic.invQParam 1 (r : ℝ),
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq polynomial_rings_eq_lem_1442⟩
  have hτ : Function.Periodic.qParam 1 (τ : ℂ) = ((r : ℝ) : ℂ) :=
    Function.Periodic.qParam_right_inv one_ne_zero polynomial_rings_eq_lem_1442
  have hs := (hf τ).summable.norm
  rw [hτ] at hs
  apply le_radius_of_summable
  simpa [norm_mul, mul_comm, mul_left_comm, mul_assoc] using hs

open FormalMultilinearSeries in
theorem complex_analytic_prop_of_has_sum_lem {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) :
    HasFPowerSeriesOnBall (ofScalarsSum c) (ofScalars ℂ c) 0 1 :=
  ((ofScalars ℂ c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le (complex_analytic_le_of_has_sum_lem hf))).mono zero_lt_one
    (complex_analytic_le_of_has_sum_lem hf)

open FormalMultilinearSeries in
theorem complex_analytic_eq_of_has_sum_lem_2 {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) (τ : ℍ) :
    ofScalarsSum c (Function.Periodic.qParam 1 τ) = f τ := by
  rw [ofScalars_sum_eq]
  simpa [smul_eq_mul] using (hf τ).tsum_eq

open FormalMultilinearSeries in
theorem complex_analytic_eq_of_has_sum_lem {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) (n : ℕ) :
    iteratedDeriv n (ofScalarsSum c) 0 / n.factorial = c n := by
  have h1 := (complex_analytic_prop_of_has_sum_lem hf).hasFPowerSeriesAt
  have h2 := h1.analyticAt.hasFPowerSeriesAt
  simpa using congr_arg (fun p ↦ FormalMultilinearSeries.coeff p n)
    (h2.eq_formalMultilinearSeries h1)

theorem coeff_abs_ne_zero_lem_2 {φ ψ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (hψ : AnalyticAt ℂ ψ 0) :
    PowerSeries.mk (fun n ↦ iteratedDeriv n (φ * ψ) 0 / n.factorial) =
      PowerSeries.mk (fun n ↦ iteratedDeriv n φ 0 / n.factorial) *
        PowerSeries.mk (fun n ↦ iteratedDeriv n ψ 0 / n.factorial) := by
  ext n
  simp only [PowerSeries.coeff_mk, iteratedDeriv_mul hφ.contDiffAt hψ.contDiffAt,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

open FormalMultilinearSeries in
theorem complex_analytic_prop_of_has_sum_lem_2 {b g : ℕ → ℤ} {f e : ℍ → ℂ} (hg0 : g 0 = 1)
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ (b n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ))
    (he : ∀ τ : ℍ, HasSum (fun n ↦ (g n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (e τ)) :
    IsHasSumEventuallyPred fun τ ↦ f τ / e τ := by
  set F := ofScalarsSum (E := ℂ) fun n ↦ (b n : ℂ)
  set G := ofScalarsSum (E := ℂ) fun n ↦ (g n : ℂ)
  have hF := complex_analytic_prop_of_has_sum_lem hf
  have hG := complex_analytic_prop_of_has_sum_lem he
  have hF0 : AnalyticAt ℂ F 0 := hF.analyticAt
  have h_ne_zero_hyp_1506 : AnalyticAt ℂ G 0 := hG.analyticAt
  have h_step_hyp_8710 : G 0 = 1 := by
    have h0 := complex_analytic_eq_of_has_sum_lem he 0
    rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hg0, Int.cast_one] at h0
    exact h0
  have h_nonempty_hyp_28 : G 0 ≠ 0 := by rw [h_step_hyp_8710]; exact one_ne_zero
  have hu0 : AnalyticAt ℂ (F / G) 0 := hF0.div h_ne_zero_hyp_1506 h_nonempty_hyp_28
  let MatrixLinearNs1892 : PowerSeries ℤ := PowerSeries.mk b
  let CombinatoricsGraphNs1094 : PowerSeries ℤ := PowerSeries.mk g
  have h_step_hyp_11094 : CombinatoricsGraphNs1094 * CombinatoricsGraphNs1094.invOfUnit 1 = 1 := PowerSeries.mul_invOfUnit _ _ (by simp [CombinatoricsGraphNs1094, hg0])
  let A := PowerSeries.mk fun n ↦ iteratedDeriv n (F / G) 0 / n.factorial
  have hmul : F / G * G =ᶠ[nhds 0] F := by
    filter_upwards [h_ne_zero_hyp_1506.continuousAt.eventually_ne h_nonempty_hyp_28] with q hq
    simp [div_mul_cancel₀ _ hq]
  have h_step_hyp_47898 : PowerSeries.map (Int.castRingHom ℂ) MatrixLinearNs1892 =
      PowerSeries.mk fun n ↦ iteratedDeriv n (F / G * G) 0 / n.factorial := by
    ext n
    simp only [MatrixLinearNs1892, PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
    rw [hmul.iteratedDeriv_eq n]
    exact (complex_analytic_eq_of_has_sum_lem hf n).symm
  have h_step_hyp_19572 : PowerSeries.map (Int.castRingHom ℂ) CombinatoricsGraphNs1094 =
      PowerSeries.mk fun n ↦ iteratedDeriv n G 0 / n.factorial := by
    ext n
    simp only [CombinatoricsGraphNs1094, PowerSeries.coeff_map, PowerSeries.coeff_mk, eq_intCast]
    exact (complex_analytic_eq_of_has_sum_lem he n).symm
  have hBA : PowerSeries.map (Int.castRingHom ℂ) MatrixLinearNs1892 =
      A * PowerSeries.map (Int.castRingHom ℂ) CombinatoricsGraphNs1094 := by
    rw [h_step_hyp_47898, h_step_hyp_19572, coeff_abs_ne_zero_lem_2 hu0 h_ne_zero_hyp_1506]
  have hA : A = PowerSeries.map (Int.castRingHom ℂ) (MatrixLinearNs1892 * CombinatoricsGraphNs1094.invOfUnit 1) := by
    rw [map_mul, hBA, mul_assoc, ← map_mul, h_step_hyp_11094, map_one, mul_one]
  refine ⟨F / G, fun n ↦ PowerSeries.coeff n (MatrixLinearNs1892 * CombinatoricsGraphNs1094.invOfUnit 1), ?_, fun τ ↦ ?_, ?_⟩
  · have hball : Metric.ball (0 : ℂ) 1 ⊆ Metric.eball 0 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one]
    exact (show AnalyticOnNhd ℂ F (Metric.ball 0 1) from
      fun z hz ↦ hF.analyticAt_of_mem (hball hz)).meromorphicOn.div
      (show AnalyticOnNhd ℂ G (Metric.ball 0 1) from
        fun z hz ↦ hG.analyticAt_of_mem (hball hz)).meromorphicOn
  · simp [complex_analytic_eq_of_has_sum_lem_2 hf, complex_analytic_eq_of_has_sum_lem_2 he, F, G]
  · filter_upwards [hu0.hasFPowerSeriesAt.eventually_hasSum] with q hq
    have hc : ∀ n, iteratedDeriv n (F / G) 0 / n.factorial =
        ((PowerSeries.coeff n (MatrixLinearNs1892 * CombinatoricsGraphNs1094.invOfUnit 1) : ℤ) : ℂ) := fun n ↦ by
      have h := congr_arg (PowerSeries.coeff n) hA
      rw [PowerSeries.coeff_map] at h
      simpa [A] using h
    simpa [ofScalars_apply_eq, hc, mul_comm] using hq

theorem abs_eq_zero_lem_170 {f : ℍ → ℂ} (hf : MDiff f) (coeff_ne_zero_of_val_lem : ∃ τ, f τ ≠ 0) :
    {τ | f τ = 0}.Countable := by
  have han : AnalyticOnNhd ℂ (f ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet
  rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_halfSpace_im_gt 0).isPreconnected with h | h
  · obtain ⟨τ, hτ⟩ := coeff_ne_zero_of_val_lem
    exact absurd (by simpa using h τ.im_pos) hτ
  · have hc : ({z | (f ∘ ofComplex) z = 0} ∩ {z : ℂ | 0 < z.im}).Countable :=
      (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
        (isDiscrete_of_codiscreteWithin h)
    refine (hc.preimage UpperHalfPlane.coe_injective).mono fun τ hτ ↦ ?_
    exact ⟨by simpa using hτ, τ.im_pos⟩

theorem core_arithmetic_prop_of_has_sum_lem_6 {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ)) : MDiff f := by
  have hF := complex_analytic_prop_of_has_sum_lem hf
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f := fun z ↦ FormalMultilinearSeries.ofScalarsSum c
    (Function.Periodic.qParam 1 z)) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hq : ‖Function.Periodic.qParam 1 z‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos hz
    have hq' : Function.Periodic.qParam 1 z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one]
      simpa using hq
    refine ((hF.analyticAt_of_mem hq').differentiableAt.comp z ?_).differentiableWithinAt
    unfold Function.Periodic.qParam
    fun_prop
  · simpa [ofComplex_apply_of_im_pos hz] using
      (complex_analytic_eq_of_has_sum_lem_2 hf ⟨z, hz⟩).symm

theorem complex_analytic_dvd_lem_2 (f e : ℍ → ℂ) (γ : SL(2, ℤ)) (he : e ∣[(4 : ℤ)] γ = e) (τ : ℍ) :
    f (γ • τ) / e (γ • τ) = (f ∣[(4 : ℤ)] γ) τ / e τ := by
  have h := congr_fun he τ
  rw [ModularForm.SL_slash_apply] at h ⊢
  rw [← h, mul_div_mul_right _ _ (zpow_ne_zero _ (denom_ne_zero _ _))]

theorem has_sum_eq_zero_lem_2 (τ : ℍ) :
    HasSum (fun n ↦ ((if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ) : ℤ) : ℂ) *
      Function.Periodic.qParam 1 τ ^ n) (ModularForm.E₄ τ) := by
  set Γ := (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by simp [Γ]
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  convert ModularForm.hasSum_qExpansion ModularForm.E₄ one_pos hΓ τ using 3 with n
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) (by decide) n]
  split_ifs
  · simp
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
    push_cast
    norm_num

end ComplexAnalyticNs118

open ComplexAnalyticNs118 in
theorem complex_analytic_eq_lem_880 : ComplexAnalyticNs118 := by
  rintro ⟨κ, hκ, matrix_linear_eq_lem_5150⟩ hstab M hM
  obtain ⟨b, hb⟩ := matrix_linear_eq_lem_5150 M hM
  set core_arithmetic_le_lem_5014 := sumDef_166 M
  have h_ne_zero_hyp_986 : ∀ γ : SL(2, ℤ), ⇑ModularForm.E₄ ∣[(4 : ℤ)] γ = ModularForm.E₄ := fun γ ↦ by
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn ModularForm.E₄ _ ⟨γ, rfl⟩
  have supp_deg_mem_lem : ∀ (γ : SL(2, ℤ)) (τ : ℍ), κ * core_arithmetic_le_lem_5014 (γ • τ) / ModularForm.E₄ (γ • τ) =
      κ * (core_arithmetic_le_lem_5014 ∣[(4 : ℤ)] γ) τ / ModularForm.E₄ τ := fun γ τ ↦ by
    rw [complex_analytic_dvd_lem_2 (fun τ ↦ κ * core_arithmetic_le_lem_5014 τ) _ γ (h_ne_zero_hyp_986 γ) τ]
    simp [ModularForm.SL_slash_apply, mul_assoc]
  have h_mem_hyp_2276 : MDiff core_arithmetic_le_lem_5014 := by
    have h := (mdifferentiable_const (c := κ⁻¹)).mul (core_arithmetic_prop_of_has_sum_lem_6 hb)
    convert h using 1
    funext τ
    simp [hκ]
  refine ⟨fun τ ↦ κ * core_arithmetic_le_lem_5014 τ / ModularForm.E₄ τ,
    complex_analytic_prop_of_has_sum_lem_2 (by simp) hb has_sum_eq_zero_lem_2, fun γ hγ τ ↦ ?_, fun γ hγ hγ' ↦ ?_⟩
  · have hγs : core_arithmetic_le_lem_5014 ∣[(4 : ℤ)] γ = core_arithmetic_le_lem_5014 := (hstab M hM γ).mpr (Or.inl hγ)
    beta_reduce
    rw [supp_deg_mem_lem, hγs]
  · have coeff_ne_zero_of_val_lem : core_arithmetic_le_lem_5014 ∣[(4 : ℤ)] γ ≠ core_arithmetic_le_lem_5014 := fun h ↦ ((hstab M hM γ).mp h).elim hγ hγ'
    have h₁ := abs_eq_zero_lem_170 (ModularFormClass.holo ModularForm.E₄) (by
      by_contra! h
      exact EisensteinSeries.E_ne_zero (k := 4) (by norm_num) (by decide)
        (ModularForm.ext h))
    have h₂ := abs_eq_zero_lem_170 (f := core_arithmetic_le_lem_5014 ∣[(4 : ℤ)] γ - core_arithmetic_le_lem_5014)
      ((show MDiff (core_arithmetic_le_lem_5014 ∣[(4 : ℤ)] γ) by
        rw [ModularForm.SL_slash]; exact h_mem_hyp_2276.slash _ _).sub h_mem_hyp_2276) (by
        by_contra! h
        exact coeff_ne_zero_of_val_lem (funext fun τ ↦ sub_eq_zero.mp (h τ)))
    refine (h₁.union h₂).mono fun τ hτ ↦ ?_
    by_cases h0 : ModularForm.E₄ τ = 0
    · exact Or.inl h0
    · refine Or.inr (sub_eq_zero.mpr ?_)
      have hτ' : κ * (core_arithmetic_le_lem_5014 ∣[(4 : ℤ)] γ) τ / ModularForm.E₄ τ = κ * core_arithmetic_le_lem_5014 τ / ModularForm.E₄ τ := by
        simpa only [Set.mem_ofPred_eq, supp_deg_mem_lem] using hτ
      exact mul_left_cancel₀ hκ ((div_left_inj' h0).mp hτ')

end Corollaries
