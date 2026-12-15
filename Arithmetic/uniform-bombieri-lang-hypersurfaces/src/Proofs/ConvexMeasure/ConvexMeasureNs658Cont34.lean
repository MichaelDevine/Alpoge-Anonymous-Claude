import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs658

variable {n : ℕ}

private def contDef_34 (u : Space2 n) : (Space2 n →L[ℝ] Space2 n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ u).comp (ContinuousLinearMap.apply ℝ (Space2 n →L[ℝ] ℝ) u)

private def derivSumDef_4 : (Space2 n →L[ℝ] Space2 n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (4 : ℝ)⁻¹ • ∑ j, (contDef_34 (convexMeasureDef_898 j) + contDef_34 (I • convexMeasureDef_898 j))

private theorem deriv_eq_lem_192 (f : Space2 n → ℝ) (y : Space2 n) :
    sumDef_464 f y = derivSumDef_4 (fderiv ℝ (fderiv ℝ f) y) := by
  have h : ∀ j, derivDef_60 f y (convexMeasureDef_898 j) = (fderiv ℝ (fderiv ℝ f) y (convexMeasureDef_898 j) (convexMeasureDef_898 j) +
      fderiv ℝ (fderiv ℝ f) y (I • convexMeasureDef_898 j) (I • convexMeasureDef_898 j)) / 4 := fun j => rfl
  simp only [sumDef_464, h, derivSumDef_4, FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add,
    Pi.smul_apply, Finset.sum_apply, Pi.add_apply, contDef_34, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem cont_eq_of_supp_lem_4 {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ρ : Space2 n → ℝ} (h_mem_hyp_3336 : Continuous ρ) {K : Space2 n → H} {W : Set (Space2 n)} (hW : IsOpen W)
    (hK : ContinuousOn K W) {x : Space2 n} {s : ℝ} (hx : ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ W) :
    Continuous (fun ζ => ρ ζ • K (x + s • ζ)) := by
  apply continuous_of_tsupport
  intro ζ hζ
  have hζ' : ζ ∈ tsupport ρ := tsupport_smul_subset_left _ _ hζ
  apply ContinuousAt.smul h_mem_hyp_3336.continuousAt
  exact ContinuousAt.comp (f := fun ζ => x + s • ζ) (g := K)
    (hK.continuousAt (hW.mem_nhds (hx ζ hζ'))) (by fun_prop)

private theorem deriv_integral_eq_of_cont_supp_lem {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ρ : Space2 n → ℝ} (h_mem_hyp_3336 : Continuous ρ) (h_step_hyp_22572 : HasCompactSupport ρ) {G : Space2 n → F}
    {W : Set (Space2 n)} (hW : IsOpen W) (hG : ContDiffOn ℝ 1 G W) {s δ : ℝ} {z : Space2 n} (hδ : 0 < δ)
    (hsub : ∀ x ∈ closedBall z δ, ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ W) :
    HasFDerivAt (fun x => ∫ ζ, ρ ζ • G (x + s • ζ)) (∫ ζ, ρ ζ • fderiv ℝ G (z + s • ζ)) z := by
  have hKc : IsCompact (tsupport ρ) := h_step_hyp_22572
  have hLc : IsCompact ((fun p : Space2 n × Space2 n => p.1 + s • p.2) '' (closedBall z δ ×ˢ tsupport ρ)) :=
    ((isCompact_closedBall z δ).prod hKc).image (by fun_prop)
  have coreArithmeticDef_2040 : (fun p : Space2 n × Space2 n => p.1 + s • p.2) '' (closedBall z δ ×ˢ tsupport ρ) ⊆ W := by
    rintro _ ⟨⟨x, ζ⟩, ⟨hx, hζ⟩, rfl⟩
    exact hsub x hx ζ hζ
  have hG' : ContinuousOn (fderiv ℝ G) W := hG.continuousOn_fderiv_of_isOpen hW le_rfl
  obtain ⟨B, hB⟩ := hLc.exists_bound_of_continuousOn (hG'.mono coreArithmeticDef_2040)
  have hdiff : ∀ y ∈ W, HasFDerivAt G (fderiv ℝ G y) y := fun y hy =>
    (((hG.differentiableOn one_ne_zero) y hy).differentiableAt (hW.mem_nhds hy)).hasFDerivAt
  have hz : ∀ ζ ∈ tsupport ρ, z + s • ζ ∈ W := fun ζ hζ => hsub z (mem_closedBall_self hδ.le) ζ hζ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball z δ) (bound := fun ζ => ‖ρ ζ‖ * B)
    (F' := fun x ζ => ρ ζ • fderiv ℝ G (x + s • ζ)) (ball_mem_nhds z hδ) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds z hδ] with x hx
    exact (cont_eq_of_supp_lem_4 h_mem_hyp_3336 hW hG.continuousOn
      (fun ζ hζ => hsub x (ball_subset_closedBall hx) ζ hζ)).aestronglyMeasurable
  · exact (cont_eq_of_supp_lem_4 h_mem_hyp_3336 hW hG.continuousOn hz).integrable_of_hasCompactSupport
      (h_step_hyp_22572.smul_right (f' := fun ζ => G (z + s • ζ)))
  · exact (cont_eq_of_supp_lem_4 h_mem_hyp_3336 hW hG' hz).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun ζ x hx => ?_)
    rw [norm_smul]
    by_cases hζ : ζ ∈ tsupport ρ
    · exact mul_le_mul_of_nonneg_left (hB _ ⟨(x, ζ), ⟨ball_subset_closedBall hx, hζ⟩, rfl⟩) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hζ]
      simp
  · exact (h_mem_hyp_3336.integrable_of_hasCompactSupport h_step_hyp_22572).norm.mul_const B
  · refine Filter.Eventually.of_forall (fun ζ x hx => ?_)
    by_cases hζ : ζ ∈ tsupport ρ
    · have h1 := (hdiff _ (hsub x (ball_subset_closedBall hx) ζ hζ)).comp x
        ((hasFDerivAt_id x).add_const (s • ζ))
      have h2 := h1.const_smul (ρ ζ)
      rw [ContinuousLinearMap.comp_id] at h2
      exact h2
    · have h0 : ρ ζ = 0 := image_eq_zero_of_notMem_tsupport hζ
      simp only [h0, zero_smul]
      exact hasFDerivAt_const _ _

theorem cont_prop_lem_62 {n : ℕ} {v : Space2 n → ℝ} {U : Set (Space2 n)} (hU : IsOpen U)
    (core_arithmetic_eq_lem_15176 : ∀ x ∈ U, ContDiffAt ℝ 2 v x) : ContinuousOn (sumDef_464 v) U := by
  have matrix_linear_eq_lem_4296 : ContDiffOn ℝ 2 v U := fun x hx => (core_arithmetic_eq_lem_15176 x hx).contDiffWithinAt
  have h : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
    (matrix_linear_eq_lem_4296.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  have : sumDef_464 v = fun y => derivSumDef_4 (fderiv ℝ (fderiv ℝ v) y) := funext (deriv_eq_lem_192 v)
  rw [this]
  exact derivSumDef_4.continuous.comp_continuousOn h

private theorem integrable_supp_eq_lem_2 {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) : HasCompactSupport ρ :=
  (isCompact_closedBall (0 : Space2 n) 1).of_isClosed_subset (isClosed_tsupport ρ)
    (hρ.2.2.1.trans ball_subset_closedBall)

theorem convex_measure_eq_lem_3844 {n : ℕ} {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) {v : Space2 n → ℝ} {z : Space2 n}
    {s : ℝ} (hs : 0 < s) (core_arithmetic_eq_lem_15176 : ∀ x ∈ ball z s, ContDiffAt ℝ 2 v x) :
    sumDef_464 (integralDef_14 ρ s v) z = integralDef_14 ρ s (sumDef_464 v) z := by
  have h_mem_hyp_3336 : Continuous ρ := hρ.1.continuous
  have h_step_hyp_22572 : HasCompactSupport ρ := integrable_supp_eq_lem_2 hρ
  obtain ⟨r', h_lt_hyp_86, hr'⟩ := exists_lt_subset_ball (isClosed_tsupport ρ) hρ.2.2.1
  set δ := s * (1 - r') / 2 with h_step_hyp_59250
  have hδ : 0 < δ := by
    have : 0 < 1 - r' := by linarith
    positivity
  have h_mem_hyp_804 : ∀ x ∈ closedBall z (2 * δ), ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ ball z s := by
    intro x hx ζ hζ
    have h1 : ‖ζ‖ < r' := mem_ball_zero_iff.mp (hr' hζ)
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_eq_norm]
    calc ‖x + s • ζ - z‖ = ‖(x - z) + s • ζ‖ := by congr 1; abel
      _ ≤ ‖x - z‖ + ‖s • ζ‖ := norm_add_le _ _
      _ = ‖x - z‖ + s * ‖ζ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      _ < s := by nlinarith
  have matrix_linear_eq_lem_4296 : ContDiffOn ℝ 2 v (ball z s) := fun x hx => (core_arithmetic_eq_lem_15176 x hx).contDiffWithinAt
  have hv1 : ContDiffOn ℝ 1 v (ball z s) := matrix_linear_eq_lem_4296.of_le (by norm_num)
  have h_step_hyp_43102 : ContDiffOn ℝ 1 (fderiv ℝ v) (ball z s) := matrix_linear_eq_lem_4296.fderiv_of_isOpen isOpen_ball (by norm_num)
  have h_eq_hyp_6100 : ∀ x ∈ ball z δ,
      HasFDerivAt (integralDef_14 ρ s v) (∫ ζ, ρ ζ • fderiv ℝ v (x + s • ζ)) x := by
    intro x hx
    refine deriv_integral_eq_of_cont_supp_lem h_mem_hyp_3336 h_step_hyp_22572 isOpen_ball hv1 hδ (z := x) (fun x' hx' ζ hζ => h_mem_hyp_804 x' ?_ ζ hζ)
    rw [mem_closedBall] at hx' ⊢
    have := dist_triangle x' x z
    rw [mem_ball] at hx
    linarith
  have hfd : fderiv ℝ (integralDef_14 ρ s v) =ᶠ[𝓝 z] fun x => ∫ ζ, ρ ζ • fderiv ℝ v (x + s • ζ) := by
    filter_upwards [ball_mem_nhds z hδ] with x hx using (h_eq_hyp_6100 x hx).fderiv
  have h_mem_hyp_2252 := deriv_integral_eq_of_cont_supp_lem h_mem_hyp_3336 h_step_hyp_22572 isOpen_ball h_step_hyp_43102 hδ (z := z)
    (fun x' hx' ζ hζ => h_mem_hyp_804 x' (closedBall_subset_closedBall (by linarith) hx') ζ hζ)
  have h2 : fderiv ℝ (fderiv ℝ (integralDef_14 ρ s v)) z =
      ∫ ζ, ρ ζ • fderiv ℝ (fderiv ℝ v) (z + s • ζ) := by
    rw [hfd.fderiv_eq]
    exact h_mem_hyp_2252.fderiv
  have val_fld_5152 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (ball z s) :=
    h_step_hyp_43102.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hint : Integrable (fun ζ => ρ ζ • fderiv ℝ (fderiv ℝ v) (z + s • ζ)) :=
    (cont_eq_of_supp_lem_4 h_mem_hyp_3336 isOpen_ball val_fld_5152
      (fun ζ hζ => h_mem_hyp_804 z (mem_closedBall_self (by linarith)) ζ hζ)).integrable_of_hasCompactSupport
      (h_step_hyp_22572.smul_right (f' := fun ζ => fderiv ℝ (fderiv ℝ v) (z + s • ζ)))
  rw [deriv_eq_lem_192, h2, ← derivSumDef_4.integral_comp_comm hint]
  simp only [map_smul, ← deriv_eq_lem_192, smul_eq_mul]
  rfl

private theorem integral_eq_lem_106 (g : Space2 n → ENNReal) (z : Space2 n) {s : ℝ} (hs : 0 < s) :
    volume (ball z s) * ∫⁻ ζ in ball (0 : Space2 n) 1, g (z + s • ζ) =
      volume (ball (0 : Space2 n) 1) * ∫⁻ x in ball z s, g x := by
  set T : Space2 n → Space2 n := fun ζ => z + s • ζ with h_step_hyp_60652
  have hT : MeasurableEmbedding T :=
    ((MeasurableEquiv.smul₀ s hs.ne').trans (MeasurableEquiv.addLeft z)).measurableEmbedding
  set c := ENNReal.ofReal |(s ^ Module.finrank ℝ (Space2 n))⁻¹|
  have mvpoly_poly_coeff_eq_lem_106 : Measure.map T volume = c • volume := by
    have : T = (fun x => z + x) ∘ (fun ζ => s • ζ) := rfl
    rw [this, ← Measure.map_map (measurable_const_add z) (measurable_const_smul s),
      Measure.map_addHaar_smul volume hs.ne', Measure.map_smul, (measurePreserving_add_left volume z).map_eq]
    exact (measurable_const_add z).aemeasurable
  have hpre : T ⁻¹' ball z s = ball 0 1 := by
    ext ζ
    simp only [T, mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs]
    exact mul_lt_iff_lt_one_right hs
  have hI : ∫⁻ ζ in ball (0 : Space2 n) 1, g (z + s • ζ) = c * ∫⁻ x in ball z s, g x := by
    rw [← hpre, ← hT.lintegral_map, ← hT.restrict_map, mvpoly_poly_coeff_eq_lem_106, Measure.restrict_smul, lintegral_smul_measure]
    rfl
  have hV : volume (ball (0 : Space2 n) 1) = c * volume (ball z s) := by
    rw [← hpre, ← hT.map_apply, mvpoly_poly_coeff_eq_lem_106]
    rfl
  rw [hI, hV]
  ring

theorem integral_ne_lem {n : ℕ} {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (v : Space2 n → ℝ) (z : Space2 n) (s : ℝ), 0 < s →
      (∀ x ∈ ball z s, ContDiffAt ℝ 2 v x) → (∀ x ∈ ball z s, 0 ≤ sumDef_464 v x) →
        ENNReal.ofReal (sumDef_464 (integralDef_14 ρ s v) z) * volume (ball z s) ≤
          C * ∫⁻ x in ball z s, ENNReal.ofReal (sumDef_464 v x) := by
  have h_mem_hyp_3336 : Continuous ρ := hρ.1.continuous
  have h_step_hyp_22572 : HasCompactSupport ρ := integrable_supp_eq_lem_2 hρ
  obtain ⟨M, hM⟩ := h_mem_hyp_3336.bounded_above_of_compact_support h_step_hyp_22572
  refine ⟨ENNReal.ofReal M * volume (ball (0 : Space2 n) 1),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne, ?_⟩
  intro v z s hs core_arithmetic_eq_lem_15176 matrix_linear_mem_lem_1702
  rw [convex_measure_eq_lem_3844 hρ hs core_arithmetic_eq_lem_15176]
  have hsupp : ∀ ζ ∈ tsupport ρ, z + s • ζ ∈ ball z s := by
    intro ζ hζ
    have h1 : ζ ∈ ball (0 : Space2 n) 1 := hρ.2.2.1 hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    rw [mem_ball_zero_iff] at h1
    nlinarith [norm_nonneg ζ]
  have core_arithmetic_prop_lem_2620 : ∀ ζ, ρ ζ ≠ 0 → ζ ∈ ball (0 : Space2 n) 1 ∧ z + s • ζ ∈ ball z s := fun ζ hζ =>
    ⟨hρ.2.2.1 (subset_tsupport _ hζ), hsupp ζ (subset_tsupport _ hζ)⟩
  have hnn : ∀ ζ, 0 ≤ ρ ζ * sumDef_464 v (z + s • ζ) := by
    intro ζ
    by_cases hζ : ρ ζ = 0
    · simp [hζ]
    · exact mul_nonneg (hρ.2.1 ζ) (matrix_linear_mem_lem_1702 _ (core_arithmetic_prop_lem_2620 ζ hζ).2)
  have hcont : ContinuousOn (sumDef_464 v) (ball z s) := cont_prop_lem_62 isOpen_ball core_arithmetic_eq_lem_15176
  have hint : Integrable (fun ζ => ρ ζ * sumDef_464 v (z + s • ζ)) := by
    have := (cont_eq_of_supp_lem_4 h_mem_hyp_3336 isOpen_ball hcont hsupp).integrable_of_hasCompactSupport (μ := volume)
      (h_step_hyp_22572.smul_right (f' := fun ζ => sumDef_464 v (z + s • ζ)))
    simpa [smul_eq_mul] using this
  have artin_galois_eq_lem_6348 : ENNReal.ofReal (integralDef_14 ρ s (sumDef_464 v) z) ≤
      ENNReal.ofReal M * ∫⁻ ζ in ball (0 : Space2 n) 1, ENNReal.ofReal (sumDef_464 v (z + s • ζ)) := by
    rw [integralDef_14, ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun ζ => ?_
    by_cases hζ : ρ ζ = 0
    · simp [hζ]
    · obtain ⟨h1, h2⟩ := core_arithmetic_prop_lem_2620 ζ hζ
      rw [indicator_of_mem h1]
      have prop_fld_1538 : 0 ≤ M := (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hM ζ) |>.trans' (hρ.2.1 ζ)
      rw [← ENNReal.ofReal_mul prop_fld_1538]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (matrix_linear_mem_lem_1702 _ h2))
      exact (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hM ζ)
  calc ENNReal.ofReal (integralDef_14 ρ s (sumDef_464 v) z) * volume (ball z s)
      ≤ ENNReal.ofReal M * (∫⁻ ζ in ball (0 : Space2 n) 1, ENNReal.ofReal (sumDef_464 v (z + s • ζ))) *
          volume (ball z s) := by gcongr
    _ = ENNReal.ofReal M * (volume (ball z s) *
          ∫⁻ ζ in ball (0 : Space2 n) 1, ENNReal.ofReal (sumDef_464 v (z + s • ζ))) := by ring
    _ = ENNReal.ofReal M * volume (ball (0 : Space2 n) 1) *
          ∫⁻ x in ball z s, ENNReal.ofReal (sumDef_464 v x) := by
      rw [integral_eq_lem_106 (fun x => ENNReal.ofReal (sumDef_464 v x)) z hs]
      ring

end Arithmetic2.Hyperbolic.ConvexMeasureNs658
