import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1922

variable {n : ℕ}

private lemma convex_measure_eq_of_norm_lem {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun ζ : Space2 n => u • ζ) := by
  have h1 : MeasurePreserving (fun z : ℂ => u * z) := by
    let c : Circle := ⟨u, by simpa [Submonoid.unitSphere, mem_sphere_zero_iff_norm] using hu⟩
    convert LinearIsometryEquiv.measurePreserving (rotation c) using 1
    ext z
    rw [rotation_apply]
  exact measurePreserving_pi (fun _ => volume) (fun _ => volume) (fun _ => h1)

private lemma measurable_eq_of_norm_lem {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurableEmbedding (fun ζ : Space2 n => u • ζ) :=
  (Homeomorph.smulOfNeZero u (by rintro rfl; simp at hu)).isClosedEmbedding.measurableEmbedding

private lemma integral_eq_of_norm_lem_4 {u : ℂ} (hu : ‖u‖ = 1) (G : Space2 n → ENNReal) :
    ∫⁻ ζ, G (u • ζ) = ∫⁻ ζ, G ζ :=
  (convex_measure_eq_of_norm_lem hu).lintegral_comp_emb (measurable_eq_of_norm_lem hu) G

private lemma integral_eq_of_norm_lem_6 {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) {u : ℂ} (hu : ‖u‖ = 1)
    (F : Space2 n → ℝ) : ∫ ζ, ρ ζ * F (u • ζ) = ∫ ζ, ρ ζ * F ζ := by
  rw [← (convex_measure_eq_of_norm_lem hu).integral_comp (measurable_eq_of_norm_lem hu) (fun ζ => ρ ζ * F ζ)]
  congr 1
  ext ζ
  rw [hρ.2.2.2.2 u ζ hu]

private lemma cont_eq_of_supp_lem_2 {Y : Type*} [TopologicalSpace Y] {ρ G : Y → ℝ}
    (h_mem_hyp_3336 : Continuous ρ) (hG : ∀ p ∈ tsupport ρ, ContinuousAt G p) : Continuous fun p => ρ p * G p := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p ∈ tsupport ρ
  · exact h_mem_hyp_3336.continuousAt.mul (hG p hp)
  · have h1 : ∀ᶠ x in 𝓝 p, ρ x = 0 := notMem_tsupport_iff_eventuallyEq.1 hp
    have h2 : (fun _ => (0 : ℝ)) =ᶠ[𝓝 p] fun x => ρ x * G x := h1.mono fun x hx => by simp [hx]
    exact continuousAt_const.congr h2

open scoped ComplexOrder in
private lemma convex_measure_le_lem_1170 (hL : IsMatrixExistsPred148) {v : Space2 n → ℝ} {x : Space2 n}
    (core_arithmetic_eq_lem_15176 : ContDiffAt ℝ 2 v x) (hpos : ∀ u, 0 ≤ derivDef_60 v x u) (w : Space2 n) :
    derivDef_60 v x w ≤ sumDef_464 v x * matrixNormSumDef w := by
  obtain ⟨H, hH, hq⟩ := hL.1 n v x core_arithmetic_eq_lem_15176
  have h_lt_hyp_1972 : ∀ w, 0 ≤ (star w ⬝ᵥ H.mulVec w).re := fun w => by rw [← hq]; exact hpos w
  have matrix_linear_mem_lem_1702 : sumDef_464 v x = ∑ j, (H j j).re := by
    simp only [sumDef_464, hq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [convexMeasureDef_898, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hq, matrix_linear_mem_lem_1702]
  have h_step_hyp_36616 : H.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨hH, fun w => ?_⟩
    refine Complex.nonneg_iff.2 ⟨h_lt_hyp_1972 w, ?_⟩
    exact (Complex.conj_eq_iff_im.1 (hH.star_dotProduct_mulVec_comm w w)).symm
  obtain ⟨m, a, h_analytic_hyp_18⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 h_step_hyp_36616
  subst h_analytic_hyp_18
  have e1 : star w ⬝ᵥ (∑ i, Matrix.vecMulVec (a i) (star (a i))).mulVec w =
      ∑ i, (star (a i) ⬝ᵥ w) * star (star (a i) ⬝ᵥ w) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
    congr 1
    simp [dotProduct, mul_comm]
  have matrix_linear_eq_lem_9940 : ∀ c : ℂ, (c * star c).re = ‖c‖ ^ 2 := fun c => by
    rw [show star c = (starRingEnd ℂ) c from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have e2 : ∀ j, ((∑ i, Matrix.vecMulVec (a i) (star (a i))) j j).re = ∑ i, ‖a i j‖ ^ 2 := by
    intro j
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Complex.re_sum, matrix_linear_eq_lem_9940]
  have hcs : ∀ i, ‖star (a i) ⬝ᵥ w‖ ^ 2 ≤ (∑ j, ‖a i j‖ ^ 2) * matrixNormSumDef w := by
    intro i
    have h1 : ‖star (a i) ⬝ᵥ w‖ ≤ ∑ j, ‖a i j‖ * ‖w j‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [norm_mul, Pi.star_apply, norm_star]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a i j‖) (fun j => ‖w j‖)
    calc ‖star (a i) ⬝ᵥ w‖ ^ 2 ≤ (∑ j, ‖a i j‖ * ‖w j‖) ^ 2 := by gcongr
      _ ≤ _ := h2
  rw [e1, Complex.re_sum]
  simp_rw [e2, matrix_linear_eq_lem_9940]
  rw [Finset.sum_comm, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hcs i

private lemma integrable_log_norm_eq_lem_2 (hL : IsMatrixExistsPred148) (hG : IsLogNormIntegralMemPred) :
    IntegrableOn (fun z : ℂ => -Real.log ‖z‖) (ball 0 1) ∧
      ∫ z in ball (0 : ℂ) 1, -Real.log ‖z‖ = Real.pi / 2 := by
  let g : ℂ → Space2 1 := fun t _ => t
  have h_ideal_mem_hyp_64 : g = ⇑(ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ) := rfl
  have hgA : ∀ t, AnalyticAt ℂ g t := fun t => by rw [h_ideal_mem_hyp_64]; exact ContinuousLinearMap.analyticAt _ t
  have hg' : ∀ t, fderiv ℂ g t 1 = fun _ => 1 := fun t => by rw [h_ideal_mem_hyp_64, ContinuousLinearMap.fderiv]; rfl
  have h_eq_hyp_9244 : ContDiff ℝ 2 g := contDiff_pi.2 fun _ => contDiff_id
  have h_step_hyp_41780 : ContDiff ℝ 2 (matrixNormSumDef : Space2 1 → ℝ) := by
    unfold matrixNormSumDef
    exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hu : ∀ t, (matrixNormSumDef ∘ g) t = ‖t‖ ^ 2 := fun t => by simp [matrixNormSumDef, g]
  have h_le_hyp_790 : ∀ t, derivDef_60 (matrixNormSumDef ∘ g) t 1 = 1 := fun t => by
    rw [hL.2.1 ℂ (Space2 1) matrixNormSumDef g t 1 h_step_hyp_41780.contDiffAt (hgA t), hg' t, (hL.2.2.2 1 (g t) _).1]
    simp [matrixNormSumDef]
  have matrix_eq_zero_lem_168 := hG.1 (matrixNormSumDef ∘ g) fun z _ => (h_step_hyp_41780.comp h_eq_hyp_9244).contDiffAt
  have hca : Real.circleAverage (matrixNormSumDef ∘ g) 0 1 = 1 := by
    refine Real.circleAverage_const_on_circle fun z hz => ?_
    rw [hu]
    simp only [abs_one, mem_sphere_zero_iff_norm] at hz
    simp [hz]
  have h0 : (matrixNormSumDef ∘ g) 0 = 0 := by rw [hu]; simp
  simp only [h_le_hyp_790, mul_one, hca, h0, sub_zero] at matrix_eq_zero_lem_168
  have coeff_ne_zero_of_val_lem : ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * -Real.log ‖z‖ ≠ 0 := by rw [← matrix_eq_zero_lem_168]; norm_num
  have hint := Integrable.of_integral_ne_zero coeff_ne_zero_of_val_lem
  rw [integral_const_mul] at matrix_eq_zero_lem_168
  refine ⟨?_, ?_⟩
  · have := hint.const_mul (Real.pi / 2)
    refine this.congr (ae_of_all _ fun z => ?_)
    field_simp
  · field_simp at matrix_eq_zero_lem_168 ⊢
    linarith

private lemma cont_eq_of_analytic_lem {v : Space2 n → ℝ} {U : Set (Space2 n)} (hU : IsOpen U)
    (core_arithmetic_eq_lem_15176 : ∀ x ∈ U, ContDiffAt ℝ 2 v x) (w : Space2 n) : ContinuousOn (fun x => derivDef_60 v x w) U := by
  have h2 : ContDiffOn ℝ 2 v U := fun x hx => (core_arithmetic_eq_lem_15176 x hx).contDiffWithinAt
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := h2.fderiv_of_isOpen hU (by norm_num)
  have h0 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U := h1.continuousOn_fderiv_of_isOpen hU le_rfl
  unfold derivDef_60
  exact (((h0.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h0.clm_apply continuousOn_const).clm_apply continuousOn_const)).div_const 4

private lemma measurable_deriv_lt_lem (v : Space2 n → ℝ) (w : Space2 n) : Measurable fun x => derivDef_60 v x w := by
  unfold derivDef_60
  exact ((((measurable_fderiv_apply_const ℝ (fderiv ℝ v) w).apply_continuousLinearMap w)).add
    ((measurable_fderiv_apply_const ℝ (fderiv ℝ v) (I • w)).apply_continuousLinearMap (I • w))).div_const 4

private lemma log_norm_integral_eq_lem_2 (hL : IsMatrixExistsPred148) (hG : IsLogNormIntegralMemPred) {v : Space2 n → ℝ} {y ζ : Space2 n}
    {s : ℝ} (hs : 0 < s) (core_arithmetic_eq_lem_15176 : ∀ z ∈ ball y s, ContDiffAt ℝ 2 v z) (hζ : ζ ∈ ball (0 : Space2 n) 1) :
    Real.circleAverage (fun t : ℂ => v (y + t • (s • ζ))) 0 1 - v y =
      ∫ t in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖t‖) * derivDef_60 v (y + t • (s • ζ)) (s • ζ) := by
  set g : ℂ → Space2 n := fun t => y + t • (s • ζ) with hg
  have hgd : ∀ t, HasFDerivAt g ((ContinuousLinearMap.id ℂ ℂ).smulRight (s • ζ)) t := fun t =>
    ((hasFDerivAt_id t).smul_const (s • ζ)).const_add y
  have hgA : ∀ t, AnalyticAt ℂ g t := fun t => by
    rw [hg]
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hg' : ∀ t, fderiv ℂ g t 1 = s • ζ := fun t => by rw [(hgd t).fderiv]; simp
  have hmem : ∀ t ∈ closedBall (0 : ℂ) 1, g t ∈ ball y s := by
    intro t ht
    rw [hg, mem_ball, dist_self_add_left, norm_smul, norm_smul, Real.norm_of_nonneg hs.le]
    rw [mem_closedBall, dist_zero_right] at ht
    rw [mem_ball, dist_zero_right] at hζ
    calc ‖t‖ * (s * ‖ζ‖) ≤ 1 * (s * ‖ζ‖) := by gcongr
      _ < s := by rw [one_mul]; exact mul_lt_of_lt_one_right hs hζ
  have h_step_hyp_11082 : ∀ t ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (v ∘ g) t := fun t ht =>
    (core_arithmetic_eq_lem_15176 _ (hmem t ht)).comp t ((hgA t).contDiffAt.restrict_scalars ℝ)
  have h := hG.1 (v ∘ g) h_step_hyp_11082
  have h0 : (v ∘ g) 0 = v y := by simp [hg]
  rw [h0] at h
  refine h.trans (setIntegral_congr_fun measurableSet_ball fun t ht => ?_)
  rw [hL.2.1 ℂ (Space2 n) v g t 1 (core_arithmetic_eq_lem_15176 _ (hmem t (ball_subset_closedBall ht))) (hgA t), hg' t]

private lemma integrable_integral_eq_of_cont_lem {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) {v : Space2 n → ℝ} {y : Space2 n} {s : ℝ}
    (hs : 0 < s) (core_arithmetic_eq_lem_15176 : ContinuousOn v (ball y s)) :
    Integrable (fun ζ => ρ ζ * (Real.circleAverage (fun t : ℂ => v (y + t • (s • ζ))) 0 1 - v y)) ∧
    integralDef_14 ρ s v y - v y =
      ∫ ζ, ρ ζ * (Real.circleAverage (fun t : ℂ => v (y + t • (s • ζ))) 0 1 - v y) := by
  have h_mem_hyp_3336 : Continuous ρ := hρ.1.continuous
  have hsupp : tsupport ρ ⊆ ball (0 : Space2 n) 1 := hρ.2.2.1
  have h_step_hyp_22572 : HasCompactSupport ρ :=
    (isCompact_closedBall (0 : Space2 n) 1).of_isClosed_subset (isClosed_tsupport ρ)
      (hsupp.trans ball_subset_closedBall)
  have hmem : ∀ ζ ∈ ball (0 : Space2 n) 1, ∀ t : ℂ, ‖t‖ = 1 → y + t • (s • ζ) ∈ ball y s := by
    intro ζ hζ t ht
    rw [mem_ball, dist_self_add_left, norm_smul, norm_smul, Real.norm_of_nonneg hs.le, ht, one_mul]
    rw [mem_ball, dist_zero_right] at hζ
    exact mul_lt_of_lt_one_right hs hζ
  have h_cont_mem_hyp_4 : ∀ z ∈ ball y s, ContinuousAt v z := fun z hz => core_arithmetic_eq_lem_15176.continuousAt (isOpen_ball.mem_nhds hz)
  set Φ : ℝ × Space2 n → ℝ := fun p => ρ p.2 * (v (y + circleMap 0 1 p.1 • (s • p.2)) - v y) with hΦ
  have h_cont_hyp_42 : Continuous Φ := by
    refine cont_eq_of_supp_lem_2 (Y := ℝ × Space2 n) (ρ := fun p => ρ p.2)
      (G := fun p => v (y + circleMap 0 1 p.1 • (s • p.2)) - v y) (h_mem_hyp_3336.comp continuous_snd) fun p hp => ?_
    have hp2 : p.2 ∈ ball (0 : Space2 n) 1 := hsupp (tsupport_comp_subset_preimage ρ continuous_snd hp)
    have matrix_linear_exists_lem_288 := hmem p.2 hp2 (circleMap 0 1 p.1) (by simp)
    refine ContinuousAt.sub ?_ continuousAt_const
    exact ContinuousAt.comp (f := fun p : ℝ × Space2 n => y + circleMap 0 1 p.1 • (s • p.2))
      (h_cont_mem_hyp_4 _ matrix_linear_exists_lem_288) (by fun_prop)
  have h_integrable_hyp_30 : Integrable Φ ((volume.restrict (Ioc 0 (2 * Real.pi))).prod volume) := by
    have h1 : IntegrableOn Φ (Icc 0 (2 * Real.pi) ×ˢ tsupport ρ) (volume.prod volume) :=
      h_cont_hyp_42.continuousOn.integrableOn_compact (isCompact_Icc.prod h_step_hyp_22572)
    have h2 : IntegrableOn Φ (Ioc 0 (2 * Real.pi) ×ˢ univ) (volume.prod volume) := by
      refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp => ?_
      have hp1 : p.1 ∈ Icc 0 (2 * Real.pi) := Ioc_subset_Icc_self hp.1.1
      have hp2 : p.2 ∉ tsupport ρ := fun h => hp.2 ⟨hp1, h⟩
      simp [hΦ, image_eq_zero_of_notMem_tsupport hp2]
    have hm : (volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume : Measure (Space2 n)) =
        (volume.prod volume).restrict (Ioc 0 (2 * Real.pi) ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hm]
    exact h2
  have hθ : ∀ θ : ℝ, ∫ ζ, Φ (θ, ζ) = integralDef_14 ρ s v y - v y := by
    intro θ
    have hu : ‖circleMap 0 1 θ‖ = 1 := by simp
    have h_step_hyp_53306 := integral_eq_of_norm_lem_6 hρ hu (fun ζ => v (y + s • ζ) - v y)
    have mvpoly_poly_supp_mem_lem_114 : ∀ ζ : Space2 n, circleMap 0 1 θ • (s • ζ) = s • (circleMap 0 1 θ • ζ) := fun ζ =>
      smul_comm _ _ _
    simp only [hΦ, mvpoly_poly_supp_mem_lem_114]
    rw [h_step_hyp_53306]
    have hi1 : Integrable fun ζ => ρ ζ * v (y + s • ζ) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (h_step_hyp_22572.mul_right)
      refine cont_eq_of_supp_lem_2 h_mem_hyp_3336 fun ζ hζ => ?_
      have := hmem ζ (hsupp hζ) 1 (by simp)
      rw [one_smul] at this
      exact ContinuousAt.comp (f := fun ζ : Space2 n => y + s • ζ) (h_cont_mem_hyp_4 _ this) (by fun_prop)
    have norm_le_lem_352 : Integrable fun ζ => ρ ζ * v y :=
      (h_mem_hyp_3336.integrable_of_hasCompactSupport h_step_hyp_22572).mul_const _
    simp only [mul_sub]
    rw [integral_sub hi1 norm_le_lem_352, integral_mul_const, hρ.2.2.2.1, one_mul]
    rfl
  have hζ : ∀ ζ, ∫ θ in Ioc 0 (2 * Real.pi), Φ (θ, ζ) =
      2 * Real.pi * (ρ ζ * (Real.circleAverage (fun t : ℂ => v (y + t • (s • ζ))) 0 1 - v y)) := by
    intro ζ
    by_cases h : ρ ζ = 0
    · simp [hΦ, h]
    have hζ1 := hsupp (subset_tsupport _ h)
    have hfc : Continuous fun θ : ℝ => v (y + circleMap 0 1 θ • (s • ζ)) := by
      refine continuous_iff_continuousAt.2 fun θ => ?_
      have h_eq_hyp_642 := hmem ζ hζ1 (circleMap 0 1 θ) (by simp)
      exact ContinuousAt.comp (f := fun θ : ℝ => y + circleMap 0 1 θ • (s • ζ)) (h_cont_mem_hyp_4 _ h_eq_hyp_642) (by fun_prop)
    have hfi : IntegrableOn (fun θ : ℝ => v (y + circleMap 0 1 θ • (s • ζ))) (Ioc 0 (2 * Real.pi)) :=
      hfc.integrableOn_Ioc
    simp only [hΦ]
    rw [integral_const_mul, integral_sub hfi (integrable_const _), setIntegral_const,
      Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity)]
    rw [Real.volume_real_Ioc_of_le (by positivity), sub_zero]
    simp only [smul_eq_mul]
    field_simp
  refine ⟨?_, ?_⟩
  · have := (h_integrable_hyp_30.integral_prod_right).const_mul (2 * Real.pi)⁻¹
    refine this.congr (ae_of_all _ fun ζ => ?_)
    simp only
    rw [hζ ζ]
    field_simp
  · have h_step_hyp_14074 := integral_integral_swap (f := fun θ ζ => Φ (θ, ζ)) h_integrable_hyp_30
    simp only [hθ, hζ, integral_const_mul, setIntegral_const] at h_step_hyp_14074
    rw [Real.volume_real_Ioc_of_le (by positivity), sub_zero, smul_eq_mul] at h_step_hyp_14074
    field_simp at h_step_hyp_14074
    linarith

private lemma finrank_integral_eq_of_measurable_lem {F : Space2 n → ENNReal} (hF : Measurable F) (y : Space2 n) {a : ℝ}
    (ha : 0 < a) : ∫⁻ ζ in ball (0 : Space2 n) 1, F (y + a • ζ) =
      ENNReal.ofReal ((a ^ Module.finrank ℝ (Space2 n))⁻¹) * ∫⁻ x in ball y a, F x := by
  have hd : ∀ ζ : Space2 n, y + a • ζ ∈ ball y a ↔ ζ ∈ ball (0 : Space2 n) 1 := by
    intro ζ
    rw [mem_ball, mem_ball, dist_self_add_left, dist_zero_right, norm_smul, Real.norm_of_nonneg ha.le]
    constructor
    · intro h; nlinarith [norm_nonneg ζ]
    · intro h; nlinarith [norm_nonneg ζ]
  have hmeas : Measurable fun x => (ball y a).indicator F (y + x) :=
    (hF.indicator measurableSet_ball).comp (measurable_const_add y)
  calc ∫⁻ ζ in ball (0 : Space2 n) 1, F (y + a • ζ)
      = ∫⁻ ζ, (fun x => (ball y a).indicator F (y + x)) (a • ζ) := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun ζ => ?_
        by_cases h : ζ ∈ ball (0 : Space2 n) 1
        · simp [indicator_of_mem h, indicator_of_mem ((hd ζ).2 h)]
        · simp [indicator_of_notMem h, indicator_of_notMem (mt (hd ζ).1 h)]
    _ = ∫⁻ x, (ball y a).indicator F (y + x) ∂(Measure.map (fun ζ => a • ζ) volume) := by
        rw [lintegral_map hmeas (measurable_const_smul a)]
    _ = _ := by
        rw [Measure.map_addHaar_smul volume ha.ne', lintegral_smul_measure,
          lintegral_add_left_eq_self (fun x => (ball y a).indicator F x) y,
          lintegral_indicator measurableSet_ball, abs_of_pos (inv_pos.2 (pow_pos ha _)), smul_eq_mul]

theorem integral_le_lem_38 (hL : IsMatrixExistsPred148) (hG : IsLogNormIntegralMemPred) {n : ℕ} {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) :
    ∃ C : ℝ, ∀ (v : Space2 n → ℝ) (y : Space2 n) (s M : ℝ), 0 < s → 0 ≤ M →
      (∀ z ∈ ball y s, ContDiffAt ℝ 2 v z) → (∀ z ∈ ball y s, ∀ u, 0 ≤ derivDef_60 v z u) →
      (∀ τ ∈ Ioc (0 : ℝ) s, ∫⁻ z in ball y τ, ENNReal.ofReal (sumDef_464 v z) ≤
        ENNReal.ofReal M * volume (ball y τ)) →
      integralDef_14 ρ s v y - v y ≤ C * s ^ 2 * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun v y s M _ _ _ _ _ => ?_⟩
    have h : ∀ ζ : Space2 0, ρ ζ * v (y + s • ζ) = ρ ζ * v y := fun ζ => by
      rw [Subsingleton.elim (y + s • ζ) y]
    simp only [integralDef_14, h, integral_mul_const, hρ.2.2.2.1, one_mul]
    simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h_mem_hyp_3336 : Continuous ρ := hρ.1.continuous
  have h_step_hyp_22572 : HasCompactSupport ρ :=
    (isCompact_closedBall (0 : Space2 n) 1).of_isClosed_subset (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  obtain ⟨K, hK⟩ : ∃ K, ∀ ζ, ρ ζ ≤ K := by
    obtain ⟨K, hK⟩ := h_mem_hyp_3336.bddAbove_range_of_hasCompactSupport h_step_hyp_22572
    exact ⟨K, fun ζ => hK ⟨ζ, rfl⟩⟩
  have hK0 : 0 ≤ K := (hρ.2.1 0).trans (hK 0)
  obtain ⟨h_step_hyp_26238, diff_on_diff_exists_lem_8⟩ := integrable_log_norm_eq_lem_2 hL hG
  set V₁ := (volume (ball (0 : Space2 n) 1)).toReal with hV₁
  have h_step_hyp_35850 : ENNReal.ofReal V₁ = volume (ball (0 : Space2 n) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  refine ⟨n * K * V₁, fun v y s M hs hM core_arithmetic_eq_lem_15176 h_le_hyp_790 h_sum_hyp_258 => ?_⟩
  have hvc : ContinuousOn v (ball y s) := fun z hz => (core_arithmetic_eq_lem_15176 z hz).continuousAt.continuousWithinAt
  obtain ⟨hint, heq⟩ := integrable_integral_eq_of_cont_lem hρ hs hvc
  set J : Space2 n → ℝ := fun ζ =>
    ∫ t in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖t‖) * derivDef_60 v (y + t • (s • ζ)) (s • ζ) with matrix_eq_zero_lem_168
  set f : Space2 n → ℝ := fun ζ => ρ ζ * (Real.circleAverage (fun t : ℂ => v (y + t • (s • ζ))) 0 1 - v y)
    with hf
  have hsupp : ∀ ζ, ρ ζ ≠ 0 → ζ ∈ ball (0 : Space2 n) 1 := fun ζ h => hρ.2.2.1 (subset_tsupport _ h)
  have hmem : ∀ ζ ∈ ball (0 : Space2 n) 1, ∀ t ∈ closedBall (0 : ℂ) 1, y + t • (s • ζ) ∈ ball y s := by
    intro ζ hζ t ht
    rw [mem_ball, dist_self_add_left, norm_smul, norm_smul, Real.norm_of_nonneg hs.le]
    rw [mem_closedBall, dist_zero_right] at ht
    rw [mem_ball, dist_zero_right] at hζ
    calc ‖t‖ * (s * ‖ζ‖) ≤ 1 * (s * ‖ζ‖) := by gcongr
      _ < s := by rw [one_mul]; exact mul_lt_of_lt_one_right hs hζ
  have h_step_hyp_26212 : ∀ ζ, f ζ = ρ ζ * J ζ := fun ζ => by
    by_cases h : ρ ζ = 0
    · simp [hf, h]
    · simp only [hf, matrix_eq_zero_lem_168]
      rw [log_norm_integral_eq_lem_2 hL hG hs core_arithmetic_eq_lem_15176 (hsupp ζ h)]
  have matrix_linear_mem_lem_1702 : ∀ ζ ∈ ball (0 : Space2 n) 1, ∀ t ∈ ball (0 : ℂ) 1,
      derivDef_60 v (y + t • (s • ζ)) (s • ζ) ≤ sumDef_464 v (y + t • (s • ζ)) * (s ^ 2 * n) := by
    intro ζ hζ t ht
    have hx := hmem ζ hζ t (ball_subset_closedBall ht)
    refine (convex_measure_le_lem_1170 hL (core_arithmetic_eq_lem_15176 _ hx) (h_le_hyp_790 _ hx) _).trans ?_
    have h_le_hyp_9902 : 0 ≤ sumDef_464 v (y + t • (s • ζ)) :=
      Finset.sum_nonneg fun j _ => h_le_hyp_790 _ hx _
    refine mul_le_mul_of_nonneg_left ?_ h_le_hyp_9902
    have hζ' : ‖ζ‖ < 1 := by simpa using hζ
    simp only [matrixNormSumDef, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs.le]
    calc ∑ j, (s * ‖ζ j‖) ^ 2 ≤ ∑ _j : Fin n, s ^ 2 := Finset.sum_le_sum fun j _ => by
          have h1 := (norm_le_pi_norm ζ j).trans hζ'.le
          have h2 := norm_nonneg (ζ j)
          rw [mul_pow]
          nlinarith [sq_nonneg s, mul_le_mul h1 h1 h2 zero_le_one]
      _ = s ^ 2 * n := by simp [mul_comm]
  have h_log_le_hyp_998 : ∀ t ∈ ball (0 : ℂ) 1, 0 ≤ -Real.log ‖t‖ := fun t ht => by
    have hlt : ‖t‖ < 1 := by simpa using ht
    have := Real.log_nonpos (norm_nonneg t) hlt.le
    linarith
  have h_lt_hyp_1466 : ∀ ζ ∈ ball (0 : Space2 n) 1, 0 ≤ J ζ := fun ζ hζ =>
    setIntegral_nonneg measurableSet_ball fun t ht =>
      mul_nonneg (mul_nonneg (by positivity) (h_log_le_hyp_998 t ht))
        (h_le_hyp_790 _ (hmem ζ hζ t (ball_subset_closedBall ht)) (s • ζ))
  have core_arithmetic_eq_zero_lem_46 : ∀ ζ, 0 ≤ f ζ := fun ζ => by
    rw [h_step_hyp_26212]
    by_cases h : ρ ζ = 0
    · simp [h]
    · exact mul_nonneg (hρ.2.1 ζ) (h_lt_hyp_1466 ζ (hsupp ζ h))
  have h_measurable_hyp_106 : Measurable (sumDef_464 v) :=
    Finset.measurable_sum _ fun j _ => measurable_deriv_lt_lem v (convexMeasureDef_898 j)
  set c₀ : ℝ := 2 / Real.pi * (s ^ 2 * n) with hc₀
  have h_le_hyp_10350 : 0 ≤ c₀ := by positivity
  set T : Space2 n → ENNReal := fun ζ => ∫⁻ t in ball (0 : ℂ) 1,
    ENNReal.ofReal (-Real.log ‖t‖) * ENNReal.ofReal (sumDef_464 v (y + t • (s • ζ))) with hT
  have val_fld_6232 : ∀ ζ ∈ ball (0 : Space2 n) 1, ENNReal.ofReal (J ζ) ≤ ENNReal.ofReal c₀ * T ζ := by
    intro ζ hζ
    have hcont : ContinuousOn (fun t : ℂ => derivDef_60 v (y + t • (s • ζ)) (s • ζ)) (closedBall 0 1) :=
      (cont_eq_of_analytic_lem isOpen_ball core_arithmetic_eq_lem_15176 (s • ζ)).comp (by fun_prop) (fun t ht => hmem ζ hζ t ht)
    have hint' : IntegrableOn (fun t : ℂ => 2 / Real.pi * (-Real.log ‖t‖) * derivDef_60 v (y + t • (s • ζ)) (s • ζ))
        (ball 0 1) := by
      have := (h_step_hyp_26238.mul_continuousOn_of_subset hcont measurableSet_ball (isCompact_closedBall 0 1)
        ball_subset_closedBall).const_mul (2 / Real.pi)
      rw [IntegrableOn]
      simpa only [mul_assoc] using this
    rw [matrix_eq_zero_lem_168, ofReal_integral_eq_lintegral_ofReal hint'
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun t ht =>
        mul_nonneg (mul_nonneg (by positivity) (h_log_le_hyp_998 t ht))
          (h_le_hyp_790 _ (hmem ζ hζ t (ball_subset_closedBall ht)) (s • ζ)))), hT,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun t ht => ?_
    have h1 := matrix_linear_mem_lem_1702 ζ hζ t ht
    have h2 : 0 ≤ 2 / Real.pi * (-Real.log ‖t‖) := mul_nonneg (by positivity) (h_log_le_hyp_998 t ht)
    calc ENNReal.ofReal (2 / Real.pi * (-Real.log ‖t‖) * derivDef_60 v (y + t • (s • ζ)) (s • ζ))
        ≤ ENNReal.ofReal (c₀ * ((-Real.log ‖t‖) * sumDef_464 v (y + t • (s • ζ)))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ 2 / Real.pi * (-Real.log ‖t‖) * (sumDef_464 v (y + t • (s • ζ)) * (s ^ 2 * n)) :=
                mul_le_mul_of_nonneg_left h1 h2
            _ = _ := by rw [hc₀]; ring
      _ = _ := by rw [ENNReal.ofReal_mul h_le_hyp_10350, ENNReal.ofReal_mul (h_log_le_hyp_998 t ht)]
  have hinner : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 →
      ∫⁻ ζ, ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (sumDef_464 v (y + t • (s • ζ))) ≤
        ENNReal.ofReal (K * M * V₁) := by
    intro t ht matrix_linear_exists_lem_1318
    have core_arithmetic_eq_lem_4152 : 0 < ‖t‖ := norm_pos_iff.2 matrix_linear_exists_lem_1318
    have hlt : ‖t‖ < 1 := by simpa using ht
    set a : ℝ := ‖t‖ * s with ha
    have ha0 : 0 < a := mul_pos core_arithmetic_eq_lem_4152 hs
    have convex_measure_prop_lem_1812 : a ≤ s := by rw [ha]; nlinarith
    set u : ℂ := t / ‖t‖ with hu
    have hu1 : ‖u‖ = 1 := by rw [hu, norm_div, Complex.norm_real, norm_norm, div_self core_arithmetic_eq_lem_4152.ne']
    have supp_deg_mem_lem : ∀ ζ : Space2 n, t • (s • ζ) = a • (u • ζ) := fun ζ => by
      ext j
      have htc : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast core_arithmetic_eq_lem_4152.ne'
      simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, hu, ha, Complex.ofReal_mul]
      field_simp
    simp_rw [supp_deg_mem_lem]
    have h_step_hyp_53306 : ∫⁻ ζ, ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (sumDef_464 v (y + a • (u • ζ))) =
        ∫⁻ ζ, (fun ζ => ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (sumDef_464 v (y + a • ζ))) (u • ζ) :=
      lintegral_congr fun ζ => by simp only [hρ.2.2.2.2 u ζ hu1]
    rw [h_step_hyp_53306]
    refine (integral_eq_of_norm_lem_4 hu1
      (fun ζ => ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (sumDef_464 v (y + a • ζ)))).trans_le ?_
    calc ∫⁻ ζ, ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (sumDef_464 v (y + a • ζ))
        ≤ ∫⁻ ζ, (ball (0 : Space2 n) 1).indicator
            (fun ζ => ENNReal.ofReal K * ENNReal.ofReal (sumDef_464 v (y + a • ζ))) ζ := by
          refine lintegral_mono fun ζ => ?_
          by_cases h : ρ ζ = 0
          · simp [h]
          · rw [indicator_of_mem (hsupp ζ h)]
            gcongr
            exact hK ζ
      _ = ENNReal.ofReal K * ∫⁻ ζ in ball (0 : Space2 n) 1, ENNReal.ofReal (sumDef_464 v (y + a • ζ)) := by
          rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal K * (ENNReal.ofReal ((a ^ Module.finrank ℝ (Space2 n))⁻¹) *
            ∫⁻ x in ball y a, ENNReal.ofReal (sumDef_464 v x)) := by
          rw [finrank_integral_eq_of_measurable_lem h_measurable_hyp_106.ennreal_ofReal y ha0]
      _ ≤ ENNReal.ofReal K * (ENNReal.ofReal ((a ^ Module.finrank ℝ (Space2 n))⁻¹) *
            (ENNReal.ofReal M * volume (ball y a))) := by
          gcongr
          exact h_sum_hyp_258 a ⟨ha0, convex_measure_prop_lem_1812⟩
      _ = ENNReal.ofReal (K * M * V₁) := by
          rw [Measure.addHaar_ball volume y ha0.le, ← h_step_hyp_35850]
          have hpos : 0 < a ^ Module.finrank ℝ (Space2 n) := pow_pos ha0 _
          rw [← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_mul hM,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), ← ENNReal.ofReal_mul hK0]
          congr 1
          field_simp
  have hV0 : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have h_step_hyp_41356 : ENNReal.ofReal (integralDef_14 ρ s v y - v y) ≤ ENNReal.ofReal (n * K * V₁ * s ^ 2 * M) := by
    rw [heq, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ core_arithmetic_eq_zero_lem_46)]
    calc ∫⁻ ζ, ENNReal.ofReal (f ζ)
        ≤ ∫⁻ ζ, ENNReal.ofReal c₀ * (ENNReal.ofReal (ρ ζ) * T ζ) := by
          refine lintegral_mono fun ζ => ?_
          rw [h_step_hyp_26212, ENNReal.ofReal_mul (hρ.2.1 ζ)]
          by_cases h : ρ ζ = 0
          · simp [h]
          · calc ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (J ζ)
                ≤ ENNReal.ofReal (ρ ζ) * (ENNReal.ofReal c₀ * T ζ) := by
                  gcongr
                  exact val_fld_6232 ζ (hsupp ζ h)
              _ = _ := by ring
      _ = ENNReal.ofReal c₀ * ∫⁻ ζ, ∫⁻ t in ball (0 : ℂ) 1, ENNReal.ofReal (ρ ζ) *
            (ENNReal.ofReal (-Real.log ‖t‖) * ENNReal.ofReal (sumDef_464 v (y + t • (s • ζ)))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun ζ => ?_
          rw [hT, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal c₀ * ∫⁻ t in ball (0 : ℂ) 1, ∫⁻ ζ, ENNReal.ofReal (ρ ζ) *
            (ENNReal.ofReal (-Real.log ‖t‖) * ENNReal.ofReal (sumDef_464 v (y + t • (s • ζ)))) := by
          congr 1
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          refine (h_mem_hyp_3336.measurable.comp measurable_fst).ennreal_ofReal.mul ?_
          refine ((Real.measurable_log.comp (measurable_norm.comp measurable_snd)).neg.ennreal_ofReal).mul ?_
          exact (h_measurable_hyp_106.comp (by fun_prop : Continuous fun p : Space2 n × ℂ =>
            y + p.2 • (s • p.1)).measurable).ennreal_ofReal
      _ ≤ ENNReal.ofReal c₀ * ∫⁻ t in ball (0 : ℂ) 1,
            ENNReal.ofReal (-Real.log ‖t‖) * ENNReal.ofReal (K * M * V₁) := by
          refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_ball fun t ht => ?_) zero_le
          by_cases matrix_linear_exists_lem_1318 : t = 0
          · simp [matrix_linear_exists_lem_1318]
          · calc ∫⁻ ζ, ENNReal.ofReal (ρ ζ) *
                  (ENNReal.ofReal (-Real.log ‖t‖) * ENNReal.ofReal (sumDef_464 v (y + t • (s • ζ))))
                = ENNReal.ofReal (-Real.log ‖t‖) *
                    ∫⁻ ζ, ENNReal.ofReal (ρ ζ) * ENNReal.ofReal (sumDef_464 v (y + t • (s • ζ))) := by
                  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  congr 1
                  ext ζ
                  ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (hinner t ht matrix_linear_exists_lem_1318) zero_le
      _ = ENNReal.ofReal c₀ * (ENNReal.ofReal (Real.pi / 2) * ENNReal.ofReal (K * M * V₁)) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← diff_on_diff_exists_lem_8,
            ← ofReal_integral_eq_lintegral_ofReal h_step_hyp_26238
              ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ h_log_le_hyp_998))]
      _ = ENNReal.ofReal (n * K * V₁ * s ^ 2 * M) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h_le_hyp_10350]
          congr 1
          rw [hc₀]
          field_simp
  have hR : 0 ≤ n * K * V₁ * s ^ 2 * M :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hK0) hV0) (sq_nonneg s)) hM
  have := (ENNReal.ofReal_le_ofReal_iff hR).1 h_step_hyp_41356
  linarith

end Arithmetic2.Hyperbolic.ConvexMeasureNs1922
