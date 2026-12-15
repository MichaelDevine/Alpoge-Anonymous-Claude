import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1860FinrankIntegrableLog

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic

variable {N n : ℕ}

namespace ConvexMeasureNs1666

private lemma cont_eq_lem_56 : Continuous (matrixNormSumDef : Space2 N → ℝ) := by
  unfold matrixNormSumDef; fun_prop

private lemma polynomial_rings_le_lem_1180 (v : Space2 N) : 0 ≤ matrixNormSumDef v := by
  unfold matrixNormSumDef; positivity

private lemma polynomial_rings_lt_lem_202 {v : Space2 N} (core_arithmetic_eq_lem_15176 : v ≠ 0) : 0 < matrixNormSumDef v := by
  unfold matrixNormSumDef
  obtain ⟨i, hi⟩ := Function.ne_iff.mp core_arithmetic_eq_lem_15176
  have hi' : 0 < ‖v i‖ ^ 2 := pow_pos (norm_pos_iff.mpr hi) 2
  exact lt_of_lt_of_le hi' (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i))

private lemma cont_abs_le_lem_6 (y : Space2 N) : Continuous (matrixNormDef y) := by
  unfold matrixNormDef matrixNormSumDef dotProduct; fun_prop

private lemma abs_le_lem_2332 {b e c s : ℝ} (he : 0 ≤ e) (artin_galois_eq_lem_7246 : e ≤ c) (hs : 0 ≤ s) :
    b * e * s ≤ |b| * c * s := by
  apply mul_le_mul_of_nonneg_right _ hs
  exact (mul_le_mul_of_nonneg_right (le_abs_self b) he).trans (mul_le_mul_of_nonneg_left artin_galois_eq_lem_7246 (abs_nonneg b))

theorem convex_measure_frequently_of_tendsto_lem (hG : CoreArithmeticStruct482) (hF : IsContMatrixAbsExistsPred2) (hD : IsDerivLogAbsExistsPred)
    (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (hφ : IsMatrixLinearNeZeroPred2 φ) (x : Space2 N) (ε L : ℝ) (hε : 0 < ε)
    (X : ℕ → ℂ → Space2 N) (hX : ∀ k, C.MatrixLinearNs106 x (X k)) (h_step_hyp_61424 : ∀ k, X k 0 = x) (h_finrank_le_hyp_168 : ∀ k, derivIntegralDef (X k) ≤ L)
    (Y : ℂ → Space2 N) (hY : DifferentiableOn ℂ Y (ball 0 1)) (h_mem_hyp_3746 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.matrix_linear_nonempty_lem_12)
    (hconv : TendstoLocallyUniformlyOn X Y atTop (ball 0 1)) :
    C.MatrixLinearNs106 x Y ∧ ∀ θ > 0, ∃ᶠ k in atTop, C.wittSubspaceDef_534 δ φ ε (X k) ≤ C.wittSubspaceDef_534 δ φ ε Y + θ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_mem_hyp_2866 : ∀ k, DifferentiableOn ℂ (X k) (ball 0 1) := fun k => (hX k).1.1
  have matrix_linear_exists_lem_288 : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => X k z) atTop (𝓝 (Y z)) := fun z hz => hconv.tendsto_at hz
  have hderiv : TendstoLocallyUniformlyOn (deriv ∘ X) (deriv Y) atTop (ball 0 1) :=
    hconv.deriv (Eventually.of_forall h_mem_hyp_2866) isOpen_ball
  have h_mem_hyp_2994 : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => deriv (X k) z) atTop (𝓝 (deriv Y z)) :=
    fun z hz => hderiv.tendsto_at hz
  have h_mem_hyp_2608 : Y 0 = x := by
    have h := matrix_linear_exists_lem_288 0 h0
    simp only [h_step_hyp_61424] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  set f : ℕ → ℂ → ℝ := fun k z => matrixNormSumDef (deriv (X k) z) / matrixNormSumDef (X k z) with hf
  set g : ℂ → ℝ := fun z => matrixNormSumDef (deriv Y z) / matrixNormSumDef (Y z) with hg
  have hfg : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => f k z) atTop (𝓝 (g z)) := by
    intro z hz
    exact ((cont_eq_lem_56.tendsto _).comp (h_mem_hyp_2994 z hz)).div ((cont_eq_lem_56.tendsto _).comp (matrix_linear_exists_lem_288 z hz))
      (polynomial_rings_lt_lem_202 (h_mem_hyp_3746 z hz).1).ne'
  have h_le_hyp_14 : ∀ k z, 0 ≤ f k z := fun k z => div_nonneg (polynomial_rings_le_lem_1180 _) (polynomial_rings_le_lem_1180 _)
  have h_le_hyp_2878 : ∀ z, 0 ≤ g z := fun z => div_nonneg (polynomial_rings_le_lem_1180 _) (polynomial_rings_le_lem_1180 _)
  set μ := volume.restrict (ball (0 : ℂ) 1) with hμ
  have hfi : ∀ k, Integrable (f k) μ := fun k => (hX k).2.2
  have hae : ∀ᵐ z ∂μ, z ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
  have hgm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hfi k).aestronglyMeasurable)
      (hae.mono fun z hz => hfg z hz)
  have h_integral_hyp_52 : ∀ k, ∫⁻ z, ENNReal.ofReal (f k z) ∂μ = ENNReal.ofReal (derivIntegralDef (X k)) := fun k =>
    (ofReal_integral_eq_lintegral_ofReal (hfi k) (Eventually.of_forall (h_le_hyp_14 k))).symm
  have h_integral_hyp_32 : ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≤ liminf (fun k => ENNReal.ofReal (derivIntegralDef (X k))) atTop := by
    calc ∫⁻ z, ENNReal.ofReal (g z) ∂μ = ∫⁻ z, liminf (fun k => ENNReal.ofReal (f k z)) atTop ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [hae] with z hz
          exact (((ENNReal.continuous_ofReal.tendsto _).comp (hfg z hz)).liminf_eq).symm
      _ ≤ liminf (fun k => ∫⁻ z, ENNReal.ofReal (f k z) ∂μ) atTop :=
          lintegral_liminf_le' (fun k => (hfi k).aemeasurable.ennreal_ofReal)
      _ = liminf (fun k => ENNReal.ofReal (derivIntegralDef (X k))) atTop := by simp_rw [h_integral_hyp_52]
  have h_step_hyp_17476 : liminf (fun k => ENNReal.ofReal (derivIntegralDef (X k))) atTop ≤ ENNReal.ofReal L :=
    liminf_le_of_frequently_le' (Frequently.of_forall fun k => ENNReal.ofReal_le_ofReal (h_finrank_le_hyp_168 k))
  have hgi : Integrable g μ := by
    refine ⟨hgm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h_le_hyp_2878)]
    exact (h_integral_hyp_32.trans h_step_hyp_17476).trans_lt ENNReal.ofReal_lt_top
  have h_step_hyp_26286 : C.MatrixLinearNs106 x Y := ⟨⟨hY, h_mem_hyp_3746⟩, ⟨1, by rw [one_smul, h_mem_hyp_2608]⟩, hgi⟩
  have h_step_hyp_43178 : ENNReal.ofReal (derivIntegralDef Y) = ∫⁻ z, ENNReal.ofReal (g z) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall h_le_hyp_2878)
  have h_le_hyp_7988 : ∀ k, 0 ≤ derivIntegralDef (X k) := fun k => integral_nonneg (h_le_hyp_14 k)
  have h_le_hyp_9160 : 0 ≤ derivIntegralDef Y := integral_nonneg h_le_hyp_2878
  have h_eventually_hyp_116 : ∀ t > 0, ∀ᶠ k in atTop, derivIntegralDef Y - t ≤ derivIntegralDef (X k) := by
    intro t ht
    by_cases hpos : derivIntegralDef Y - t ≤ 0
    · exact Eventually.of_forall fun k => hpos.trans (h_le_hyp_7988 k)
    · replace hpos := not_le.mp hpos
      have hlt : ENNReal.ofReal (derivIntegralDef Y - t) < liminf (fun k => ENNReal.ofReal (derivIntegralDef (X k))) atTop := by
        calc ENNReal.ofReal (derivIntegralDef Y - t) < ENNReal.ofReal (derivIntegralDef Y) :=
              (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
          _ ≤ _ := h_step_hyp_43178 ▸ h_integral_hyp_32
      filter_upwards [eventually_lt_of_lt_liminf hlt] with k hk
      exact ((ENNReal.ofReal_lt_ofReal_iff' ).1 hk).1.le
  have h_tendsto_hyp_8 : Tendsto (fun k => matrixNormDef (X k 0) (deriv (X k) 0)) atTop (𝓝 (matrixNormDef (Y 0) (deriv Y 0))) := by
    simp only [h_step_hyp_61424, h_mem_hyp_2608]
    exact ((cont_abs_le_lem_6 x).tendsto _).comp (h_mem_hyp_2994 0 h0)
  obtain ⟨b, hb⟩ := hD N n C δ φ hφ
  have h_eventually_hyp_6 : ∀ t > 0, ∀ᶠ k in atTop, C.derivLogNormDef δ φ Y ≤ C.derivLogNormDef δ φ (X k) + t := by
    intro t ht
    set K := |b| * (|L| + derivIntegralDef Y) with hK
    have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg b) (add_nonneg (abs_nonneg L) h_le_hyp_9160)
    set s := t / (4 * (K + 1)) with hs
    have hs0 : 0 < s := by positivity
    have hKs : K * s ≤ t / 4 := by
      rw [hs, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    set r := Real.exp (-s) with hr
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith⟩
    have h_log_hyp_230 : -Real.log r = s := by rw [hr, Real.log_exp, neg_neg]
    have hlim := ConvexMeasureNs1860.tendsto_eq_lem_280 hF C δ φ hφ X Y (fun k => (hX k).1)
      ⟨hY, h_mem_hyp_3746⟩ hconv r hr1
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := hlim.eventually (Ioi_mem_nhds (by linarith : C.derivLogNormDef δ φ (fun z => Y (r * z)) - t / 4 <
      C.derivLogNormDef δ φ (fun z => Y (r * z))))
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with k hk
    have h_eq_hyp_922 := abs_le.mp (hb x Y h_step_hyp_26286 r hr1).2.2
    have h_le_hyp_774 := abs_le.mp (hb x (X k) (hX k) r hr1).2.2
    rw [h_log_hyp_230] at h_eq_hyp_922 h_le_hyp_774
    have h1 : b * derivIntegralDef Y * s ≤ |b| * derivIntegralDef Y * s := abs_le_lem_2332 h_le_hyp_9160 le_rfl hs0.le
    have h2 : b * derivIntegralDef (X k) * s ≤ |b| * |L| * s := abs_le_lem_2332 (h_le_hyp_7988 k) ((h_finrank_le_hyp_168 k).trans (le_abs_self L)) hs0.le
    have h3 : K * s = |b| * |L| * s + |b| * derivIntegralDef Y * s := by rw [hK]; ring
    linarith [h_eq_hyp_922.1, h_eq_hyp_922.2, h_le_hyp_774.1, h_le_hyp_774.2]
  refine ⟨h_step_hyp_26286, fun θ hθ => ?_⟩
  have h1 := h_tendsto_hyp_8.eventually (Iio_mem_nhds (by linarith : matrixNormDef (Y 0) (deriv Y 0) <
    matrixNormDef (Y 0) (deriv Y 0) + θ / 3))
  have h2 := h_eventually_hyp_6 (θ / 3) (by positivity)
  have h3 := h_eventually_hyp_116 (θ / (3 * ε)) (by positivity)
  refine Eventually.frequently ?_
  filter_upwards [h1, h2, h3] with k schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 prop_fld_1940
  have h4 : ε * (derivIntegralDef Y - θ / (3 * ε)) ≤ ε * derivIntegralDef (X k) := mul_le_mul_of_nonneg_left prop_fld_1940 hε.le
  have h5 : ε * (θ / (3 * ε)) = θ / 3 := by field_simp
  rw [mul_sub, h5] at h4
  unfold MatrixLinearClassesNs.wittSubspaceDef_534
  linarith

end ConvexMeasureNs1666

end Arithmetic2.Hyperbolic
