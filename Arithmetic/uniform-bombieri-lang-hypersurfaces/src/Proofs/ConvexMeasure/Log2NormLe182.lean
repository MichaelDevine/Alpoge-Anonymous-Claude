import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic2.Hyperbolic.Log2

private lemma norm_le_lem_182 {k : ℕ} (c : ℂ) (V : Space2 k) : matrixNormSumDef (c • V) = ‖c‖ ^ 2 * matrixNormSumDef V := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma polynomial_rings_le_lem_1180 {k : ℕ} (V : Space2 k) : 0 ≤ matrixNormSumDef V :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_eq_of_matrix_lem_16 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : Space2 k) :
    convexMeasureDef_116 H (c • V) = ‖c‖ ^ 2 * convexMeasureDef_116 H V := by
  have h : star (c • V) ⬝ᵥ H.mulVec (c • V) = ((‖c‖ ^ 2 : ℝ) : ℂ) * (star V ⬝ᵥ H.mulVec V) := by
    rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Complex.ofReal_pow, ← Complex.conj_mul']
    rfl
  simp only [convexMeasureDef_116, h, Complex.re_ofReal_mul]

private lemma cont_matrix_eq_lem_8 {k : ℕ} {s : Set ℂ} {M : ℂ → Fin k → Fin k → ℂ} {V : ℂ → Space2 k}
    (hM : ContinuousOn M s) (hV : ContinuousOn V s) :
    ContinuousOn (fun z => convexMeasureDef_116 (Matrix.of (M z)) (V z)) s := by
  have h_cont_hyp_202 : ∀ i j, ContinuousOn (fun z => M z i j) s := fun i j =>
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hM)
  have h_witt_ne_hyp : ∀ i, ContinuousOn (fun z => V z i) s := fun i => (continuous_apply i).comp_continuousOn hV
  unfold convexMeasureDef_116
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply]
  exact Complex.continuous_re.comp_continuousOn (continuousOn_finsetSum _ fun i _ =>
    (continuous_star.comp_continuousOn (h_witt_ne_hyp i)).mul
      (continuousOn_finsetSum _ fun j _ => (h_cont_hyp_202 i j).mul (h_witt_ne_hyp j)))

private lemma integrable_log_norm_eq_lem (R : ℝ) :
    IntegrableOn (fun z : ℂ => Real.log ‖z‖) (ball (0 : ℂ) R) := by
  rw [integrableOn_fun_norm_addHaar volume (f := Real.log)]
  simp only [Complex.finrank_real_complex, smul_eq_mul, Nat.reduceSub, pow_one]
  exact (Real.continuous_mul_log.integrableOn_Icc (μ := volume) (a := 0) (b := R)).mono_set Ioo_subset_Icc_self

private lemma integral_eq_lem_444 (F : ℂ → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ z in ball (0 : ℂ) 1, F (r * z) = (r ^ 2)⁻¹ * ∫ w in ball (0 : ℂ) r, F w := by
  have h := Measure.setIntegral_comp_smul_of_pos volume F (ball (0 : ℂ) 1) hr
  simp only [Complex.finrank_real_complex, smul_unitBall_of_pos hr, smul_eq_mul, Complex.real_smul] at h
  exact h

private lemma integrable_eq_lem_198 {F : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hF : IntegrableOn F (ball (0 : ℂ) r)) : IntegrableOn (fun z : ℂ => F (r * z)) (ball (0 : ℂ) 1) := by
  rw [← integrable_indicator_iff measurableSet_ball] at hF ⊢
  have h := (integrable_comp_smul_iff volume ((ball (0 : ℂ) r).indicator F) hr.ne').2 hF
  refine h.congr (Eventually.of_forall fun z => ?_)
  have hmem : r • z ∈ ball (0 : ℂ) r ↔ z ∈ ball (0 : ℂ) 1 := by
    simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_iff_lt_one_right hr
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · have h' := hmem.2 hz
    rw [Complex.real_smul] at h'
    simp only [indicator_of_mem hz, indicator_of_mem h', Complex.real_smul]
  · simp only [indicator_of_notMem hz, indicator_of_notMem (mt hmem.1 hz)]

theorem convex_measure_eq_lem_3308 : IsCoreArithmeticEqPred2762 := by
  intro hG hF N n C δ φ hφ
  obtain ⟨⟨H, h_ne_zero_hyp_124, hH⟩, ⟨b, hb⟩, -, -⟩ := hF N n C δ φ hφ
  refine ⟨max b 0, fun x X hX r hr => ?_⟩
  obtain ⟨⟨hdiff, h_mem_hyp_2430⟩, ⟨c, hc⟩, hXint⟩ := hX
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have h_finrank_hyp : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hnr : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr0]
  have hsub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr1.le
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, hnr]
    nlinarith [norm_nonneg z]
  have hderiv : ∀ z, deriv (fun z => X (r * z)) z = (r : ℂ) • deriv X (r * z) := fun z =>
    deriv_comp_mul_left (r : ℂ) X z
  set f : ℂ → ℝ := fun z => matrixNormSumDef (deriv X z) / matrixNormSumDef (X z)
  set G : ℂ → ℝ := fun z => C.sum_eq_lem_32 δ φ (X z) (deriv X z)
  have core_arithmetic_eq_zero_lem_46 : ∀ z, 0 ≤ f z := fun z => div_nonneg (polynomial_rings_le_lem_1180 _) (polynomial_rings_le_lem_1180 _)
  have hfr : ∀ z, matrixNormSumDef (deriv (fun z => X (r * z)) z) / matrixNormSumDef (X (r * z)) = r ^ 2 * f (r * z) := by
    intro z
    rw [hderiv, norm_le_lem_182, hnr, mul_div_assoc]
  have h_cont_hyp_60 : ContinuousOn (deriv X) (ball 0 1) :=
    (hdiff.contDiffOn (n := 1) isOpen_ball).continuousOn_deriv_of_isOpen isOpen_ball le_rfl
  have h_cont_hyp_216 : ContinuousOn G (ball 0 1) := by
    have h_cont_hyp_184 : ContinuousOn (fun z => H (X z)) (ball 0 1) := h_ne_zero_hyp_124.comp hdiff.continuousOn fun z hz => (h_mem_hyp_2430 z hz).1
    refine (cont_matrix_eq_lem_8 h_cont_hyp_184 h_cont_hyp_60).congr fun z hz => ?_
    exact (hH (X z) (h_mem_hyp_2430 z hz).1).2 _
  have h_mem_hyp_3490 : ∀ z ∈ ball (0 : ℂ) 1, |G z| ≤ max b 0 * f z := by
    intro z hz
    have hy := (h_mem_hyp_2430 z hz).1
    obtain ⟨-, h_ne_zero_hyp_312, h_step_hyp_44654, -⟩ := (hG N 0).2 (X z) hy.1 |>.2 (deriv X z)
    calc |G z| ≤ b * matrixNormDef (X z) (deriv X z) := ((hb (X z) hy).2 (deriv X z)).1
      _ ≤ max b 0 * matrixNormDef (X z) (deriv X z) := mul_le_mul_of_nonneg_right (le_max_left _ _) h_ne_zero_hyp_312
      _ ≤ max b 0 * f z := mul_le_mul_of_nonneg_left h_step_hyp_44654 (le_max_right _ _)
  have h_mem_hyp_432 : ∀ z ∈ ball (0 : ℂ) 1,
      C.sum_eq_lem_32 δ φ (X (r * z)) (deriv (fun z => X (r * z)) z) = r ^ 2 * G (r * z) := by
    intro z hz
    have hy := (h_mem_hyp_2430 _ (hmaps z hz)).1
    rw [hderiv, (hH _ hy).2, norm_eq_of_matrix_lem_16, hnr, ← (hH _ hy).2 (deriv X (r * z))]
  have h_mem_hyp_1506 : IntegrableOn G (ball 0 1) :=
    (Integrable.const_mul hXint (max b 0)).mono' (h_cont_hyp_216.aestronglyMeasurable measurableSet_ball)
      (ae_restrict_of_forall_mem measurableSet_ball fun z hz => by
        rw [Real.norm_eq_abs]; exact h_mem_hyp_3490 z hz)
  have diff_on_diff_exists_lem_8 : ∀ R : ℝ, IntegrableOn (fun z : ℂ => 2 / Real.pi * -Real.log ‖z‖) (ball 0 R) := fun R =>
    Integrable.const_mul (Integrable.neg (integrable_log_norm_eq_lem R)) (2 / Real.pi)
  have h_integrable_hyp_28 : IntegrableOn (fun z => 2 / Real.pi * -Real.log ‖z‖ * G z) (ball 0 r) := by
    have h := IntegrableOn.continuousOn_mul_of_subset (h_cont_hyp_216.mono (closedBall_subset_ball hr1))
      (diff_on_diff_exists_lem_8 r) (isCompact_closedBall 0 r) measurableSet_ball ball_subset_closedBall
    exact h.congr_fun (fun z _ => mul_comm _ _) measurableSet_ball
  have h_log_hyp_230 : Real.log r < 0 := Real.log_neg hr0 hr1
  set K := 2 / Real.pi * -Real.log r * max b 0 with hK
  have h_measurable_hyp_66 : MeasurableSet (ball (0 : ℂ) 1 \ ball 0 r) := measurableSet_ball.diff measurableSet_ball
  have h_mem_hyp_808 : ∀ z ∈ ball (0 : ℂ) 1 \ ball 0 r, r ≤ ‖z‖ ∧ ‖z‖ < 1 := fun z hz =>
    ⟨by simpa [mem_ball_zero_iff] using hz.2, mem_ball_zero_iff.1 hz.1⟩
  have h_abs_le_hyp_170 : ∀ z ∈ ball (0 : ℂ) 1 \ ball 0 r, |2 / Real.pi * -Real.log ‖z‖ * G z| ≤ K * f z := by
    intro z hz
    obtain ⟨hzr, matrix_linear_eq_lem_13028⟩ := h_mem_hyp_808 z hz
    have val_fld_1682 : Real.log r ≤ Real.log ‖z‖ := Real.log_le_log hr0 hzr
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log ‖z‖ < 0 := Real.log_neg (hr0.trans_le hzr) matrix_linear_eq_lem_13028
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi),
      abs_of_pos (by linarith : 0 < -Real.log ‖z‖)]
    calc 2 / Real.pi * -Real.log ‖z‖ * |G z| ≤ 2 / Real.pi * -Real.log r * (max b 0 * f z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (h_mem_hyp_3490 z hz.1)
            (abs_nonneg _) (mul_nonneg (by positivity) (by linarith))
      _ = K * f z := by rw [hK]; ring
  have h_integrable_hyp_26 : IntegrableOn (fun z => 2 / Real.pi * -Real.log ‖z‖ * G z) (ball 0 1 \ ball 0 r) := by
    have hcont : ContinuousOn (fun z : ℂ => 2 / Real.pi * -Real.log ‖z‖ * G z) (ball 0 1 \ ball 0 r) := by
      refine (continuousOn_const.mul (ContinuousOn.neg ?_)).mul (h_cont_hyp_216.mono sdiff_subset)
      exact continuous_norm.continuousOn.log fun z hz => (hr0.trans_le (h_mem_hyp_808 z hz).1).ne'
    exact (Integrable.const_mul (hXint.mono_set sdiff_subset) K).mono' (hcont.aestronglyMeasurable h_measurable_hyp_66)
      (ae_restrict_of_forall_mem h_measurable_hyp_66 fun z hz => by rw [Real.norm_eq_abs]; exact h_abs_le_hyp_170 z hz)
  have hsplit : ∀ g : ℂ → ℝ, IntegrableOn g (ball 0 r) → IntegrableOn g (ball 0 1 \ ball 0 r) →
      ∫ z in ball (0 : ℂ) 1, g z = (∫ z in ball (0 : ℂ) r, g z) + ∫ z in ball (0 : ℂ) 1 \ ball 0 r, g z := by
    intro g h1 h2
    rw [← setIntegral_union disjoint_sdiff_right h_measurable_hyp_66 h1 h2, union_sdiff_cancel hsub]
  have h_mem_hyp_3442 : IntegrableOn (fun z => 2 / Real.pi * Real.log r * G z) (ball 0 r) :=
    Integrable.const_mul (h_mem_hyp_1506.mono_set hsub) _
  have h_step_hyp_7046 : C.derivLogNormDef δ φ (fun z => X (r * z)) = ∫ w in ball (0 : ℂ) r,
      (2 / Real.pi * -Real.log ‖w‖ * G w + 2 / Real.pi * Real.log r * G w) := by
    have e1 : C.derivLogNormDef δ φ (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) 1,
        r ^ 2 * (2 / Real.pi * -Real.log ‖(r : ℂ)⁻¹ * (r * z)‖ * G (r * z)) := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      simp only [h_mem_hyp_432 z hz, inv_mul_cancel_left₀ h_finrank_hyp]
      ring
    have e2 := integral_eq_lem_444
      (fun w : ℂ => r ^ 2 * (2 / Real.pi * -Real.log ‖(r : ℂ)⁻¹ * w‖ * G w)) hr0
    rw [e1, e2, integral_const_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure ℂ)) 0)] with w hw _
    have hw0 : w ≠ 0 := hw
    rw [norm_mul, norm_inv, hnr, Real.log_mul (inv_ne_zero hr0.ne') (norm_ne_zero_iff.2 hw0), Real.log_inv]
    ring
  refine ⟨⟨⟨?_, fun z hz => h_mem_hyp_2430 _ (hmaps z hz)⟩, ⟨c, by simp [hc]⟩, ?_⟩, ?_, ?_⟩
  · exact hdiff.comp (differentiable_id.const_mul (r : ℂ)).differentiableOn hmaps
  · have h : IntegrableOn (fun z : ℂ => r ^ 2 * f (r * z)) (ball 0 1) :=
      Integrable.const_mul (integrable_eq_lem_198 hr0 (hXint.mono_set hsub)) (r ^ 2)
    exact h.congr_fun (fun z _ => (hfr z).symm) measurableSet_ball
  · show ∫ z in ball (0 : ℂ) 1, matrixNormSumDef (deriv (fun z => X (r * z)) z) / matrixNormSumDef (X (r * z)) = ∫ z in ball (0 : ℂ) r, f z
    simp only [hfr]
    rw [integral_const_mul, integral_eq_lem_444 f hr0, ← mul_assoc, mul_inv_cancel₀ (by positivity),
      one_mul]
  · have h_step_hyp_50048 : C.derivLogNormDef δ φ X = ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * -Real.log ‖z‖ * G z := rfl
    have hE : derivIntegralDef X = ∫ z in ball (0 : ℂ) 1, f z := rfl
    rw [h_step_hyp_50048, h_step_hyp_7046, hsplit _ h_integrable_hyp_28 h_integrable_hyp_26, integral_add h_integrable_hyp_28 h_mem_hyp_3442, integral_const_mul, hE,
      hsplit f (hXint.mono_set hsub) (hXint.mono_set sdiff_subset)]
    have h1 : |∫ z in ball (0 : ℂ) 1 \ ball 0 r, 2 / Real.pi * -Real.log ‖z‖ * G z| ≤
        K * ∫ z in ball (0 : ℂ) 1 \ ball 0 r, f z := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (Integrable.const_mul (hXint.mono_set sdiff_subset) K)
        (ae_restrict_of_forall_mem h_measurable_hyp_66 fun z hz => by rw [Real.norm_eq_abs]; exact h_abs_le_hyp_170 z hz)
    have h2 : |∫ z in ball (0 : ℂ) r, G z| ≤ max b 0 * ∫ z in ball (0 : ℂ) r, f z := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (Integrable.const_mul (hXint.mono_set hsub) _)
        (ae_restrict_of_forall_mem measurableSet_ball fun z hz => by
          rw [Real.norm_eq_abs]; exact h_mem_hyp_3490 z (hsub hz))
    have hp : 0 ≤ ∫ z in ball (0 : ℂ) r, f z := setIntegral_nonneg measurableSet_ball fun z _ => core_arithmetic_eq_zero_lem_46 z
    have hq : 0 ≤ ∫ z in ball (0 : ℂ) 1 \ ball 0 r, f z := setIntegral_nonneg h_measurable_hyp_66 fun z _ => core_arithmetic_eq_zero_lem_46 z
    have hpi : 2 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    have hL : 0 ≤ 2 / Real.pi * -Real.log r := mul_nonneg (by positivity) (by linarith)
    have hB : 0 ≤ max b 0 := le_max_right _ _
    set p := ∫ z in ball (0 : ℂ) r, f z
    set q := ∫ z in ball (0 : ℂ) 1 \ ball 0 r, f z
    set a := ∫ z in ball (0 : ℂ) 1 \ ball 0 r, 2 / Real.pi * -Real.log ‖z‖ * G z
    set g := ∫ z in ball (0 : ℂ) r, G z
    set u := ∫ z in ball (0 : ℂ) r, 2 / Real.pi * -Real.log ‖z‖ * G z
    calc |u + a - (u + 2 / Real.pi * Real.log r * g)| = |a + (2 / Real.pi * -Real.log r) * g| := by
          ring_nf
      _ ≤ |a| + (2 / Real.pi * -Real.log r) * |g| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_of_nonneg hL]
      _ ≤ K * q + (2 / Real.pi * -Real.log r) * (max b 0 * p) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 hL)
      _ = 2 / Real.pi * (max b 0 * (p + q) * -Real.log r) := by rw [hK]; ring
      _ ≤ 1 * (max b 0 * (p + q) * -Real.log r) :=
          mul_le_mul_of_nonneg_right hpi (mul_nonneg (mul_nonneg hB (add_nonneg hp hq)) (by linarith))
      _ = max b 0 * (p + q) * -Real.log r := one_mul _

end Arithmetic2.Hyperbolic.Log2
