import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1656

variable {N n : ℕ}

private lemma norm_le_lem_182 (c : ℂ) (v : Space2 N) : matrixNormSumDef (c • v) = ‖c‖ ^ 2 * matrixNormSumDef v := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma convex_measure_ne_zero_lem_140 (v : Space2 N) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_ne_zero_lem_18 {v : Space2 N} (core_arithmetic_eq_lem_15176 : v ≠ 0) : matrixNormSumDef v ≠ 0 := by
  intro h
  apply core_arithmetic_eq_lem_15176
  funext i
  have h0 : ∀ j ∈ Finset.univ, 0 ≤ ‖v j‖ ^ 2 := fun j _ => by positivity
  have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h i (Finset.mem_univ i)
  simpa using this

private lemma cont_eq_lem_56 : Continuous (matrixNormSumDef : Space2 N → ℝ) := by
  unfold matrixNormSumDef
  fun_prop

private lemma cont_matrix_det_ne_zero_lem : Continuous (fun B : Fin (n + 1) → Space2 N => matrixMatrixDef_4 B) := by
  unfold matrixMatrixDef_4
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

private lemma convex_measure_eq_lem_1704 (hF : IsContMatrixAbsExistsPred2) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ)
    (hφ : IsMatrixLinearNeZeroPred2 φ) (X : ℂ → Space2 N) (hX : C.IsDisc X) (c : ℂ) (hc : c ≠ 0) :
    C.derivLogNormDef δ φ (fun z => c • X z) = C.derivLogNormDef δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  unfold MatrixLinearClassesNs.derivLogNormDef
  refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
  have hd : DifferentiableAt ℂ X z := hX.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have h := ((hb (X z) (hX.2 z hz)).2 (deriv X z)).2.2 c 0 hc
  simp only [zero_smul, add_zero] at h
  have diff_deriv_eq_lem_12 : deriv (fun z => c • X z) z = c • deriv X z := (hd.hasDerivAt.const_smul c).deriv
  simp only [diff_deriv_eq_lem_12, h]

private lemma convex_measure_ne_zero_lem_50 (hC : IsMvpolyPolyCompactIffPred) (C : MatrixLinearClassesNs N n) (x : Space2 N) (X : ℂ → Space2 N)
    (hX : C.MatrixLinearNs106 x X) : ∃ c : ℂ, c ≠ 0 ∧ C.MatrixLinearNs106 x (fun z => c • X z) ∧ c • X 0 = x := by
  obtain ⟨hdisc, ⟨c0, hc0⟩, hint⟩ := hX
  have h_step_hyp_61424 : X 0 ∈ C.matrix_linear_nonempty_lem_12 := hdisc.2 0 (mem_ball_self one_pos)
  have h_le_hyp_10988 : c0 ≠ 0 := by
    rintro rfl
    exact h_step_hyp_61424.1 (by simpa using hc0)
  have hcx : c0⁻¹ • X 0 = x := by rw [hc0, smul_smul, inv_mul_cancel₀ h_le_hyp_10988, one_smul]
  refine ⟨c0⁻¹, inv_ne_zero h_le_hyp_10988, ⟨⟨hdisc.1.const_smul c0⁻¹, fun z hz => ?_⟩, ⟨1, by rw [one_smul]; exact hcx⟩, ?_⟩,
    hcx⟩
  · exact (((hC N n C.toCone).2.2 (X z) (hdisc.2 z hz)).1 c0⁻¹ (inv_ne_zero h_le_hyp_10988)).1
  · refine hint.congr_fun (fun z hz => ?_) measurableSet_ball
    have hd : DifferentiableAt ℂ X z := hdisc.1.differentiableAt (isOpen_ball.mem_nhds hz)
    have diff_deriv_eq_lem_12 : deriv (fun z => c0⁻¹ • X z) z = c0⁻¹ • deriv X z := (hd.hasDerivAt.const_smul c0⁻¹).deriv
    simp only [diff_deriv_eq_lem_12, norm_le_lem_182]
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero h_le_hyp_10988)))]

private lemma convex_measure_eq_of_diff_on_diff_lem_14 (X : ℂ → Space2 N) (hX : DifferentiableOn ℂ X (ball 0 1)) (r : ℝ)
    (hr : r ∈ Ioo (0 : ℝ) 1) : ConvexMeasureAlgebraNs (fun z => X (r * z)) := by
  have hmaps : MapsTo (fun z : ℂ => (r : ℂ) * z) (ball (0 : ℂ) r⁻¹) (ball 0 1) := by
    intro z hz
    simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1] at hz ⊢
    calc r * ‖z‖ < r * r⁻¹ := by gcongr; exact hr.1
      _ = 1 := mul_inv_cancel₀ hr.1.ne'
  have hd : DifferentiableOn ℂ (fun z => X (r * z)) (ball 0 r⁻¹) :=
    hX.comp (differentiableOn_id.const_mul _) hmaps
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 r⁻¹ := closedBall_subset_ball ((one_lt_inv₀ hr.1).2 hr.2)
  refine ⟨hd.continuousOn.mono hsub, hd.mono (ball_subset_closedBall.trans hsub), ?_⟩
  have h_diff_on_diff_hyp_6 : DifferentiableOn ℂ (deriv fun z => X (r * z)) (ball 0 r⁻¹) := hd.deriv isOpen_ball
  have hc : ContinuousOn (fun z => ‖deriv (fun z => X (r * z)) z‖ ^ 2) (closedBall 0 1) :=
    ((h_diff_on_diff_hyp_6.continuousOn.mono hsub).norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma analytic_eq_lem_48 {s : Set ℂ} (W : ℂ → Space2 N) (B : ℂ → Fin n → Space2 N)
    (hW : AnalyticOnNhd ℂ W s) (hB : AnalyticOnNhd ℂ B s) :
    AnalyticOnNhd ℂ (fun z => (Fin.cons (W z) (B z) : Fin (n + 1) → Space2 N)) s := by
  intro z hz
  rw [analyticAt_pi_iff]
  intro i
  induction i using Fin.cases with
  | zero => simpa using hW z hz
  | succ j => simpa using analyticAt_pi_iff.1 (hB z hz) j

private lemma cont_eq_lem_218 (hG : CoreArithmeticStruct482) (C : Cone N n) (δ : ℝ) (ψ : Space2 N → ℝ)
    (hψ : ContinuousOn ψ {0}ᶜ) (W : ℂ → Space2 N) (B : ℂ → Fin (n + 1) → Space2 N) (s : Set ℂ)
    (hW : ContinuousOn W s) (hB : ContinuousOn B s) (hfr : ∀ z ∈ s, C.IsFrame (W z) (B z)) :
    ContinuousOn (fun z => logDef_16 δ ψ (W z) (B z)) s := by
  have hpos : ∀ z ∈ s, matrixMatrixDef_4 (B z) ≠ 0 := fun z hz =>
    (((hG N (n + 1)).1 (B z)).2.1.2 (hfr z hz).2.2).ne'
  have coeff_ne_zero_of_val_lem : ∀ z ∈ s, W z ≠ 0 := fun z hz => (hfr z hz).1.1
  unfold logDef_16
  refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
  · exact continuousOn_const.mul ((cont_matrix_det_ne_zero_lem.comp_continuousOn hB).log hpos)
  · exact continuousOn_const.mul
      ((cont_eq_lem_56.comp_continuousOn hW).log fun z hz => norm_ne_zero_lem_18 (coeff_ne_zero_of_val_lem z hz))
  · exact hψ.comp hW fun z hz => coeff_ne_zero_of_val_lem z hz

theorem convex_measure_exists_lem_408 (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) (hF : IsContMatrixAbsExistsPred2)
    (hD : IsDerivLogAbsExistsPred) (hT : IsMatrixLinearExistsPred258) (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (hφ : IsMatrixLinearNeZeroPred2 φ)
    (x : Space2 N) (hL : C.CoreArithmeticNs166 δ x) :
    ∃ A, ∀ X, C.MatrixLinearNs106 x X → -A ≤ C.derivLogNormDef δ φ X := by
  obtain ⟨PolynomialRingsNs498, h_ne_zero_hyp_1368⟩ := hL
  have prop_fld_480 := hF N n C δ φ hφ
  obtain ⟨h_le_hyp_3966, h_eq_hyp_1580⟩ := prop_fld_480.2.1
  obtain ⟨derivDef_20, h_step_hyp_39484⟩ := hD N n C δ φ hφ
  refine ⟨PolynomialRingsNs498 + 2 * h_le_hyp_3966, fun X hX => ?_⟩
  obtain ⟨c, hc, hX', hc0⟩ := convex_measure_ne_zero_lem_50 hC C x X hX
  rw [← convex_measure_eq_lem_1704 hF C δ φ hφ X hX.1 c hc]
  set Y : ℂ → Space2 N := fun z => c • X z with h_step_hyp_54166
  have key : ∀ r ∈ Ioo (0 : ℝ) 1, -(PolynomialRingsNs498 + 2 * h_le_hyp_3966) ≤ C.derivLogNormDef δ φ (fun z => Y (↑(r * r) * z)) := by
    intro r hr
    have h_eq_hyp_2662 := convex_measure_eq_of_diff_on_diff_lem_14 Y hX'.1.1 r hr
    have h_mem_hyp_610 : ∀ z ∈ closedBall (0 : ℂ) 1, Y (↑r * z) ∈ C.matrix_linear_nonempty_lem_12 := by
      intro z hz
      refine hX'.1.2 _ ?_
      simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
      simp only [mem_closedBall, dist_zero_right] at hz
      nlinarith [hr.1, hr.2, norm_nonneg z]
    obtain ⟨T, hT'⟩ := hT N n C.toCone _ h_eq_hyp_2662 h_mem_hyp_610
    obtain ⟨B, L, h_step_hyp_48964⟩ := hT' r hr
    have h_eq_hyp_9734 : (fun z : ℂ => Y (↑(r * r) * z)) = fun z => (fun z => Y (↑r * z)) (↑r * z) := by
      funext z
      simp only [Complex.ofReal_mul, mul_assoc]
    rw [← h_eq_hyp_9734] at h_step_hyp_48964
    set W : ℂ → Space2 N := fun z => Y (↑(r * r) * z) with h_eq_hyp_5796
    set ArtinGaloisNs1484 : ℂ → Fin (n + 1) → Space2 N := fun z => Fin.cons (W z) (B z) with h_step_hyp_33344
    have h_analytic_hyp_30 : AnalyticOnNhd ℂ W (closedBall 0 1) := h_step_hyp_48964.2.1.1
    have hBf : AnalyticOnNhd ℂ ArtinGaloisNs1484 (closedBall 0 1) := analytic_eq_lem_48 W B h_analytic_hyp_30 h_step_hyp_48964.2.2.1.1
    have h_sum_eq_hyp_18 : ∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame (W z) (ArtinGaloisNs1484 z) := fun z hz => (h_step_hyp_48964.1 z hz).1
    have h_prod_ne_zero_hyp_6 : W 0 = x := by
      show Y (↑(r * r) * 0) = x
      rw [mul_zero]
      exact hc0
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_ne_zero_hyp_1368 W ArtinGaloisNs1484 h_analytic_hyp_30 hBf h_prod_ne_zero_hyp_6 h_sum_eq_hyp_18
    have hchar := prop_fld_480.2.2.2 W ArtinGaloisNs1484 h_analytic_hyp_30 hBf h_sum_eq_hyp_18
    have h_cont_hyp_88 : ContinuousOn W (closedBall 0 1) := h_analytic_hyp_30.continuousOn
    have hBc : ContinuousOn ArtinGaloisNs1484 (closedBall 0 1) := hBf.continuousOn
    have hp0 : CircleIntegrable (fun z => logDef_16 δ 0 (W z) (ArtinGaloisNs1484 z)) 0 1 :=
      ((cont_eq_lem_218 hG C.toCone δ 0 continuousOn_const W ArtinGaloisNs1484 _ h_cont_hyp_88 hBc h_sum_eq_hyp_18).mono
        sphere_subset_closedBall).circleIntegrable zero_le_one
    have coeff_ne_zero_of_val_lem : ∀ z ∈ closedBall (0 : ℂ) 1, W z ≠ 0 := fun z hz => (h_sum_eq_hyp_18 z hz).1.1
    have hφc : CircleIntegrable (fun z => φ (W z)) 0 1 :=
      ((hφ.1.continuousOn.comp h_cont_hyp_88 fun z hz => coeff_ne_zero_of_val_lem z hz).mono sphere_subset_closedBall).circleIntegrable
        zero_le_one
    have hsplit : (fun z => logDef_16 δ φ (W z) (ArtinGaloisNs1484 z)) = fun z => logDef_16 δ 0 (W z) (ArtinGaloisNs1484 z) + φ (W z) := by
      funext z
      simp only [logDef_16, Pi.zero_apply, add_zero]
    have h_step_hyp_1198 : logDef_16 δ φ (W 0) (ArtinGaloisNs1484 0) = logDef_16 δ 0 (W 0) (ArtinGaloisNs1484 0) + φ (W 0) := by
      simp only [logDef_16, Pi.zero_apply, add_zero]
    rw [hchar, hsplit, Real.circleAverage_fun_add hp0 hφc, h_step_hyp_1198]
    have h_le_hyp_6286 : -h_le_hyp_3966 ≤ Real.circleAverage (fun z => φ (W z)) 0 1 := by
      calc -h_le_hyp_3966 = Real.circleAverage (fun _ => -h_le_hyp_3966) 0 1 := (Real.circleAverage_const _ _ _).symm
        _ ≤ _ := by
          refine Real.circleAverage_mono (circleIntegrable_const _ _ _) hφc fun z hz => ?_
          rw [abs_one] at hz
          exact (abs_le.1 (h_eq_hyp_1580 (W z) (h_sum_eq_hyp_18 z (sphere_subset_closedBall hz)).1).1).1
    have h_ne_zero_hyp_34 : φ (W 0) ≤ h_le_hyp_3966 := (abs_le.1 (h_eq_hyp_1580 (W 0) (h_sum_eq_hyp_18 0 (mem_closedBall_self zero_le_one)).1).1).2
    rw [h_prod_ne_zero_hyp_6] at h_ne_zero_hyp_34 ⊢
    linarith
  have hE : 0 ≤ derivIntegralDef Y := setIntegral_nonneg measurableSet_ball fun z _ =>
    div_nonneg (convex_measure_ne_zero_lem_140 _) (convex_measure_ne_zero_lem_140 _)
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  set K : ℝ := |derivDef_20| * derivIntegralDef Y with hK
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) hE
  set t : ℝ := θ / (2 * (K + 1)) with ht
  have h_lt_hyp_462 : 0 < t := div_pos hθ (by linarith)
  have h2t : 2 * t * (K + 1) = θ := by
    rw [ht]
    field_simp
  set r : ℝ := Real.exp (-t) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hs : r * r ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hr0 hr0, by nlinarith⟩
  have diff_on_diff_exists_lem_8 : -Real.log (r * r) = 2 * t := by
    rw [Real.log_mul hr0.ne' hr0.ne', hr, Real.log_exp]
    ring
  have h_eq_hyp_9060 := (h_step_hyp_39484 x Y hX' (r * r) hs).2.2
  rw [diff_on_diff_exists_lem_8] at h_eq_hyp_9060
  have hk := key r ⟨hr0, hr1⟩
  have h_step_hyp_50392 : derivDef_20 * derivIntegralDef Y * (2 * t) ≤ K * (2 * t) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hE) (by linarith)
  have h_step_hyp_13734 : K * (2 * t) ≤ θ := by nlinarith
  have habs := (abs_sub_le_iff.1 h_eq_hyp_9060).2
  linarith

end Arithmetic2.Hyperbolic.ConvexMeasureNs1656
