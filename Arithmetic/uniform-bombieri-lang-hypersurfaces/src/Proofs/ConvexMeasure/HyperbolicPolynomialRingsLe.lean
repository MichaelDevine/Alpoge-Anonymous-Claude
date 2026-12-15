import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic2.Hyperbolic

variable {N n : ℕ}

private lemma polynomial_rings_le_lem_1180 (v : Space2 N) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma deriv_eq_lem_868 {f g : ℂ → Space2 N} (h : EqOn f g (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv f z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) h)

private lemma convex_measure_eq_lem_1160 {f g : ℂ → Space2 N} (h : EqOn f g (ball 0 1)) : derivIntegralDef f = derivIntegralDef g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [deriv_eq_lem_868 h hz, h hz]

private lemma convex_measure_eq_lem_2250 (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) {f g : ℂ → Space2 N}
    (h : EqOn f g (ball 0 1)) : C.derivLogNormDef δ φ f = C.derivLogNormDef δ φ g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [deriv_eq_lem_868 h hz, h hz]

private lemma convex_measure_eq_lem_1588 (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (ε : ℝ) {f g : ℂ → Space2 N}
    (h : EqOn f g (ball 0 1)) : C.wittSubspaceDef_534 δ φ ε f = C.wittSubspaceDef_534 δ φ ε g := by
  unfold MatrixLinearClassesNs.wittSubspaceDef_534
  rw [h (mem_ball_self one_pos), deriv_eq_lem_868 h (mem_ball_self one_pos),
    convex_measure_eq_lem_2250 C δ φ h, convex_measure_eq_lem_1160 h]

private lemma convex_measure_prop_lem_1794 (C : MatrixLinearClassesNs N n) {x : Space2 N} {f g : ℂ → Space2 N}
    (h : EqOn f g (ball 0 1)) (hf : C.MatrixLinearNs106 x f) : C.MatrixLinearNs106 x g := by
  obtain ⟨⟨hd, hp⟩, ⟨c, hc⟩, hi⟩ := hf
  refine ⟨⟨hd.congr fun z hz => (h hz).symm, fun z hz => ?_⟩, ⟨c, ?_⟩, ?_⟩
  · rw [← h hz]
    exact hp z hz
  · rw [← h (mem_ball_self one_pos)]
    exact hc
  · refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
    dsimp only
    rw [deriv_eq_lem_868 h hz, h hz]

private lemma norm_eq_lem_150 (y V : Space2 N) (c : ℂ) : matrixNormDef y (c • V) = ‖c‖ ^ 2 * matrixNormDef y V := by
  have h1 : matrixNormSumDef (c • V) = ‖c‖ ^ 2 * matrixNormSumDef V := by
    simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  simp only [matrixNormDef, h1, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma deriv_integral_le_of_integrable_lem {X : ℂ → Space2 N}
    (hi : IntegrableOn (fun z => matrixNormSumDef (deriv X z) / matrixNormSumDef (X z)) (ball 0 1)) {r : ℝ} (hr : r ≤ 1) :
    ∫ z in ball (0 : ℂ) r, matrixNormSumDef (deriv X z) / matrixNormSumDef (X z) ≤ derivIntegralDef X :=
  setIntegral_mono_set hi (Eventually.of_forall fun _ => div_nonneg (polynomial_rings_le_lem_1180 _) (polynomial_rings_le_lem_1180 _))
    (ae_of_all _ (ball_subset_ball hr))

private lemma convex_measure_le_lem_4350 (X : ℂ → Space2 N) : 0 ≤ derivIntegralDef X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (polynomial_rings_le_lem_1180 _) (polynomial_rings_le_lem_1180 _)

private lemma log_exists_lem_56 (a c m : ℝ) (hm : 0 < m) :
    ∃ r ∈ Ioo (0 : ℝ) 1, (1 - r ^ 2) * a + c * (-Real.log r) < m := by
  have hc : ContinuousAt (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) 1 :=
    ((continuousAt_const.sub (continuousAt_id.pow 2)).mul continuousAt_const).add
      (continuousAt_const.mul (Real.continuousAt_log one_ne_zero).neg)
  have ht : Tendsto (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) (𝓝[<] 1) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨r, hr, hr'⟩ := (h1.and (ht.eventually (eventually_lt_nhds hm))).exists
  exact ⟨r, hr, hr'⟩

theorem convex_measure_eq_lem_1538 : IsCoreArithmeticEqPred1468 := by
  intro _ h_step_hyp_35338 h_step_hyp_36928 h_step_hyp_15928 h_step_hyp_4060 h_step_hyp_7826 N n C δ φ x D hδ hsup hx hD hL
  have hinv : IsMatrixLinearNeZeroPred2 φ := hsup.1
  obtain ⟨A, hA⟩ := h_step_hyp_7826 N n C δ φ hδ hsup
  obtain ⟨b, hb⟩ := h_step_hyp_35338 N n C δ φ hinv
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hη₁ : 0 < η / 3 := by positivity
  obtain ⟨ε, hε, X, h_step_hyp_22694, h_step_hyp_59480, hchar⟩ :=
    h_step_hyp_15928 N n C δ φ x D hinv hx hD hL (η / 3 / (|A| + 1)) (by positivity)
  obtain ⟨Y, h_step_hyp_25512, hYX, h_mem_hyp_3746⟩ := h_step_hyp_4060 N n C δ φ x ε X hinv hε h_step_hyp_22694
  have hXY : EqOn X Y (ball 0 1) := hYX.symm
  have h_step_hyp_26286 : C.MatrixLinearNs106 x Y := convex_measure_prop_lem_1794 C hXY h_step_hyp_22694.1
  have h_step_hyp_58074 : C.wittSubspaceDef_534 δ φ ε Y = C.wittSubspaceDef_534 δ φ ε X := (convex_measure_eq_lem_1588 C δ φ ε hXY).symm
  have h_step_hyp_43178 : derivIntegralDef Y = derivIntegralDef X := (convex_measure_eq_lem_1160 hXY).symm
  have h_step_hyp_33500 : C.derivLogNormDef δ φ Y = C.derivLogNormDef δ φ X := (convex_measure_eq_lem_2250 C δ φ hXY).symm
  obtain ⟨T, hT⟩ := h_step_hyp_36928 N n C.toCone Y h_step_hyp_25512 h_mem_hyp_3746
  obtain ⟨θ, hθ, h_step_hyp_27092⟩ := hA T ε hε (η / 3) hη₁
  obtain ⟨r, hr, h_step_hyp_47216⟩ :=
    log_exists_lem_56 |matrixNormDef (Y 0) (deriv Y 0)| (|b| * derivIntegralDef Y) (min θ (η / 3)) (lt_min hθ hη₁)
  obtain ⟨B, L, h_step_hyp_30772⟩ := hT r hr
  obtain ⟨hadm, h_step_hyp_44528, h_eq_hyp_9060⟩ := hb x Y h_step_hyp_26286 r hr
  have h_step_hyp_4904 : 0 ≤ derivIntegralDef Y := convex_measure_le_lem_4350 Y
  have h_step_hyp_59776 : derivIntegralDef (fun z => Y (r * z)) ≤ derivIntegralDef Y := by
    rw [h_step_hyp_44528]
    exact deriv_integral_le_of_integrable_lem h_step_hyp_26286.2.2 hr.2.le
  have h_le_hyp_1122 : 0 ≤ derivIntegralDef (fun z => Y (r * z)) := convex_measure_le_lem_4350 _
  have diff_on_diff_exists_lem_8 : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hcd : |C.derivLogNormDef δ φ Y - C.derivLogNormDef δ φ (fun z => Y (r * z))| ≤
      |b| * derivIntegralDef Y * (-Real.log r) :=
    h_eq_hyp_9060.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self b) h_step_hyp_4904) diff_on_diff_exists_lem_8)
  have diff_deriv_eq_lem_12 : deriv (fun z => Y (r * z)) 0 = (r : ℂ) • deriv Y 0 := by
    rw [deriv_comp_mul_left, mul_zero]
  have norm_le_lem_480 : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hgr : C.wittSubspaceDef_534 δ φ ε (fun z => Y (r * z)) = r ^ 2 * matrixNormDef (Y 0) (deriv Y 0) -
      C.derivLogNormDef δ φ (fun z => Y (r * z)) - ε * derivIntegralDef (fun z => Y (r * z)) := by
    simp only [MatrixLinearClassesNs.wittSubspaceDef_534, diff_deriv_eq_lem_12, norm_eq_lem_150, norm_le_lem_480, mul_zero]
  have h_step_hyp_6388 : C.wittSubspaceDef_534 δ φ ε Y = matrixNormDef (Y 0) (deriv Y 0) - C.derivLogNormDef δ φ Y - ε * derivIntegralDef Y := rfl
  have hf1 := mul_le_mul_of_nonneg_left (le_abs_self (matrixNormDef (Y 0) (deriv Y 0))) h1r
  have hf2 := mul_nonneg h1r (abs_nonneg (matrixNormDef (Y 0) (deriv Y 0)))
  have hc1 := neg_abs_le (C.derivLogNormDef δ φ Y - C.derivLogNormDef δ φ (fun z => Y (r * z)))
  have norm_le_lem_26 := le_abs_self (C.derivLogNormDef δ φ Y - C.derivLogNormDef δ φ (fun z => Y (r * z)))
  have he1 := mul_le_mul_of_nonneg_left h_step_hyp_59776 hε.le
  have hm1 := min_le_left θ (η / 3)
  have matrix_linear_eq_zero_lem_508 := min_le_right θ (η / 3)
  have h_step_hyp_47996 : ∀ Z, C.MatrixLinearNs106 x Z → C.wittSubspaceDef_534 δ φ ε Z ≤ C.wittSubspaceDef_534 δ φ ε (fun z => Y (r * z)) + θ := by
    intro Z IsConvexMeasureExistsPred82
    have := h_step_hyp_22694.2 Z IsConvexMeasureExistsPred82
    linarith
  have artin_galois_eq_lem_4258 := h_step_hyp_27092 x (fun z => Y (r * z)) B L h_step_hyp_30772 hadm h_step_hyp_47996
  have hw : ε * (1 + derivIntegralDef (fun z => Y (r * z))) ≤ η / 3 / (|A| + 1) := by
    rw [h_step_hyp_43178] at h_step_hyp_59776
    nlinarith
  have hA1 : A * (ε * (1 + derivIntegralDef (fun z => Y (r * z)))) ≤ |A| * (ε * (1 + derivIntegralDef (fun z => Y (r * z)))) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (mul_nonneg hε.le (by linarith))
  have hA2 := mul_le_mul_of_nonneg_left hw (abs_nonneg A)
  have val_fld_2980 : |A| * (η / 3 / (|A| + 1)) ≤ η / 3 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg A]
  linarith

end Arithmetic2.Hyperbolic
