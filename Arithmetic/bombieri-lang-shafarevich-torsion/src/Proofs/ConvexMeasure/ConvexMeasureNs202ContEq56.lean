import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs202

open Arithmetic2.Hyperbolic

variable {N n : ℕ}

private lemma cont_eq_lem_56 : Continuous (matrixNormSumDef : Space2 N → ℝ) := by
  unfold matrixNormSumDef
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

private lemma polynomial_rings_le_lem_1180 (y : Space2 N) : 0 ≤ matrixNormSumDef y :=
  Finset.sum_nonneg fun i _ => sq_nonneg ‖y i‖

private lemma tensor_liouville_lt_lem_26 {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖) (Finset.mem_univ i))

private lemma mvpoly_poly_eq_zero_lem_190 {p : MvPolynomial (Fin N) ℂ} (hp : ∃ e, p.IsHomogeneous e) {y : Space2 N}
    (hy : MvPolynomial.eval y p = 0) (c : ℂ) : MvPolynomial.eval (c • y) p = 0 := by
  obtain ⟨e, he⟩ := hp
  have key : MvPolynomial.eval (c • y) p = c ^ e * MvPolynomial.eval y p := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hsum : ∑ i ∈ d.support, d i = e := (he.degree_eq_sum_deg_support hd).symm
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
    ring
  rw [key, hy, mul_zero]

theorem convex_measure_exists_lem_132 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T T' : ℝ} {f : ℂ → E}
    (h : IsAnalyticDerivNormLePred T f) (hT : T ≤ T') : IsAnalyticDerivNormLePred T' f :=
  ⟨h.1, fun z hz => (h.2.1 z hz).trans hT, h.2.2.trans hT⟩

theorem convex_measure_prop_lem_82 {C : Cone N n} {T T' : ℝ} {X : ℂ → Space2 N} {B : ℂ → Fin n → Space2 N}
    {L : ℂ → Fin (n + 1) → Space2 N} (h : C.IsMatrixLinearEqPred736 T X B L) (hT : T ≤ T') : C.IsMatrixLinearEqPred736 T' X B L :=
  ⟨h.1, convex_measure_exists_lem_132 h.2.1 hT, convex_measure_exists_lem_132 h.2.2.1 hT, convex_measure_exists_lem_132 h.2.2.2 hT⟩

theorem convex_measure_prop_lem_422 {C : Cone N n} {ρ T T' : ℝ} {X V : ℂ → Space2 N} {Y : ℂ → ℂ → Space2 N}
    (h : C.ComplexAnalyticStruct8 ρ T X V Y) (hT : T ≤ T') : C.ComplexAnalyticStruct8 ρ T' X V Y := by
  obtain ⟨h1, W, R, hW, hR⟩ := h
  exact ⟨h1, W, R, convex_measure_exists_lem_132 hW hT, fun t ht => ⟨convex_measure_exists_lem_132 (hR t ht).1 hT, (hR t ht).2⟩⟩

theorem norm_le_lem_248 {C : Cone N n} {T : ℝ} {X : ℂ → Space2 N} {B : ℂ → Fin n → Space2 N}
    {L : ℂ → Fin (n + 1) → Space2 N} (h : C.IsMatrixLinearEqPred736 T X B L) : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ (N * T) * ‖X z‖ := by
  intro z hz
  obtain ⟨hfr, -, -, hL⟩ := h
  have h1 := (hfr z hz).2 0 0
  simp only [Fin.cons_zero, ite_true] at h1
  have h_step_hyp_58444 : ‖L z 0‖ ≤ T := (norm_le_pi_norm (L z) 0).trans (hL.2.1 z hz)
  have hT : 0 ≤ T := (norm_nonneg _).trans h_step_hyp_58444
  calc (1 : ℝ) = ‖L z 0 ⬝ᵥ X z‖ := by rw [h1]; simp
    _ ≤ ∑ i, ‖L z 0 i‖ * ‖X z i‖ := by
        unfold dotProduct
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ ∑ _i : Fin N, T * ‖X z‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul ((norm_le_pi_norm _ i).trans h_step_hyp_58444) (norm_le_pi_norm _ i) (norm_nonneg _) hT
    _ = (N * T) * ‖X z‖ := by simp [Finset.sum_const]; ring

theorem convex_measure_le_lem_4350 (X : ℂ → Space2 N) : 0 ≤ derivIntegralDef X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (polynomial_rings_le_lem_1180 _) (polynomial_rings_le_lem_1180 _)

theorem deriv_abs_eq_lem_4 {T : ℝ} {b : ℂ → Fin n → Space2 N} (hb : IsAnalyticDerivNormLePred T b) (j : Fin n) :
    IsAnalyticDerivNormLePred (3 * |T| + 2 * T ^ 2 * (volume (ball (0 : ℂ) 1)).toReal) (fun z => z • b z j) ∧
      deriv (fun z => z • b z j) 0 = b 0 j := by
  have hbj : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun z => b z j) z := fun z hz =>
    analyticAt_pi_iff.1 (hb.1 z hz) j
  have hV : AnalyticOnNhd ℂ (fun z => z • b z j) (closedBall 0 1) := fun z hz => analyticAt_id.smul (hbj z hz)
  have hd : ∀ w ∈ closedBall (0 : ℂ) 1, deriv (fun z => z • b z j) w = w • deriv (fun z => b z j) w + b w j :=
    fun w hw => by
      have h : HasDerivAt (fun z => z • b z j) (w • deriv (fun z => b z j) w + (1 : ℂ) • b w j) w :=
        (hasDerivAt_id' w).smul (hbj w hw).differentiableAt.hasDerivAt
      rw [h.deriv]
      simp
  have hvol : 0 ≤ (volume (ball (0 : ℂ) 1)).toReal := ENNReal.toReal_nonneg
  have hT : ∀ w ∈ closedBall (0 : ℂ) 1, ‖b w j‖ ≤ |T| := fun w hw =>
    ((norm_le_pi_norm (b w) j).trans (hb.2.1 w hw)).trans (le_abs_self T)
  refine ⟨⟨hV, fun z hz => ?_, ?_⟩, ?_⟩
  · rw [norm_smul]
    have matrix_linear_eq_lem_13028 : ‖z‖ ≤ 1 := by simpa using hz
    have := hT z hz
    nlinarith [norm_nonneg z, norm_nonneg (b z j), abs_nonneg T, sq_nonneg T]
  · have matrix_linear_exists_lem_288 : ∀ w ∈ ball (0 : ℂ) 1,
        ‖deriv (fun z => z • b z j) w‖ ^ 2 ≤ 2 * T ^ 2 + 2 * ‖deriv b w‖ ^ 2 := fun w hw => by
      have hw' := ball_subset_closedBall hw
      have diff_deriv_eq_lem_12 : deriv (fun z => b z j) w = deriv b w j :=
        (congrFun (deriv_pi fun i => (analyticAt_pi_iff.1 (hb.1 w hw') i).differentiableAt) j).symm
      have hw1 : ‖w‖ ≤ 1 := by simpa using hw'
      have h1 : ‖deriv (fun z => z • b z j) w‖ ≤ |T| + ‖deriv b w‖ := by
        rw [hd w hw', diff_deriv_eq_lem_12]
        calc ‖w • deriv b w j + b w j‖ ≤ ‖w‖ * ‖deriv b w j‖ + ‖b w j‖ := by
              rw [← norm_smul]; exact norm_add_le _ _
          _ ≤ 1 * ‖deriv b w‖ + |T| := by
              gcongr
              · exact norm_le_pi_norm _ j
              · exact hT w hw'
          _ = |T| + ‖deriv b w‖ := by ring
      have h2 : |T| ^ 2 = T ^ 2 := sq_abs T
      nlinarith [norm_nonneg (deriv (fun z => z • b z j) w), norm_nonneg (deriv b w), abs_nonneg T,
        sq_nonneg (|T| - ‖deriv b w‖)]
    have hi1 : IntegrableOn (fun w => ‖deriv (fun z => z • b z j) w‖ ^ 2) (ball (0 : ℂ) 1) :=
      ((hV.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall
    have norm_le_lem_352 : IntegrableOn (fun w => ‖deriv b w‖ ^ 2) (ball (0 : ℂ) 1) :=
      ((hb.1.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall
    have hc : IntegrableOn (fun _ : ℂ => 2 * T ^ 2) (ball (0 : ℂ) 1) := integrableOn_const measure_ball_lt_top.ne
    have hmono := setIntegral_mono_on hi1 (hc.add (norm_le_lem_352.const_mul 2)) measurableSet_ball matrix_linear_exists_lem_288
    simp only [Pi.add_apply] at hmono
    rw [integral_add hc (norm_le_lem_352.const_mul 2), setIntegral_const,
      integral_const_mul] at hmono
    have h_eq_hyp_6764 : volume.real (ball (0 : ℂ) 1) = (volume (ball (0 : ℂ) 1)).toReal := rfl
    rw [h_eq_hyp_6764, smul_eq_mul] at hmono
    have := hb.2.2
    nlinarith [le_abs_self T, abs_nonneg T]
  · rw [hd 0 (by simp)]
    simp

theorem analytic_deriv_mem_lem {C : Cone N n} {ρ T : ℝ} {X V : ℂ → Space2 N} {Y : ℂ → ℂ → Space2 N}
    (hY : C.ComplexAnalyticStruct8 ρ T X V Y) {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ) :
    AnalyticOnNhd ℂ (Y t) (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, Y t z ∈ C.matrix_linear_nonempty_lem_12) ∧ Y t 0 = X 0 ∧
      deriv (Y t) 0 = deriv X 0 + t • deriv V 0 := by
  obtain ⟨h1, W, R, -, hR⟩ := hY
  refine ⟨fun z hz => ?_, fun z hz => (h1 t ht z hz).2, (hR t ht).2.2.1, (hR t ht).2.2.2⟩
  have := (h1 t ht z hz).1.comp (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun w : ℂ => (t, w)) z)
  exact this

theorem deriv_exists_of_analytic_lem (formHeight : IsContMatrixAbsExistsPred2) (h_eq_hyp_4872 : CoreArithmeticStruct482) (C : MatrixLinearClassesNs N n) {δ : ℝ} {φ : Space2 N → ℝ}
    (hφ : IsMatrixLinearNeZeroPred2 φ) {Y : ℂ → Space2 N} {e : ℂ → ℂ} (hY : AnalyticOnNhd ℂ Y (closedBall 0 1))
    (he : AnalyticOnNhd ℂ e (closedBall 0 1)) (he0 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ≠ 0)
    (h_le_hyp_4622 : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.matrix_linear_nonempty_lem_12) :
    (∀ x, (∃ c : ℂ, Y 0 = c • x) → C.MatrixLinearNs106 x (fun z => e z • Y z)) ∧
    C.derivLogNormDef δ φ (fun z => e z • Y z) = C.derivLogNormDef δ φ Y ∧
    matrixNormDef (e 0 • Y 0) (deriv (fun z => e z • Y z) 0) = matrixNormDef (Y 0) (deriv Y 0) := by
  have IsConvexMeasureExistsPred82 : AnalyticOnNhd ℂ (fun z => e z • Y z) (closedBall 0 1) := he.smul hY
  have hZC : ∀ z ∈ closedBall (0 : ℂ) 1, e z • Y z ∈ C.matrix_linear_nonempty_lem_12 := fun z hz =>
    ⟨smul_ne_zero (he0 z hz) (h_le_hyp_4622 z hz).1, fun j => mvpoly_poly_eq_zero_lem_190 (C.homogeneous j) ((h_le_hyp_4622 z hz).2 j) _⟩
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1,
      deriv (fun z => e z • Y z) z = e z • deriv Y z + deriv e z • Y z := fun z hz =>
    deriv_smul (he z hz).differentiableAt (hY z hz).differentiableAt
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine ⟨fun x ⟨c, hc⟩ => ⟨⟨fun z hz => (IsConvexMeasureExistsPred82 z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
      fun z hz => hZC z (ball_subset_closedBall hz)⟩, ⟨e 0 * c, by simp [hc, mul_smul]⟩, ?_⟩, ?_, ?_⟩
  · have hcont : ContinuousOn (fun z => matrixNormSumDef (deriv (fun z => e z • Y z) z) / matrixNormSumDef (e z • Y z)) (closedBall 0 1) :=
      (cont_eq_lem_56.comp_continuousOn IsConvexMeasureExistsPred82.deriv.continuousOn).div
        (cont_eq_lem_56.comp_continuousOn IsConvexMeasureExistsPred82.continuousOn) fun z hz => (tensor_liouville_lt_lem_26 (hZC z hz).1).ne'
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  · obtain ⟨b, hb⟩ := (formHeight N n C δ φ hφ).2.1
    unfold MatrixLinearClassesNs.derivLogNormDef
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' := ball_subset_closedBall hz
    simp only
    rw [hd z hz', ((hb (Y z) (h_le_hyp_4622 z hz')).2 (deriv Y z)).2.2 (e z) (deriv e z) (he0 z hz')]
  · rw [hd 0 h0]
    exact (((h_eq_hyp_4872 N 0).2 (Y 0) (h_le_hyp_4622 0 h0).1).2 (deriv Y 0)).2.2.2 (e 0) (deriv e 0) (he0 0 h0)

end Arithmetic2.Hyperbolic.ConvexMeasureNs202
