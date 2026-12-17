import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.MeasureIntegrableNs7

open aux_sym_5167.AuxNs5459

variable {N n : ℕ}

private lemma continuous_lem_26 : Continuous (aux_sym_1914 : AuxStruct22 N → ℝ) := by
  unfold aux_sym_1914
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

private lemma aux_sym_6697 (y : AuxStruct22 N) : 0 ≤ aux_sym_1914 y :=
  Finset.sum_nonneg fun i _ => sq_nonneg ‖y i‖

private lemma aux_lt_lem_788 {y : AuxStruct22 N} (hy : y ≠ 0) : 0 < aux_sym_1914 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖) (Finset.mem_univ i))

private lemma eval_of_mvpoly_lem_11 {p : MvPolynomial (Fin N) ℂ} (hp : ∃ e, p.IsHomogeneous e) {y : AuxStruct22 N}
    (hy : MvPolynomial.eval y p = 0) (c : ℂ) : MvPolynomial.eval (c • y) p = 0 := by
  obtain ⟨e, he⟩ := hp
  have key : MvPolynomial.eval (c • y) p = c ^ e * MvPolynomial.eval y p := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hsum : ∑ i ∈ d.support, d i = e := (he.degree_eq_sum_deg_support hd).symm
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
    ring
  rw [key, hy, mul_zero]

theorem of_complex_norm_lem_11 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T T' : ℝ} {f : ℂ → E}
    (h : integralComplexDerivDef_12 T f) (hT : T ≤ T') : integralComplexDerivDef_12 T' f :=
  ⟨h.1, fun z hz => (h.2.1 z hz).trans hT, h.2.2.trans hT⟩

theorem of_complex_lem_38 {C : Cone N n} {T T' : ℝ} {X : ℂ → AuxStruct22 N} {B : ℂ → Fin n → AuxStruct22 N}
    {L : ℂ → Fin (n + 1) → AuxStruct22 N} (h : C.auxDef_5547 T X B L) (hT : T ≤ T') : C.auxDef_5547 T' X B L :=
  ⟨h.1, of_complex_norm_lem_11 h.2.1 hT, of_complex_norm_lem_11 h.2.2.1 hT, of_complex_norm_lem_11 h.2.2.2 hT⟩

theorem of_complex_lem_209 {C : Cone N n} {ρ T T' : ℝ} {X V : ℂ → AuxStruct22 N} {Y : ℂ → ℂ → AuxStruct22 N}
    (h : C.aux_decl_738 ρ T X V Y) (hT : T ≤ T') : C.aux_decl_738 ρ T' X V Y := by
  obtain ⟨h1, W, R, hW, hR⟩ := h
  exact ⟨h1, W, R, of_complex_norm_lem_11 hW hT, fun t ht => ⟨of_complex_norm_lem_11 (hR t ht).1 hT, (hR t ht).2⟩⟩

theorem norm_le_of_complex_lem_42 {C : Cone N n} {T : ℝ} {X : ℂ → AuxStruct22 N} {B : ℂ → Fin n → AuxStruct22 N}
    {L : ℂ → Fin (n + 1) → AuxStruct22 N} (h : C.auxDef_5547 T X B L) : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ (N * T) * ‖X z‖ := by
  intro z hz
  obtain ⟨hfr, -, -, hL⟩ := h
  have h1 := (hfr z hz).2 0 0
  simp only [Fin.cons_zero, ite_true] at h1
  have h_step_51729 : ‖L z 0‖ ≤ T := (norm_le_pi_norm (L z) 0).trans (hL.2.1 z hz)
  have hT : 0 ≤ T := (norm_nonneg _).trans h_step_51729
  calc (1 : ℝ) = ‖L z 0 ⬝ᵥ X z‖ := by rw [h1]; simp
    _ ≤ ∑ i, ‖L z 0 i‖ * ‖X z i‖ := by
        unfold dotProduct
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ ∑ _i : Fin N, T * ‖X z‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul ((norm_le_pi_norm _ i).trans h_step_51729) (norm_le_pi_norm _ i) (norm_nonneg _) hT
    _ = (N * T) * ‖X z‖ := by simp [Finset.sum_const]; ring

theorem aux_le_lem_10644 (X : ℂ → AuxStruct22 N) : 0 ≤ aux_sym_1195 X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (aux_sym_6697 _) (aux_sym_6697 _)

theorem measure_complex_eq_lem {T : ℝ} {b : ℂ → Fin n → AuxStruct22 N} (hb : integralComplexDerivDef_12 T b) (j : Fin n) :
    integralComplexDerivDef_12 (3 * |T| + 2 * T ^ 2 * (volume (ball (0 : ℂ) 1)).toReal) (fun z => z • b z j) ∧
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
    have aux_sym_10234 : ‖z‖ ≤ 1 := by simpa using hz
    have := hT z hz
    nlinarith [norm_nonneg z, norm_nonneg (b z j), abs_nonneg T, sq_nonneg T]
  · have aux_sym_2202 : ∀ w ∈ ball (0 : ℂ) 1,
        ‖deriv (fun z => z • b z j) w‖ ^ 2 ≤ 2 * T ^ 2 + 2 * ‖deriv b w‖ ^ 2 := fun w hw => by
      have hw' := ball_subset_closedBall hw
      have aux_sym_2511 : deriv (fun z => b z j) w = deriv b w j :=
        (congrFun (deriv_pi fun i => (analyticAt_pi_iff.1 (hb.1 w hw') i).differentiableAt) j).symm
      have hw1 : ‖w‖ ≤ 1 := by simpa using hw'
      have h1 : ‖deriv (fun z => z • b z j) w‖ ≤ |T| + ‖deriv b w‖ := by
        rw [hd w hw', aux_sym_2511]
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
    have aux_sym_3241 : IntegrableOn (fun w => ‖deriv b w‖ ^ 2) (ball (0 : ℂ) 1) :=
      ((hb.1.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall
    have hc : IntegrableOn (fun _ : ℂ => 2 * T ^ 2) (ball (0 : ℂ) 1) := integrableOn_const measure_ball_lt_top.ne
    have hmono := setIntegral_mono_on hi1 (hc.add (aux_sym_3241.const_mul 2)) measurableSet_ball aux_sym_2202
    simp only [Pi.add_apply] at hmono
    rw [integral_add hc (aux_sym_3241.const_mul 2), setIntegral_const,
      integral_const_mul] at hmono
    have h_step_38824 : volume.real (ball (0 : ℂ) 1) = (volume (ball (0 : ℂ) 1)).toReal := rfl
    rw [h_step_38824, smul_eq_mul] at hmono
    have := hb.2.2
    nlinarith [le_abs_self T, abs_nonneg T]
  · rw [hd 0 (by simp)]
    simp

theorem complex_deriv_eq_lem_2 {C : Cone N n} {ρ T : ℝ} {X V : ℂ → AuxStruct22 N} {Y : ℂ → ℂ → AuxStruct22 N}
    (hY : C.aux_decl_738 ρ T X V Y) {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ) :
    AnalyticOnNhd ℂ (Y t) (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, Y t z ∈ C.aux_sym_8060) ∧ Y t 0 = X 0 ∧
      deriv (Y t) 0 = deriv X 0 + t • deriv V 0 := by
  obtain ⟨h1, W, R, -, hR⟩ := hY
  refine ⟨fun z hz => ?_, fun z hz => (h1 t ht z hz).2, (hR t ht).2.2.1, (hR t ht).2.2.2⟩
  have := (h1 t ht z hz).1.comp (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun w : ℂ => (t, w)) z)
  exact this

theorem complex_deriv_eq_of_dist_lem (aux_sym_9179 : aux_decl_748) (h_step_28269 : sum_aux_7) (C : aux_sym_1527 N n) {δ : ℝ} {φ : AuxStruct22 N → ℝ}
    (hφ : auxDef_262 φ) {Y : ℂ → AuxStruct22 N} {e : ℂ → ℂ} (hY : AnalyticOnNhd ℂ Y (closedBall 0 1))
    (he : AnalyticOnNhd ℂ e (closedBall 0 1)) (he0 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ≠ 0)
    (h_step_16762 : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.aux_sym_8060) :
    (∀ x, (∃ c : ℂ, Y 0 = c • x) → C.AuxNs331 x (fun z => e z • Y z)) ∧
    C.integralComplexDerivDef_2 δ φ (fun z => e z • Y z) = C.integralComplexDerivDef_2 δ φ Y ∧
    aux_decl_566 (e 0 • Y 0) (deriv (fun z => e z • Y z) 0) = aux_decl_566 (Y 0) (deriv Y 0) := by
  have aux_sym_5944 : AnalyticOnNhd ℂ (fun z => e z • Y z) (closedBall 0 1) := he.smul hY
  have hZC : ∀ z ∈ closedBall (0 : ℂ) 1, e z • Y z ∈ C.aux_sym_8060 := fun z hz =>
    ⟨smul_ne_zero (he0 z hz) (h_step_16762 z hz).1, fun j => eval_of_mvpoly_lem_11 (C.homogeneous j) ((h_step_16762 z hz).2 j) _⟩
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1,
      deriv (fun z => e z • Y z) z = e z • deriv Y z + deriv e z • Y z := fun z hz =>
    deriv_smul (he z hz).differentiableAt (hY z hz).differentiableAt
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine ⟨fun x ⟨c, hc⟩ => ⟨⟨fun z hz => (aux_sym_5944 z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
      fun z hz => hZC z (ball_subset_closedBall hz)⟩, ⟨e 0 * c, by simp [hc, mul_smul]⟩, ?_⟩, ?_, ?_⟩
  · have hcont : ContinuousOn (fun z => aux_sym_1914 (deriv (fun z => e z • Y z) z) / aux_sym_1914 (e z • Y z)) (closedBall 0 1) :=
      (continuous_lem_26.comp_continuousOn aux_sym_5944.deriv.continuousOn).div
        (continuous_lem_26.comp_continuousOn aux_sym_5944.continuousOn) fun z hz => (aux_lt_lem_788 (hZC z hz).1).ne'
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  · obtain ⟨b, hb⟩ := (aux_sym_9179 N n C δ φ hφ).2.1
    unfold aux_sym_1527.integralComplexDerivDef_2
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' := ball_subset_closedBall hz
    simp only
    rw [hd z hz', ((hb (Y z) (h_step_16762 z hz')).2 (deriv Y z)).2.2 (e z) (deriv e z) (he0 z hz')]
  · rw [hd 0 h0]
    exact (((h_step_28269 N 0).2 (Y 0) (h_step_16762 0 h0).1).2 (deriv Y 0)).2.2.2 (e 0) (deriv e 0) (he0 0 h0)

end aux_sym_5167.AuxNs5459.MeasureIntegrableNs7
