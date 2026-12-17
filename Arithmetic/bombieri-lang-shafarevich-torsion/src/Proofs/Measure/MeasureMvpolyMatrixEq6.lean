import Proofs.General.AuxLemmas649

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376.MeasureMvpolyNs24

variable {N n : ℕ}

private lemma aux_eq_lem_2454 (c : ℂ) (v : AuxStruct22 N) : aux_sym_1914 (c • v) = ‖c‖ ^ 2 * aux_sym_1914 v := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma aux_sym_7220 (v : AuxStruct22 N) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma aux_ne_zero_lem_310 {v : AuxStruct22 N} (aux_sym_6589 : v ≠ 0) : aux_sym_1914 v ≠ 0 := by
  intro h
  apply aux_sym_6589
  funext i
  have h0 : ∀ j ∈ Finset.univ, 0 ≤ ‖v j‖ ^ 2 := fun j _ => by positivity
  have := (Finset.sum_eq_zero_iff_of_nonneg h0).1 h i (Finset.mem_univ i)
  simpa using this

private lemma continuous_lem_26 : Continuous (aux_sym_1914 : AuxStruct22 N → ℝ) := by
  unfold aux_sym_1914
  fun_prop

private lemma continuous_lem_36 {P : ℕ} : Continuous (fun B : Fin (n + 1) → AuxStruct22 P => aux_decl_156 B) := by
  unfold aux_decl_156
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

private lemma eq_of_complex_lem_227 (hF : aux_decl_748) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ)
    (hφ : auxDef_262 φ) (X : ℂ → AuxStruct22 N) (hX : C.toPair.AuxNs2932 X) (c : ℂ) (hc : c ≠ 0) :
    C.integralComplexDerivDef_2 δ φ (fun z => c • X z) = C.integralComplexDerivDef_2 δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  unfold aux_sym_1527.integralComplexDerivDef_2
  refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
  have hd : DifferentiableAt ℂ X z := hX.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have h := ((hb (X z) (hX.2 z hz).1).2 (deriv X z)).2.2 c 0 hc
  simp only [zero_smul, add_zero] at h
  have aux_sym_2511 : deriv (fun z => c • X z) z = c • deriv X z := (hd.hasDerivAt.const_smul c).deriv
  simp only [aux_sym_2511, h]

private lemma complex_ne_zero_lem_19 (hP : auxDef_3803) (C : aux_sym_1527 N n) (x : AuxStruct22 N) (X : ℂ → AuxStruct22 N)
    (hX : C.AuxNs331 x X) : ∃ c : ℂ, c ≠ 0 ∧ C.AuxNs331 x (fun z => c • X z) ∧ c • X 0 = x := by
  obtain ⟨hdisc, ⟨c0, hc0⟩, hint⟩ := hX
  have h_step_54353 : X 0 ∈ C.aux_decl_300 := hdisc.2 0 (mem_ball_self one_pos)
  have h_step_39290 : c0 ≠ 0 := by
    rintro rfl
    exact h_step_54353.1.1 (by simpa using hc0)
  have hcx : c0⁻¹ • X 0 = x := by rw [hc0, smul_smul, inv_mul_cancel₀ h_step_39290, one_smul]
  refine ⟨c0⁻¹, inv_ne_zero h_step_39290, ⟨⟨hdisc.1.const_smul c0⁻¹, fun z hz => ?_⟩, ⟨1, by rw [one_smul]; exact hcx⟩, ?_⟩,
    hcx⟩
  · exact ((hP N n C.toPair (X z) (hdisc.2 z hz).1).2.2.1 (hdisc.2 z hz)).1 c0⁻¹ (inv_ne_zero h_step_39290)
  · refine hint.congr_fun (fun z hz => ?_) measurableSet_ball
    have hd : DifferentiableAt ℂ X z := hdisc.1.differentiableAt (isOpen_ball.mem_nhds hz)
    have aux_sym_2511 : deriv (fun z => c0⁻¹ • X z) z = c0⁻¹ • deriv X z := (hd.hasDerivAt.const_smul c0⁻¹).deriv
    simp only [aux_sym_2511, aux_eq_lem_2454]
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero h_step_39290)))]

private lemma of_complex_deriv_lem_27 (X : ℂ → AuxStruct22 N) (hX : DifferentiableOn ℂ X (ball 0 1)) (r : ℝ)
    (hr : r ∈ Ioo (0 : ℝ) 1) : AuxNs627 (fun z => X (r * z)) := by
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
  have h_step_12493 : DifferentiableOn ℂ (deriv fun z => X (r * z)) (ball 0 r⁻¹) := hd.deriv isOpen_ball
  have hc : ContinuousOn (fun z => ‖deriv (fun z => X (r * z)) z‖ ^ 2) (closedBall 0 1) :=
    ((h_step_12493.continuousOn.mono hsub).norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma lin_indep_lem_67 {P m : ℕ} (v L : Fin m → AuxStruct22 P)
    (h : ∀ a b, L a ⬝ᵥ v b = if a = b then 1 else 0) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun w => L a ⬝ᵥ w) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma continuous_lem_145 (C : Pair N n) :
    Continuous fun p : AuxStruct22 N × (Fin n → AuxStruct22 C.R) => C.aux_sym_77 p.1 p.2 := by
  refine continuous_pi fun a => ?_
  induction a using Fin.cases with
  | zero =>
    simp only [Pair.aux_sym_77, Fin.cons_zero]
    exact continuous_pi fun b => (MvPolynomial.continuous_eval _).comp continuous_fst
  | succ j =>
    simp only [Pair.aux_sym_77, Fin.cons_succ]
    refine continuous_pi fun l => ?_
    simp only [aux_decl_119]
    have he : ∀ q : MvPolynomial (Fin N) ℂ, Continuous fun y : AuxStruct22 N => MvPolynomial.eval y q :=
      fun q => MvPolynomial.continuous_eval q
    have hc : ∀ i, Continuous fun p : AuxStruct22 N × (Fin n → AuxStruct22 C.R) => p.2 j i := fun i =>
      (continuous_apply i).comp ((continuous_apply j).comp continuous_snd)
    exact continuous_finsetSum _ fun i _ => (hc i).mul ((he _).comp continuous_fst)

private lemma continuous_of_complex_lem_27 (hG : sum_aux_7) (C : Pair N n) (δ : ℝ) (ψ : AuxStruct22 N → ℝ)
    (hψ : ContinuousOn ψ {0}ᶜ) (W : ℂ → AuxStruct22 N) (c : ℂ → Fin n → AuxStruct22 C.R) (s : Set ℂ)
    (hW : ContinuousOn W s) (hc : ContinuousOn c s) (hb : ∀ z ∈ s, C.AuxNs146 (W z) (c z)) :
    ContinuousOn (fun z => C.aux_sym_1459 δ ψ (W z) (c z)) s := by
  have hpos : ∀ z ∈ s, aux_decl_156 (C.aux_sym_77 (W z) (c z)) ≠ 0 := fun z hz =>
    (((hG C.P (n + 1)).1 (C.aux_sym_77 (W z) (c z))).2.1.2 (hb z hz).2).ne'
  have aux_sym_8036 : ∀ z ∈ s, W z ≠ 0 := fun z hz => (hb z hz).1.1
  have aux_sym_6589 : ContinuousOn (fun z => C.aux_sym_77 (W z) (c z)) s :=
    (continuous_lem_145 C).comp_continuousOn (s := s) (f := fun z => (W z, c z)) (hW.prodMk hc)
  unfold Pair.aux_sym_1459
  refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
  · exact continuousOn_const.mul ((continuous_lem_36.comp_continuousOn aux_sym_6589).log hpos)
  · exact continuousOn_const.mul
      ((continuous_lem_26.comp_continuousOn hW).log fun z hz => aux_ne_zero_lem_310 (aux_sym_8036 z hz))
  · exact hψ.comp hW fun z hz => aux_sym_8036 z hz

theorem aux_le_lem_7468 (hG : sum_aux_7) (hP : auxDef_3803) (hF : aux_decl_748)
    (hD : integralComplexDerivDef) (hT : complexDistDef_28) (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (hφ : auxDef_262 φ)
    (x : AuxStruct22 N) (hL : C.toPair.AuxNs337 δ x) :
    ∃ A, ∀ X, C.AuxNs331 x X → -A ≤ C.integralComplexDerivDef_2 δ φ X := by
  obtain ⟨aux_sym_2105, h_step_37854⟩ := hL
  have aux_sym_2575 := hF N n C δ φ hφ
  obtain ⟨h_step_14489, h_step_9225⟩ := aux_sym_2575.2.1
  obtain ⟨aux_sym_879, h_step_34884⟩ := hD N n C δ φ hφ
  refine ⟨aux_sym_2105 + 2 * h_step_14489, fun X hX => ?_⟩
  obtain ⟨c, hc, hX', hc0⟩ := complex_ne_zero_lem_19 hP C x X hX
  rw [← eq_of_complex_lem_227 hF C δ φ hφ X hX.1 c hc]
  set Y : ℂ → AuxStruct22 N := fun z => c • X z with h_step_47949
  have key : ∀ r ∈ Ioo (0 : ℝ) 1, -(aux_sym_2105 + 2 * h_step_14489) ≤ C.integralComplexDerivDef_2 δ φ (fun z => Y (↑(r * r) * z)) := by
    intro r hr
    have h_step_15310 := of_complex_deriv_lem_27 Y hX'.1.1 r hr
    have h_step_7554 : ∀ z ∈ closedBall (0 : ℂ) 1, Y (↑r * z) ∈ C.aux_sym_8060 := by
      intro z hz
      refine (hX'.1.2 _ ?_).1
      simp only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
      simp only [mem_closedBall, dist_zero_right] at hz
      nlinarith [hr.1, hr.2, norm_nonneg z]
    obtain ⟨T, hT'⟩ := hT N n C.toPair _ h_step_15310 h_step_7554
    obtain ⟨aux_sym_3044, L, h_step_43326⟩ := hT' r hr
    have h_step_55675 : (fun z : ℂ => Y (↑(r * r) * z)) = fun z => (fun z => Y (↑r * z)) (↑r * z) := by
      funext z
      simp only [Complex.ofReal_mul, mul_assoc]
    rw [← h_step_55675] at h_step_43326
    set W : ℂ → AuxStruct22 N := fun z => Y (↑(r * r) * z) with h_step_33335
    have hca : AnalyticOnNhd ℂ aux_sym_3044 (closedBall 0 1) := h_step_43326.2.2.1.1
    have h_step_42474 : AnalyticOnNhd ℂ W (closedBall 0 1) := h_step_43326.2.1.1
    have h_step_28823 : ∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs146 (W z) (aux_sym_3044 z) := fun z hz =>
      ⟨(h_step_43326.1 z hz).1, lin_indep_lem_67 _ (L z) (h_step_43326.1 z hz).2⟩
    have h_step_30850 : W 0 = x := by
      show Y (↑(r * r) * 0) = x
      rw [mul_zero]
      exact hc0
    have aux_sym_8976 := h_step_37854 W aux_sym_3044 h_step_42474 hca h_step_30850 h_step_28823
    have hchar := aux_sym_2575.2.2.2 W aux_sym_3044 h_step_42474 hca h_step_28823
    have h_step_16388 : ContinuousOn W (closedBall 0 1) := h_step_42474.continuousOn
    have hcc : ContinuousOn aux_sym_3044 (closedBall 0 1) := hca.continuousOn
    have hp0 : CircleIntegrable (fun z => C.aux_sym_1459 δ 0 (W z) (aux_sym_3044 z)) 0 1 :=
      ((continuous_of_complex_lem_27 hG C.toPair δ 0 continuousOn_const W aux_sym_3044 _ h_step_16388 hcc h_step_28823).mono
        sphere_subset_closedBall).circleIntegrable zero_le_one
    have aux_sym_8036 : ∀ z ∈ closedBall (0 : ℂ) 1, W z ≠ 0 := fun z hz => (h_step_28823 z hz).1.1
    have hφc : CircleIntegrable (fun z => φ (W z)) 0 1 :=
      ((hφ.1.continuousOn.comp h_step_16388 fun z hz => aux_sym_8036 z hz).mono sphere_subset_closedBall).circleIntegrable
        zero_le_one
    have hsplit : (fun z => C.aux_sym_1459 δ φ (W z) (aux_sym_3044 z)) = fun z => C.aux_sym_1459 δ 0 (W z) (aux_sym_3044 z) + φ (W z) := by
      funext z
      simp only [Pair.aux_sym_1459, Pi.zero_apply, add_zero]
    have h_step_1019 : C.aux_sym_1459 δ φ (W 0) (aux_sym_3044 0) = C.aux_sym_1459 δ 0 (W 0) (aux_sym_3044 0) + φ (W 0) := by
      simp only [Pair.aux_sym_1459, Pi.zero_apply, add_zero]
    rw [hchar, hsplit, Real.circleAverage_fun_add hp0 hφc, h_step_1019]
    have h_step_22642 : -h_step_14489 ≤ Real.circleAverage (fun z => φ (W z)) 0 1 := by
      calc -h_step_14489 = Real.circleAverage (fun _ => -h_step_14489) 0 1 := (Real.circleAverage_const _ _ _).symm
        _ ≤ _ := by
          refine Real.circleAverage_mono (circleIntegrable_const _ _ _) hφc fun z hz => ?_
          rw [abs_one] at hz
          exact (abs_le.1 (h_step_9225 (W z) (h_step_28823 z (sphere_subset_closedBall hz)).1).1).1
    have h_step_1004 : φ (W 0) ≤ h_step_14489 := (abs_le.1 (h_step_9225 (W 0) (h_step_28823 0 (mem_closedBall_self zero_le_one)).1).1).2
    rw [h_step_30850] at h_step_1004 ⊢
    linarith
  have hE : 0 ≤ aux_sym_1195 Y := setIntegral_nonneg measurableSet_ball fun z _ =>
    div_nonneg (aux_sym_7220 _) (aux_sym_7220 _)
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  set K : ℝ := |aux_sym_879| * aux_sym_1195 Y with hK
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) hE
  set t : ℝ := θ / (2 * (K + 1)) with ht
  have h_step_12154 : 0 < t := div_pos hθ (by linarith)
  have h2t : 2 * t * (K + 1) = θ := by
    rw [ht]
    field_simp
  set r : ℝ := Real.exp (-t) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hs : r * r ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hr0 hr0, by nlinarith⟩
  have aux_sym_5417 : -Real.log (r * r) = 2 * t := by
    rw [Real.log_mul hr0.ne' hr0.ne', hr, Real.log_exp]
    ring
  have h_step_51807 := (h_step_34884 x Y hX' (r * r) hs).2.2
  rw [aux_sym_5417] at h_step_51807
  have hk := key r ⟨hr0, hr1⟩
  have h_step_44602 : aux_sym_879 * aux_sym_1195 Y * (2 * t) ≤ K * (2 * t) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hE) (by linarith)
  have h_step_12115 : K * (2 * t) ≤ θ := by nlinarith
  have habs := (abs_sub_le_iff.1 h_step_51807).2
  linarith

end aux_sym_5167.AuxNs5459.AuxNs376.MeasureMvpolyNs24
