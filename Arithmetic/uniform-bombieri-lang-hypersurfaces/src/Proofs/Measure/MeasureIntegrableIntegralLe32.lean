import Proofs.Measure.MeasureMvpolyLinIndep

open MeasureTheory Metric Set Filter Topology
open scoped NNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_116

variable {ι : Type} [Fintype ι] {v : (ι → ℝ) → ℝ} {β : ι → ℝ}

private lemma deriv_le_lem_6 (aux_sym_6589 : ∀ x, 0 ≤ v x)
    (hβ : ∀ x, 0 < v x → DifferentiableAt ℝ v x → 0 ≤ fderiv ℝ v x β) {z : ι → ℝ}
    (hz : DifferentiableAt ℝ v z) : 0 ≤ fderiv ℝ v z β := by
  rcases (aux_sym_6589 z).lt_or_eq with h | h
  · exact hβ z h hz
  · have aux_sym_2099 : IsLocalMin v z := Filter.Eventually.of_forall fun w => h ▸ aux_sym_6589 w
    simp [aux_sym_2099.fderiv_eq_zero]

private lemma integral_dist_le_of_deriv_lem (aux_sym_6589 : ∀ x, 0 ≤ v x)
    (hβ : ∀ x, 0 < v x → DifferentiableAt ℝ v x → 0 ≤ fderiv ℝ v x β) (hcont : Continuous v)
    {K : ℝ≥0} {p : ι → ℝ} {ρ r δ : ℝ} (hK : LipschitzOnWith K v (ball p (2 * ρ)))
    (hr : r ≤ ρ) (hδ : δ * ‖β‖ ≤ ρ) {s : ℝ} (hs : s ∈ Ico 0 δ) :
    ∫ y in ball p r, v y ≤ ∫ y in ball p r, v (y + s • β) := by
  set μ := (volume : Measure (ι → ℝ)).restrict (ball p r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set Φ : ℝ → ℝ := fun u => ∫ y, v (y + u • β) ∂μ
  have hmem : ∀ y ∈ ball p r, ∀ u ∈ Ioo (-δ) δ, y + u • β ∈ ball p (2 * ρ) := by
    intro y hy u hu
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have hu' : |u| * ‖β‖ ≤ δ * ‖β‖ :=
      mul_le_mul_of_nonneg_right (abs_lt.2 ⟨hu.1, hu.2⟩).le (norm_nonneg _)
    calc ‖y + u • β - p‖ = ‖(y - p) + u • β‖ := by rw [add_sub_right_comm]
      _ ≤ ‖y - p‖ + |u| * ‖β‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ < 2 * ρ := by linarith
  have hdiff : ∀ u ∈ Ioo (-δ) δ, ∀ᵐ y ∂μ, DifferentiableAt ℝ v (y + u • β) := by
    intro u hu
    have h1 := hK.ae_differentiableWithinAt_of_mem (μ := volume)
    have h2 : ∀ᵐ y ∂(volume : Measure (ι → ℝ)), y + u • β ∈ ball p (2 * ρ) →
        DifferentiableWithinAt ℝ v (ball p (2 * ρ)) (y + u • β) :=
      (measurePreserving_add_right volume (u • β)).quasiMeasurePreserving.ae h1
    filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem measurableSet_ball] with y hy hyb
    have hm := hmem y hyb u hu
    exact (hy hm).differentiableAt (isOpen_ball.mem_nhds hm)
  have h_step_27680 : ∀ y : ι → ℝ, LipschitzWith ‖β‖₊ (fun w : ℝ => y + w • β) := by
    refine fun y => LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
      coe_nnnorm, mul_comm]
  have hcs : ∀ c : ι → ℝ, Continuous fun y => v (y + c) := fun c =>
    hcont.comp (continuous_id.add continuous_const)
  have hderiv : ∀ u ∈ Ioo (-δ) δ, HasDerivAt Φ (∫ y, fderiv ℝ v (y + u • β) β ∂μ) u := by
    intro u hu
    have hlip : ∀ y ∈ ball p r,
        LipschitzOnWith (K * ‖β‖₊) (fun w : ℝ => v (y + w • β)) (Ioo (-δ) δ) := fun y hy =>
      hK.comp (h_step_27680 y).lipschitzOnWith (fun w hw => hmem y hy w hw)
    refine (hasDerivAt_integral_of_dominated_loc_of_lip (F := fun w y => v (y + w • β))
      (bound := fun _ => ((K * ‖β‖₊ : ℝ≥0) : ℝ)) (isOpen_Ioo.mem_nhds hu)
      (Eventually.of_forall fun w => (hcs (w • β)).aestronglyMeasurable) ?_
      ((measurable_fderiv_apply_const ℝ v β).comp (measurable_add_const (u • β))).aestronglyMeasurable
      ?_ (integrable_const _) ?_).2
    · exact ((hcs (u • β)).continuousOn.integrableOn_compact
        (isCompact_closedBall p r)).mono_set ball_subset_closedBall
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      simpa only [Real.nnabs_coe] using hlip y hy
    · filter_upwards [hdiff u hu] with y hy
      simpa [Function.comp_def] using hy.hasFDerivAt.comp_hasDerivAt u
        (((hasDerivAt_id u).smul_const β).const_add y)
  have hmono : MonotoneOn Φ (Ioo (-δ) δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    rw [(hderiv u (interior_subset hu)).deriv]
    exact integral_nonneg_of_ae ((hdiff u (interior_subset hu)).mono fun y hy =>
      deriv_le_lem_6 aux_sym_6589 hβ hy)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have := hmono h0 ⟨by linarith [hs.1, hs.2], hs.2⟩ hs.1
  simpa [Φ] using this

private lemma le_of_deriv_lem (aux_sym_6589 : ∀ x, 0 ≤ v x)
    (hβ : ∀ x, 0 < v x → DifferentiableAt ℝ v x → 0 ≤ fderiv ℝ v x β) (hL : LocallyLipschitz v)
    (p : ι → ℝ) : ∃ δ > (0 : ℝ), ∀ s ∈ Ico 0 δ, v p ≤ v (p + s • β) := by
  obtain ⟨K, U, hU, hKU⟩ := hL p
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  have hcont := hL.continuous
  have hK : LipschitzOnWith K v (ball p (2 * (ε / 2))) :=
    hKU.mono (by rwa [mul_div_cancel₀ _ two_ne_zero])
  refine ⟨ε / 2 / (‖β‖ + 1), by positivity, fun s hs => ?_⟩
  have hδ : ε / 2 / (‖β‖ + 1) * ‖β‖ ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg β]
  by_contra hlt
  push Not at hlt
  set G : (ι → ℝ) → ℝ := fun y => v (y + s • β) - v y with h_step_15761
  have h_step_32086 : Continuous G := (hcont.comp (continuous_id.add (continuous_const (y := s • β)))).sub hcont
  have h_step_15045 : G p < 0 := sub_neg.2 hlt
  obtain ⟨r, hr, h_step_43169⟩ := Metric.eventually_nhds_iff.1
    (h_step_32086.continuousAt.eventually (gt_mem_nhds (by linarith : G p < G p / 2)))
  set r' := min r (ε / 2)
  have hr' : 0 < r' := lt_min hr (by positivity)
  have hle := integral_dist_le_of_deriv_lem aux_sym_6589 hβ hcont hK (min_le_right r (ε / 2)) hδ hs
  have h_step_29459 : IntegrableOn (fun y => v (y + s • β)) (ball p r') :=
    ((hcont.comp (continuous_id.add (continuous_const (y := s • β)))).continuousOn.integrableOn_compact
      (isCompact_closedBall p r')).mono_set ball_subset_closedBall
  have h_step_45232 : IntegrableOn v (ball p r') :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall p r')).mono_set
      ball_subset_closedBall
  have hpos : 0 < (volume : Measure (ι → ℝ)).real (ball p r') :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hr').ne' measure_ball_lt_top.ne
  have hmono : ∫ y in ball p r', G y ≤ ∫ _ in ball p r', G p / 2 :=
    setIntegral_mono_on (h_step_29459.sub h_step_45232) (integrableOn_const measure_ball_lt_top.ne)
      measurableSet_ball fun y hy => (h_step_43169 (lt_of_lt_of_le hy (min_le_left _ _))).le
  rw [h_step_15761, integral_sub h_step_29459 h_step_45232, setIntegral_const, smul_eq_mul] at hmono
  nlinarith

theorem aux_lem_5188 : derivDef_3 := by
  intro ι _ v β hL aux_sym_6589 hβ x t ht
  set S := {u : ℝ | v x ≤ v (x + u • β)}
  have hS : IsClosed S := isClosed_le continuous_const
    (hL.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hsub : Icc 0 t ⊆ S := by
    refine (hS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin (by simp [S]) ?_
    rintro u ⟨hu, -⟩
    obtain ⟨δ, hδ, h_step_29792⟩ := le_of_deriv_lem aux_sym_6589 hβ hL (x + u • β)
    refine mem_of_superset (Ico_mem_nhdsGT (lt_add_of_pos_right u hδ)) fun w hw => ?_
    have := h_step_29792 (w - u) ⟨sub_nonneg.2 hw.1, by linarith [hw.2]⟩
    rw [add_assoc, ← add_smul, add_sub_cancel] at this
    exact hu.trans this
  exact hsub ⟨ht, le_rfl⟩

end aux_sym_5167.aux_sym_7962.aux_sym_116
