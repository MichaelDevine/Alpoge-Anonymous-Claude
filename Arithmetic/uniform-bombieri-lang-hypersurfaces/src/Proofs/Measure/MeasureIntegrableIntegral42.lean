import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MeasureIntegrableNs12

variable {n : ℕ}

private def auxDef_7538 (u : AuxStruct22 n) : (AuxStruct22 n →L[ℝ] AuxStruct22 n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ u).comp (ContinuousLinearMap.apply ℝ (AuxStruct22 n →L[ℝ] ℝ) u)

private def sumDef_115 : (AuxStruct22 n →L[ℝ] AuxStruct22 n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (4 : ℝ)⁻¹ • ∑ j, (auxDef_7538 (aux_decl_1015 j) + auxDef_7538 (I • aux_decl_1015 j))

private theorem deriv_eq_lem_5 (f : AuxStruct22 n → ℝ) (y : AuxStruct22 n) :
    sumDef_164 f y = sumDef_115 (fderiv ℝ (fderiv ℝ f) y) := by
  have h : ∀ j, aux_sym_3547 f y (aux_decl_1015 j) = (fderiv ℝ (fderiv ℝ f) y (aux_decl_1015 j) (aux_decl_1015 j) +
      fderiv ℝ (fderiv ℝ f) y (I • aux_decl_1015 j) (I • aux_decl_1015 j)) / 4 := fun j => rfl
  simp only [sumDef_164, h, sumDef_115, FunLike.coe_smul, FunLike.coe_sum, FunLike.coe_add,
    Pi.smul_apply, Finset.sum_apply, Pi.add_apply, auxDef_7538, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem continuous_of_norm_lem {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ρ : AuxStruct22 n → ℝ} (h_step_43467 : Continuous ρ) {K : AuxStruct22 n → H} {W : Set (AuxStruct22 n)} (hW : IsOpen W)
    (hK : ContinuousOn K W) {x : AuxStruct22 n} {s : ℝ} (hx : ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ W) :
    Continuous (fun ζ => ρ ζ • K (x + s • ζ)) := by
  apply continuous_of_tsupport
  intro ζ hζ
  have hζ' : ζ ∈ tsupport ρ := tsupport_smul_subset_left _ _ hζ
  apply ContinuousAt.smul h_step_43467.continuousAt
  exact ContinuousAt.comp (f := fun ζ => x + s • ζ) (g := K)
    (hK.continuousAt (hW.mem_nhds (hx ζ hζ'))) (by fun_prop)

private theorem integral_deriv_of_continuous_lem {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ρ : AuxStruct22 n → ℝ} (h_step_43467 : Continuous ρ) (h_step_19964 : HasCompactSupport ρ) {G : AuxStruct22 n → F}
    {W : Set (AuxStruct22 n)} (hW : IsOpen W) (hG : ContDiffOn ℝ 1 G W) {s δ : ℝ} {z : AuxStruct22 n} (hδ : 0 < δ)
    (hsub : ∀ x ∈ closedBall z δ, ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ W) :
    HasFDerivAt (fun x => ∫ ζ, ρ ζ • G (x + s • ζ)) (∫ ζ, ρ ζ • fderiv ℝ G (z + s • ζ)) z := by
  have hKc : IsCompact (tsupport ρ) := h_step_19964
  have hLc : IsCompact ((fun p : AuxStruct22 n × AuxStruct22 n => p.1 + s • p.2) '' (closedBall z δ ×ˢ tsupport ρ)) :=
    ((isCompact_closedBall z δ).prod hKc).image (by fun_prop)
  have aux_sym_7648 : (fun p : AuxStruct22 n × AuxStruct22 n => p.1 + s • p.2) '' (closedBall z δ ×ˢ tsupport ρ) ⊆ W := by
    rintro _ ⟨⟨x, ζ⟩, ⟨hx, hζ⟩, rfl⟩
    exact hsub x hx ζ hζ
  have hG' : ContinuousOn (fderiv ℝ G) W := hG.continuousOn_fderiv_of_isOpen hW le_rfl
  obtain ⟨B, hB⟩ := hLc.exists_bound_of_continuousOn (hG'.mono aux_sym_7648)
  have hdiff : ∀ y ∈ W, HasFDerivAt G (fderiv ℝ G y) y := fun y hy =>
    (((hG.differentiableOn one_ne_zero) y hy).differentiableAt (hW.mem_nhds hy)).hasFDerivAt
  have hz : ∀ ζ ∈ tsupport ρ, z + s • ζ ∈ W := fun ζ hζ => hsub z (mem_closedBall_self hδ.le) ζ hζ
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball z δ) (bound := fun ζ => ‖ρ ζ‖ * B)
    (F' := fun x ζ => ρ ζ • fderiv ℝ G (x + s • ζ)) (ball_mem_nhds z hδ) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds z hδ] with x hx
    exact (continuous_of_norm_lem h_step_43467 hW hG.continuousOn
      (fun ζ hζ => hsub x (ball_subset_closedBall hx) ζ hζ)).aestronglyMeasurable
  · exact (continuous_of_norm_lem h_step_43467 hW hG.continuousOn hz).integrable_of_hasCompactSupport
      (h_step_19964.smul_right (f' := fun ζ => G (z + s • ζ)))
  · exact (continuous_of_norm_lem h_step_43467 hW hG' hz).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun ζ x hx => ?_)
    rw [norm_smul]
    by_cases hζ : ζ ∈ tsupport ρ
    · exact mul_le_mul_of_nonneg_left (hB _ ⟨(x, ζ), ⟨ball_subset_closedBall hx, hζ⟩, rfl⟩) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hζ]
      simp
  · exact (h_step_43467.integrable_of_hasCompactSupport h_step_19964).norm.mul_const B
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

theorem continuous_lem_156 {n : ℕ} {v : AuxStruct22 n → ℝ} {U : Set (AuxStruct22 n)} (hU : IsOpen U)
    (aux_sym_6589 : ∀ x ∈ U, ContDiffAt ℝ 2 v x) : ContinuousOn (sumDef_164 v) U := by
  have aux_sym_3543 : ContDiffOn ℝ 2 v U := fun x hx => (aux_sym_6589 x hx).contDiffWithinAt
  have h : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
    (aux_sym_3543.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
  have : sumDef_164 v = fun y => sumDef_115 (fderiv ℝ (fderiv ℝ v) y) := funext (deriv_eq_lem_5 v)
  rw [this]
  exact sumDef_115.continuous.comp_continuousOn h

private theorem aux_lem_17374 {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) : HasCompactSupport ρ :=
  (isCompact_closedBall (0 : AuxStruct22 n) 1).of_isClosed_subset (isClosed_tsupport ρ)
    (hρ.2.2.1.trans ball_subset_closedBall)

theorem eq_of_dist_lem_8 {n : ℕ} {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) {v : AuxStruct22 n → ℝ} {z : AuxStruct22 n}
    {s : ℝ} (hs : 0 < s) (aux_sym_6589 : ∀ x ∈ ball z s, ContDiffAt ℝ 2 v x) :
    sumDef_164 (aux_sym_3757 ρ s v) z = aux_sym_3757 ρ s (sumDef_164 v) z := by
  have h_step_43467 : Continuous ρ := hρ.1.continuous
  have h_step_19964 : HasCompactSupport ρ := aux_lem_17374 hρ
  obtain ⟨r', h_step_2462, hr'⟩ := exists_lt_subset_ball (isClosed_tsupport ρ) hρ.2.2.1
  set δ := s * (1 - r') / 2 with h_step_52427
  have hδ : 0 < δ := by
    have : 0 < 1 - r' := by linarith
    positivity
  have h_step_9839 : ∀ x ∈ closedBall z (2 * δ), ∀ ζ ∈ tsupport ρ, x + s • ζ ∈ ball z s := by
    intro x hx ζ hζ
    have h1 : ‖ζ‖ < r' := mem_ball_zero_iff.mp (hr' hζ)
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_eq_norm]
    calc ‖x + s • ζ - z‖ = ‖(x - z) + s • ζ‖ := by congr 1; abel
      _ ≤ ‖x - z‖ + ‖s • ζ‖ := norm_add_le _ _
      _ = ‖x - z‖ + s * ‖ζ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      _ < s := by nlinarith
  have aux_sym_3543 : ContDiffOn ℝ 2 v (ball z s) := fun x hx => (aux_sym_6589 x hx).contDiffWithinAt
  have hv1 : ContDiffOn ℝ 1 v (ball z s) := aux_sym_3543.of_le (by norm_num)
  have h_step_38058 : ContDiffOn ℝ 1 (fderiv ℝ v) (ball z s) := aux_sym_3543.fderiv_of_isOpen isOpen_ball (by norm_num)
  have h_step_35130 : ∀ x ∈ ball z δ,
      HasFDerivAt (aux_sym_3757 ρ s v) (∫ ζ, ρ ζ • fderiv ℝ v (x + s • ζ)) x := by
    intro x hx
    refine integral_deriv_of_continuous_lem h_step_43467 h_step_19964 isOpen_ball hv1 hδ (z := x) (fun x' hx' ζ hζ => h_step_9839 x' ?_ ζ hζ)
    rw [mem_closedBall] at hx' ⊢
    have := dist_triangle x' x z
    rw [mem_ball] at hx
    linarith
  have hfd : fderiv ℝ (aux_sym_3757 ρ s v) =ᶠ[𝓝 z] fun x => ∫ ζ, ρ ζ • fderiv ℝ v (x + s • ζ) := by
    filter_upwards [ball_mem_nhds z hδ] with x hx using (h_step_35130 x hx).fderiv
  have h_step_29447 := integral_deriv_of_continuous_lem h_step_43467 h_step_19964 isOpen_ball h_step_38058 hδ (z := z)
    (fun x' hx' ζ hζ => h_step_9839 x' (closedBall_subset_closedBall (by linarith) hx') ζ hζ)
  have h2 : fderiv ℝ (fderiv ℝ (aux_sym_3757 ρ s v)) z =
      ∫ ζ, ρ ζ • fderiv ℝ (fderiv ℝ v) (z + s • ζ) := by
    rw [hfd.fderiv_eq]
    exact h_step_29447.fderiv
  have aux_sym_8433 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (ball z s) :=
    h_step_38058.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hint : Integrable (fun ζ => ρ ζ • fderiv ℝ (fderiv ℝ v) (z + s • ζ)) :=
    (continuous_of_norm_lem h_step_43467 isOpen_ball aux_sym_8433
      (fun ζ hζ => h_step_9839 z (mem_closedBall_self (by linarith)) ζ hζ)).integrable_of_hasCompactSupport
      (h_step_19964.smul_right (f' := fun ζ => fderiv ℝ (fderiv ℝ v) (z + s • ζ)))
  rw [deriv_eq_lem_5, h2, ← sumDef_115.integral_comp_comm hint]
  simp only [map_smul, ← deriv_eq_lem_5, smul_eq_mul]
  rfl

private theorem measure_integral_of_ennreal_lem (g : AuxStruct22 n → ENNReal) (z : AuxStruct22 n) {s : ℝ} (hs : 0 < s) :
    volume (ball z s) * ∫⁻ ζ in ball (0 : AuxStruct22 n) 1, g (z + s • ζ) =
      volume (ball (0 : AuxStruct22 n) 1) * ∫⁻ x in ball z s, g x := by
  set T : AuxStruct22 n → AuxStruct22 n := fun ζ => z + s • ζ with h_step_53689
  have hT : MeasurableEmbedding T :=
    ((MeasurableEquiv.smul₀ s hs.ne').trans (MeasurableEquiv.addLeft z)).measurableEmbedding
  set c := ENNReal.ofReal |(s ^ Module.finrank ℝ (AuxStruct22 n))⁻¹|
  have aux_sym_5060 : Measure.map T volume = c • volume := by
    have : T = (fun x => z + x) ∘ (fun ζ => s • ζ) := rfl
    rw [this, ← Measure.map_map (measurable_const_add z) (measurable_const_smul s),
      Measure.map_addHaar_smul volume hs.ne', Measure.map_smul, (measurePreserving_add_left volume z).map_eq]
    exact (measurable_const_add z).aemeasurable
  have hpre : T ⁻¹' ball z s = ball 0 1 := by
    ext ζ
    simp only [T, mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs]
    exact mul_lt_iff_lt_one_right hs
  have hI : ∫⁻ ζ in ball (0 : AuxStruct22 n) 1, g (z + s • ζ) = c * ∫⁻ x in ball z s, g x := by
    rw [← hpre, ← hT.lintegral_map, ← hT.restrict_map, aux_sym_5060, Measure.restrict_smul, lintegral_smul_measure]
    rfl
  have hV : volume (ball (0 : AuxStruct22 n) 1) = c * volume (ball z s) := by
    rw [← hpre, ← hT.map_apply, aux_sym_5060]
    rfl
  rw [hI, hV]
  ring

theorem measure_integral_le_lem_2 {n : ℕ} {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (v : AuxStruct22 n → ℝ) (z : AuxStruct22 n) (s : ℝ), 0 < s →
      (∀ x ∈ ball z s, ContDiffAt ℝ 2 v x) → (∀ x ∈ ball z s, 0 ≤ sumDef_164 v x) →
        ENNReal.ofReal (sumDef_164 (aux_sym_3757 ρ s v) z) * volume (ball z s) ≤
          C * ∫⁻ x in ball z s, ENNReal.ofReal (sumDef_164 v x) := by
  have h_step_43467 : Continuous ρ := hρ.1.continuous
  have h_step_19964 : HasCompactSupport ρ := aux_lem_17374 hρ
  obtain ⟨M, hM⟩ := h_step_43467.bounded_above_of_compact_support h_step_19964
  refine ⟨ENNReal.ofReal M * volume (ball (0 : AuxStruct22 n) 1),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne, ?_⟩
  intro v z s hs aux_sym_6589 aux_sym_6778
  rw [eq_of_dist_lem_8 hρ hs aux_sym_6589]
  have hsupp : ∀ ζ ∈ tsupport ρ, z + s • ζ ∈ ball z s := by
    intro ζ hζ
    have h1 : ζ ∈ ball (0 : AuxStruct22 n) 1 := hρ.2.2.1 hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    rw [mem_ball_zero_iff] at h1
    nlinarith [norm_nonneg ζ]
  have aux_sym_7472 : ∀ ζ, ρ ζ ≠ 0 → ζ ∈ ball (0 : AuxStruct22 n) 1 ∧ z + s • ζ ∈ ball z s := fun ζ hζ =>
    ⟨hρ.2.2.1 (subset_tsupport _ hζ), hsupp ζ (subset_tsupport _ hζ)⟩
  have hnn : ∀ ζ, 0 ≤ ρ ζ * sumDef_164 v (z + s • ζ) := by
    intro ζ
    by_cases hζ : ρ ζ = 0
    · simp [hζ]
    · exact mul_nonneg (hρ.2.1 ζ) (aux_sym_6778 _ (aux_sym_7472 ζ hζ).2)
  have hcont : ContinuousOn (sumDef_164 v) (ball z s) := continuous_lem_156 isOpen_ball aux_sym_6589
  have hint : Integrable (fun ζ => ρ ζ * sumDef_164 v (z + s • ζ)) := by
    have := (continuous_of_norm_lem h_step_43467 isOpen_ball hcont hsupp).integrable_of_hasCompactSupport (μ := volume)
      (h_step_19964.smul_right (f' := fun ζ => sumDef_164 v (z + s • ζ)))
    simpa [smul_eq_mul] using this
  have aux_sym_6793 : ENNReal.ofReal (aux_sym_3757 ρ s (sumDef_164 v) z) ≤
      ENNReal.ofReal M * ∫⁻ ζ in ball (0 : AuxStruct22 n) 1, ENNReal.ofReal (sumDef_164 v (z + s • ζ)) := by
    rw [aux_sym_3757, ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun ζ => ?_
    by_cases hζ : ρ ζ = 0
    · simp [hζ]
    · obtain ⟨h1, h2⟩ := aux_sym_7472 ζ hζ
      rw [indicator_of_mem h1]
      have aux_sym_7333 : 0 ≤ M := (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hM ζ) |>.trans' (hρ.2.1 ζ)
      rw [← ENNReal.ofReal_mul aux_sym_7333]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (aux_sym_6778 _ h2))
      exact (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hM ζ)
  calc ENNReal.ofReal (aux_sym_3757 ρ s (sumDef_164 v) z) * volume (ball z s)
      ≤ ENNReal.ofReal M * (∫⁻ ζ in ball (0 : AuxStruct22 n) 1, ENNReal.ofReal (sumDef_164 v (z + s • ζ))) *
          volume (ball z s) := by gcongr
    _ = ENNReal.ofReal M * (volume (ball z s) *
          ∫⁻ ζ in ball (0 : AuxStruct22 n) 1, ENNReal.ofReal (sumDef_164 v (z + s • ζ))) := by ring
    _ = ENNReal.ofReal M * volume (ball (0 : AuxStruct22 n) 1) *
          ∫⁻ x in ball z s, ENNReal.ofReal (sumDef_164 v x) := by
      rw [measure_integral_of_ennreal_lem (fun x => ENNReal.ofReal (sumDef_164 v x)) z hs]
      ring

end aux_sym_5167.AuxNs5459.MeasureIntegrableNs12
