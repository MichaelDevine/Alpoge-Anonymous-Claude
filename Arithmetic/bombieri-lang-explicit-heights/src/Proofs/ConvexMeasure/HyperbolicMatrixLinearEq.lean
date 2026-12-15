import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Arithmetic2.Hyperbolic

private lemma matrix_linear_eq_lem_13148 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    derivDef_60 (f + g) y v = derivDef_60 f y v + derivDef_60 g y v := by
  have h1 : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz h_ne_zero_hyp_186
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (h_ne_zero_hyp_186.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold derivDef_60
  rw [h1.fderiv_eq, fderiv_add hf1 hg1]
  simp only [add_apply]
  ring

private lemma abs_lt_of_compact_lem (hL : IsMatrixExistsPred148) {n : ℕ} {Ω : Set (Space2 n)} {ρ : Space2 n → ℝ}
    (h_step_hyp_61992 : IsOpen Ω) (hρ : ContDiffOn ℝ ∞ ρ Ω) (h_le_hyp_790 : ∀ y ∈ Ω, ∀ v, 0 ≤ derivDef_60 ρ y v)
    (h_step_hyp_22892 : ∀ a, IsCompact {y ∈ Ω | ρ y ≤ a}) (c : ℝ) : IsCompactAbsExistsPred {y ∈ Ω | ρ y < c} := by
  set χ : ℝ → ℝ := fun t => (c - t)⁻¹
  have hderiv : ∀ t, t ≠ c → HasDerivAt χ (-(-1) / (c - t) ^ 2) t := fun t ht =>
    ((hasDerivAt_id t).const_sub c).inv (sub_ne_zero.2 (Ne.symm ht))
  have h_mem_hyp_2252 : ∀ t, t < c → 0 ≤ deriv χ t ∧ 0 ≤ deriv (deriv χ) t := by
    intro t ht
    have hct : 0 < c - t := sub_pos.2 ht
    refine ⟨?_, ?_⟩
    · rw [(hderiv t ht.ne).deriv]
      positivity
    · have heq : deriv χ =ᶠ[𝓝 t] fun s => ((c - s) ^ 2)⁻¹ := by
        filter_upwards [eventually_ne_nhds ht.ne] with s hs
        rw [(hderiv s hs).deriv]
        ring
      have hd : HasDerivAt (fun s => ((c - s) ^ 2)⁻¹)
          (-(2 * (c - t) ^ (2 - 1) * (-1)) / ((c - t) ^ 2) ^ 2) t :=
        (((hasDerivAt_id t).const_sub c).pow 2).inv (pow_ne_zero 2 hct.ne')
      rw [heq.deriv_eq, hd.deriv]
      have : 0 ≤ 2 * (c - t) ^ (2 - 1) := by positivity
      have : 0 ≤ ((c - t) ^ 2) ^ 2 := by positivity
      apply div_nonneg _ this
      linarith
  refine ⟨hρ.continuousOn.isOpen_inter_preimage h_step_hyp_61992 isOpen_Iio, fun y => χ (ρ y), ?_, ?_, ?_⟩
  · refine ((contDiffOn_const.sub (hρ.mono (sep_subset _ _))).inv ?_)
    intro y hy
    exact sub_ne_zero.2 (Ne.symm hy.2.ne)
  · intro y hy v
    have h_mem_hyp_240 : ContDiffAt ℝ 2 ρ y :=
      (hρ.contDiffAt (h_step_hyp_61992.mem_nhds hy.1)).of_le (by simp)
    have h_step_hyp_14052 : ContDiffAt ℝ 2 χ (ρ y) :=
      (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.2 (Ne.symm hy.2.ne))
    have key := hL.2.2.1 (Space2 n) χ ρ y v h_mem_hyp_240 h_step_hyp_14052
    change 0 ≤ derivDef_60 (χ ∘ ρ) y v
    rw [key]
    obtain ⟨h1, h2⟩ := h_mem_hyp_2252 (ρ y) hy.2
    have := h_le_hyp_790 y hy.1 v
    positivity
  · intro a
    rcases le_or_gt a 0 with ha | ha
    · convert isCompact_empty
      ext y
      exact ⟨fun hy => absurd hy.2 (not_le.2 (lt_of_le_of_lt ha (inv_pos.2 (sub_pos.2 hy.1.2)))),
        fun hy => hy.elim⟩
    · convert h_step_hyp_22892 (c - a⁻¹) using 1
      ext y
      constructor
      · rintro ⟨⟨hy, hyc⟩, hya⟩
        refine ⟨hy, ?_⟩
        have := (inv_le_comm₀ (sub_pos.2 hyc) ha).1 hya
        linarith
      · rintro ⟨hy, hya⟩
        have hia : 0 < a⁻¹ := inv_pos.2 ha
        have hyc : ρ y < c := by linarith
        refine ⟨⟨hy, hyc⟩, ?_⟩
        exact (inv_le_comm₀ (sub_pos.2 hyc) ha).2 (by linarith)

private lemma convex_measure_le_lem_2930 {n : ℕ} {ρ w : Space2 n → ℝ} {s B : ℝ} {y : Space2 n} (hρ : ConvexMeasureNs466 ρ)
    (hs : 0 < s) (hB : 0 ≤ B) (hw : ∀ z ∈ closedBall y s, w z ≤ B) : integralDef_14 ρ s w y ≤ B := by
  unfold integralDef_14
  by_cases hint : Integrable (fun ζ => ρ ζ * w (y + s • ζ))
  · have h_integrable_hyp_104 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; norm_num)
    calc ∫ ζ, ρ ζ * w (y + s • ζ) ≤ ∫ ζ, ρ ζ * B := by
          refine integral_mono hint (h_integrable_hyp_104.mul_const B) (fun ζ => ?_)
          by_cases hζ : ρ ζ = 0
          · simp [hζ]
          · have hmem : ζ ∈ ball (0 : Space2 n) 1 := hρ.2.2.1 (subset_tsupport _ hζ)
            rw [mem_ball_zero_iff] at hmem
            have hz : y + s • ζ ∈ closedBall y s := by
              rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
              exact mul_le_of_le_one_right hs.le hmem.le
            exact mul_le_mul_of_nonneg_left (hw _ hz) (hρ.2.1 ζ)
      _ = B := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
  · rw [integral_undef hint]
    exact hB

private lemma convex_measure_prop_of_diff_on_diff_lem_8 (hH : ConvexMeasureNs814) {n : ℕ} {Ω : Set (Space2 n)}
    {g : Space2 n → ℂ} {φ : Space2 n → ℝ} {W : ℕ → Space2 n → ℝ} {U : ℕ → Set (Space2 n)} {h : ℕ → Space2 n → ℂ}
    {M : ENNReal} (hM : M ≠ ⊤) (hg : ContinuousOn g Ω) (hφ : ContinuousOn φ Ω) (hU : ∀ k, IsOpen (U k))
    (hh : ∀ k, DifferentiableOn ℂ (h k) (U k))
    (hest : ∀ k, mass_2 (U k) (fun y => ‖g y - h k y‖ ^ 2) (φ + W k) ≤ M)
    (hloc : ∀ y ∈ Ω, ∃ r > 0, closedBall y r ⊆ Ω ∧ ∃ B, ∀ᶠ k in atTop, ball y r ⊆ U k ∧ ∀ z ∈ ball y r, W k z ≤ B) :
    ∀ y ∈ Ω, ∃ s > 0, ∃ b, ∀ᶠ k in atTop, DifferentiableOn ℂ (h k) (ball y s) ∧ ∀ z ∈ ball y s, ‖h k z‖ ≤ b := by
  intro y hy
  obtain ⟨r, hr, hsub, B, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hloc y hy
  obtain ⟨MatrixLinearNs774, h_mem_hyp_1704⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn (hg.mono hsub)
  obtain ⟨h_le_hyp_12708, h_step_hyp_57552⟩ := (isCompact_closedBall y r).exists_bound_of_continuousOn (hφ.mono hsub)
  set V : ENNReal := volume (ball (0 : Space2 n) (r / 2)) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ (by linarith)).ne'
  have h_ne_hyp_236 : V ≠ ⊤ := measure_ball_lt_top.ne
  set c₁ : ENNReal := ENNReal.ofReal (2 * MatrixLinearNs774 ^ 2)
  set c₂ : ENNReal := ENNReal.ofReal (2 * Real.exp (h_le_hyp_12708 + B))
  set A : ENNReal := c₁ * volume (ball y r) + c₂ * M with hA
  have h_le_hyp_8720 : A ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM⟩
  refine ⟨r / 2, by linarith, Real.sqrt (A.toReal / V.toReal), ?_⟩
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with k ⟨hball, h_step_hyp_11080⟩
  have h_le_hyp_1738 : ball y (r / 2) ⊆ U k := (ball_subset_ball (by linarith)).trans hball
  refine ⟨(hh k).mono h_le_hyp_1738, fun z hz => ?_⟩
  have h_step_hyp_25288 : ball z (r / 2) ⊆ ball y r := by
    refine ball_subset_ball' ?_
    have := mem_ball.1 hz
    linarith
  have h_eq_hyp_8354 := ((hH n (U k) (hU k)).1 (h k) (hh k)).2 z (r / 2) (by linarith) (h_step_hyp_25288.trans hball)
  rw [Measure.addHaar_ball_center] at h_eq_hyp_8354
  have matrix_linear_exists_lem_288 : ∀ x ∈ ball y r, ENNReal.ofReal (‖h k x‖ ^ 2) ≤
      c₁ + c₂ * ENNReal.ofReal (‖g x - h k x‖ ^ 2 * Real.exp (-(φ + W k) x)) := by
    intro x hx
    have hxc : x ∈ closedBall y r := ball_subset_closedBall hx
    have hgx : ‖g x‖ ≤ MatrixLinearNs774 := h_mem_hyp_1704 x hxc
    have h_step_hyp_52698 : φ x ≤ h_le_hyp_12708 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h_step_hyp_57552 x hxc)
    have hWx : W k x ≤ B := h_step_hyp_11080 x hx
    set d := ‖g x - h k x‖ ^ 2 with hd
    have core_arithmetic_exists_lem_828 : 0 ≤ d := by positivity
    have hsq : ‖h k x‖ ^ 2 ≤ 2 * MatrixLinearNs774 ^ 2 + 2 * d := by
      have h1 : ‖h k x‖ ≤ ‖g x‖ + ‖g x - h k x‖ := by
        have := norm_sub_le (g x) (g x - h k x)
        simpa using this
      have h2 : 0 ≤ ‖g x‖ := norm_nonneg _
      have e1 : ‖h k x‖ ^ 2 ≤ (‖g x‖ + ‖g x - h k x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have e2 : ‖g x‖ ^ 2 ≤ MatrixLinearNs774 ^ 2 := pow_le_pow_left₀ h2 hgx 2
      have matrix_linear_eq_lem_9940 : (‖g x‖ + ‖g x - h k x‖) ^ 2 ≤ 2 * ‖g x‖ ^ 2 + 2 * ‖g x - h k x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖g x‖ - ‖g x - h k x‖)]
      rw [hd]
      linarith
    have matrix_linear_eq_lem_5150 : d ≤ Real.exp (h_le_hyp_12708 + B) * (d * Real.exp (-(φ + W k) x)) := by
      have he : 1 ≤ Real.exp (h_le_hyp_12708 + B) * Real.exp (-(φ + W k) x) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        simp only [Pi.add_apply]
        linarith
      nlinarith
    calc ENNReal.ofReal (‖h k x‖ ^ 2)
        ≤ ENNReal.ofReal (2 * MatrixLinearNs774 ^ 2 + 2 * Real.exp (h_le_hyp_12708 + B) * (d * Real.exp (-(φ + W k) x))) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith
      _ = c₁ + c₂ * ENNReal.ofReal (d * Real.exp (-(φ + W k) x)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 2 * Real.exp (h_le_hyp_12708 + B)) (by positivity)]
  have hint : ∫⁻ x in ball z (r / 2), ENNReal.ofReal (‖h k x‖ ^ 2) ≤ A := by
    calc ∫⁻ x in ball z (r / 2), ENNReal.ofReal (‖h k x‖ ^ 2)
        ≤ ∫⁻ x in ball y r, ENNReal.ofReal (‖h k x‖ ^ 2) := lintegral_mono_set h_step_hyp_25288
      _ ≤ ∫⁻ x in ball y r, (c₁ + c₂ * ENNReal.ofReal (‖g x - h k x‖ ^ 2 * Real.exp (-(φ + W k) x))) :=
          setLIntegral_mono' measurableSet_ball matrix_linear_exists_lem_288
      _ = c₁ * volume (ball y r) +
            c₂ * ∫⁻ x in ball y r, ENNReal.ofReal (‖g x - h k x‖ ^ 2 * Real.exp (-(φ + W k) x)) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ A := by
          rw [hA]
          gcongr
          exact (lintegral_mono_set hball).trans (hest k)
  have hle : ENNReal.ofReal (‖h k z‖ ^ 2) ≤ A / V :=
    (ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl h_ne_hyp_236)).2 (h_eq_hyp_8354.trans hint)
  have h_eq_hyp_6764 : ‖h k z‖ ^ 2 ≤ A.toReal / V.toReal := by
    rw [← ENNReal.toReal_div]
    exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.div_ne_top h_le_hyp_8720 hV0)).1 hle
  calc ‖h k z‖ = Real.sqrt (‖h k z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (A.toReal / V.toReal) := Real.sqrt_le_sqrt h_eq_hyp_6764

theorem convex_measure_eq_lem_6762 : IsCoreArithmeticEqPred884 := by
  intro hL hH hS hW n Ω g F φ w h_step_hyp_61992 hw hD
  obtain ⟨h_step_hyp_28606, ρ, hρ, h_le_hyp_9478, h_mem_hyp_3336⟩ := h_step_hyp_61992
  obtain ⟨⟨b, hb⟩, h_step_hyp_57186⟩ := hS n
  have h_eq_hyp_4264 := h_step_hyp_57186 Ω w b h_step_hyp_28606 hw hb
  by_cases hM : mass_2 Ω F (w + φ) = ⊤
  · exact ⟨0, differentiableOn_const 0, by rw [hM, ENNReal.mul_top two_ne_zero]; exact le_top⟩
  obtain ⟨hgs, h_surj_hyp_32, hFc, h_step_hyp_7180⟩ := hD
  have h_cont_hyp_48 : ContinuousOn ρ Ω := hρ.continuousOn
  have hopen : ∀ c : ℝ, IsOpen {y ∈ Ω | ρ y < c} := fun c => h_cont_hyp_48.isOpen_inter_preimage h_step_hyp_28606 isOpen_Iio
  have hδ : ∀ k : ℕ, ∃ δ > 0, cthickening δ {y ∈ Ω | ρ y ≤ k + 1} ⊆ Ω := fun k =>
    (h_mem_hyp_3336 _).exists_cthickening_subset_open h_step_hyp_28606 (sep_subset _ _)
  choose δ h_lt_hyp_178 h_step_hyp_63060 using hδ
  set s : ℕ → ℝ := fun k => min (δ k) (1 / ((k : ℝ) + 1)) with h_step_hyp_21154
  have h_lt_hyp_1232 : ∀ k, 0 < s k := fun k => lt_min (h_lt_hyp_178 k) (by positivity)
  have hs0 : Tendsto s atTop (𝓝 0) :=
    squeeze_zero (fun k => (h_lt_hyp_1232 k).le) (fun k => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  have h_step_hyp_20018 : ∀ k : ℕ, ∀ y ∈ Ω, ρ y < k + 1 → closedBall y (s k) ⊆ Ω := fun k y hy h_mem_hyp_240 =>
    ((closedBall_subset_cthickening (show y ∈ {y ∈ Ω | ρ y ≤ (k : ℝ) + 1} from ⟨hy, h_mem_hyp_240.le⟩) _).trans (cthickening_mono (min_le_left _ _) _)).trans (h_step_hyp_63060 k)
  set W : ℕ → Space2 n → ℝ := fun k => integralDef_14 b (s k) w with h_step_hyp_22118
  have h_step_hyp_5974 : ∀ (k : ℕ) (y : Space2 n), y ∈ Ω → ρ y < k + 1 →
      ContDiffAt ℝ ∞ (W k) y ∧ w y ≤ W k y ∧ ∀ v, 0 ≤ derivDef_60 (W k) y v := fun k y hy h_mem_hyp_240 =>
    h_eq_hyp_4264.2 (s k) (h_lt_hyp_1232 k) y (h_step_hyp_20018 k y hy h_mem_hyp_240)
  have step : ∀ k : ℕ, ∃ h : Space2 n → ℂ, DifferentiableOn ℂ h (interior {y ∈ Ω | ρ y ≤ k}) ∧
      mass_2 (interior {y ∈ Ω | ρ y ≤ k}) (fun y => ‖g y - h y‖ ^ 2) (φ + W k) ≤ 2 * mass_2 Ω F (w + φ) := by
    intro k
    have hsub : {y ∈ Ω | ρ y < k + 1} ⊆ Ω := sep_subset _ _
    have hdom : CoreArithmeticNs2390 {y ∈ Ω | ρ y < k + 1} g F (φ + W k) := by
      refine ⟨hgs.mono hsub, (h_surj_hyp_32.mono hsub).add fun y hy => (h_step_hyp_5974 k y hy.1 hy.2).1.contDiffWithinAt,
        hFc.mono hsub, fun y hy => ⟨(h_step_hyp_7180 y hy.1).1, fun v => ?_⟩⟩
      have h_step_hyp_10300 : ContDiffAt ℝ 2 φ y := (h_surj_hyp_32.contDiffAt (h_step_hyp_28606.mem_nhds hy.1)).of_le (by simp)
      have h_exp_norm_hyp : ContDiffAt ℝ 2 (W k) y := (h_step_hyp_5974 k y hy.1 hy.2).1.of_le (by simp)
      rw [matrix_linear_eq_lem_13148 h_step_hyp_10300 h_exp_norm_hyp]
      have h1 := (h_step_hyp_7180 y hy.1).2 v
      have h2 := (h_step_hyp_5974 k y hy.1 hy.2).2.2 v
      exact ⟨by linarith [h1.1], h1.2.trans (mul_le_mul_of_nonneg_left (by linarith) (h_step_hyp_7180 y hy.1).1)⟩
    obtain ⟨h, hd, he⟩ := hW n {y ∈ Ω | ρ y < k + 1} {y ∈ Ω | ρ y ≤ k} g F (φ + W k)
      (abs_lt_of_compact_lem hL h_step_hyp_28606 hρ h_le_hyp_9478 h_mem_hyp_3336 _) (h_mem_hyp_3336 _) (fun y hy => ⟨hy.1, by linarith [hy.2]⟩) hdom
    refine ⟨h, hd, he.trans ?_⟩
    gcongr
    calc mass_2 {y ∈ Ω | ρ y < k + 1} F (φ + W k) ≤ mass_2 {y ∈ Ω | ρ y < k + 1} F (w + φ) := by
          refine setLIntegral_mono' (hopen _).measurableSet fun y hy => ENNReal.ofReal_le_ofReal ?_
          have := (h_step_hyp_5974 k y hy.1 hy.2).2.1
          simp only [Pi.add_apply]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (h_step_hyp_7180 y hy.1).1
      _ ≤ mass_2 Ω F (w + φ) := lintegral_mono_set hsub
  choose h h_step_hyp_59684 hest using step
  have h_step_hyp_29072 : ∀ k : ℕ, {y ∈ Ω | ρ y < k} ⊆ interior {y ∈ Ω | ρ y ≤ k} := fun k =>
    interior_maximal (fun y hy => ⟨hy.1, hy.2.le⟩) (hopen _)
  have hloc : ∀ y ∈ Ω, ∃ r > 0, closedBall y r ⊆ Ω ∧ ∃ B, ∀ᶠ k : ℕ in atTop,
      ball y r ⊆ interior {y ∈ Ω | ρ y ≤ k} ∧ ∀ z ∈ ball y r, W k z ≤ B := by
    intro y hy
    obtain ⟨r, hr, h_step_hyp_23228⟩ := nhds_basis_closedBall.mem_iff.1 (h_step_hyp_28606.mem_nhds hy)
    have h_le_hyp_1738 : closedBall y (r / 2) ⊆ closedBall y r := closedBall_subset_closedBall (half_le_self hr.le)
    refine ⟨r / 2, half_pos hr, h_le_hyp_1738.trans h_step_hyp_23228, ?_⟩
    have hK : IsCompact (closedBall y r) := isCompact_closedBall y r
    obtain ⟨val_lt_lem_206, h_mem_hyp_2510⟩ := (hw.1.1.mono h_step_hyp_23228).bddAbove_of_isCompact hK
    obtain ⟨IsAbsLtPred30, h_step_hyp_15746⟩ := hK.bddAbove_image (h_cont_hyp_48.mono h_step_hyp_23228)
    refine ⟨max val_lt_lem_206 0, ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop IsAbsLtPred30,
      hs0.eventually (gt_mem_nhds (half_pos hr))] with k schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694
    refine ⟨fun z hz => h_step_hyp_29072 k ?_, fun z hz => ?_⟩
    · have h_mem_hyp_3330 : z ∈ closedBall y r := h_le_hyp_1738 (ball_subset_closedBall hz)
      exact ⟨h_step_hyp_23228 h_mem_hyp_3330, (h_step_hyp_15746 (mem_image_of_mem ρ h_mem_hyp_3330)).trans_lt schemes_curves_mem_lem_272⟩
    · refine convex_measure_le_lem_2930 hb (h_lt_hyp_1232 k) (le_max_right _ _) fun x hx => ?_
      have hxK : x ∈ closedBall y r := by
        rw [mem_closedBall] at hx ⊢
        rw [mem_ball] at hz
        linarith [dist_triangle x z y]
      exact (h_mem_hyp_2510 (mem_image_of_mem w hxK)).trans (le_max_left _ _)
  have supp_coeff_le_of_mvpoly_poly_lem_80 := convex_measure_prop_of_diff_on_diff_lem_8 hH (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM) hgs.continuousOn h_surj_hyp_32.continuousOn
    (fun k => isOpen_interior) h_step_hyp_59684 hest hloc
  obtain ⟨H, σ, hσ, h_step_hyp_52890, hconv⟩ := (hH n Ω h_step_hyp_28606).2 h supp_coeff_le_of_mvpoly_poly_lem_80
  refine ⟨H, h_step_hyp_52890, ?_⟩
  set G : ℕ → Space2 n → ℝ≥0∞ := fun k => {y ∈ Ω | ρ y < k}.indicator
    fun y => ENNReal.ofReal (‖g y - h k y‖ ^ 2 * Real.exp (-(φ y + W k y))) with h_step_hyp_34592
  have h_measurable_hyp_80 : ∀ k, AEMeasurable (G (σ k)) (volume.restrict Ω) := by
    intro k
    refine ((aemeasurable_indicator_iff (hopen _).measurableSet).2 ?_).mono_measure Measure.restrict_le_self
    refine ContinuousOn.aemeasurable (ENNReal.continuous_ofReal.comp_continuousOn ?_) (hopen _).measurableSet
    have h_cont_hyp_88 : ContinuousOn (W (σ k)) {y ∈ Ω | ρ y < (σ k : ℕ)} := fun y hy =>
      (h_step_hyp_5974 (σ k) y hy.1 (by linarith [hy.2])).1.continuousAt.continuousWithinAt
    exact (((hgs.continuousOn.mono (sep_subset _ _)).sub ((h_step_hyp_59684 (σ k)).continuousOn.mono (h_step_hyp_29072 _))).norm.pow 2).mul
      (Real.continuous_exp.comp_continuousOn ((h_surj_hyp_32.continuousOn.mono (sep_subset _ _)).add h_cont_hyp_88).neg)
  have hlim : ∀ y ∈ Ω, Tendsto (fun k => G (σ k) y) atTop
      (𝓝 (ENNReal.ofReal (‖g y - H y‖ ^ 2 * Real.exp (-(w + φ) y)))) := by
    intro y hy
    have h_abs_lt_hyp_28 : Tendsto (fun k => ((σ k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun k => ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))))
        =ᶠ[atTop] fun k => G (σ k) y := by
      filter_upwards [h_abs_lt_hyp_28.eventually_gt_atTop (ρ y)] with k hk
      exact (indicator_of_mem (show y ∈ {y ∈ Ω | ρ y < (σ k : ℕ)} from ⟨hy, hk⟩)
        (fun y => ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))))).symm
    refine Tendsto.congr' matrix_linear_eq_of_mvpoly_poly_lem_12 (ENNReal.tendsto_ofReal ?_)
    have h_step_hyp_36098 : Tendsto (fun k => s (σ k)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hs0.comp hσ.tendsto_atTop, Eventually.of_forall fun k => h_lt_hyp_1232 _⟩
    have h_prod_eq_hyp_8 : Tendsto (fun k => W (σ k) y) atTop (𝓝 (w y)) := (h_eq_hyp_4264.1 y hy).comp h_step_hyp_36098
    have h_eq_hyp_7622 : Tendsto (fun k => h (σ k) y) atTop (𝓝 (H y)) := hconv.tendsto_at hy
    have := ((tendsto_const_nhds (x := g y)).sub h_eq_hyp_7622).norm.pow 2 |>.mul
      ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds (x := φ y)).add h_prod_eq_hyp_8).neg)
    rw [show -(w + φ) y = -(φ y + w y) by simp [add_comm]]
    exact this
  calc mass_2 Ω (fun y => ‖g y - H y‖ ^ 2) (w + φ) = ∫⁻ y in Ω, liminf (fun k => G (σ k) y) atTop :=
        setLIntegral_congr_fun h_step_hyp_28606.measurableSet fun y hy => ((hlim y hy).liminf_eq).symm
    _ ≤ liminf (fun k => ∫⁻ y in Ω, G (σ k) y) atTop := lintegral_liminf_le' h_measurable_hyp_80
    _ ≤ liminf (fun _ : ℕ => 2 * mass_2 Ω F (w + φ)) atTop := liminf_le_liminf (Eventually.of_forall fun k => ?_)
    _ = 2 * mass_2 Ω F (w + φ) := liminf_const _
  calc ∫⁻ y in Ω, G (σ k) y ≤ ∫⁻ y, G (σ k) y := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in {y ∈ Ω | ρ y < (σ k : ℕ)},
        ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))) :=
      lintegral_indicator (hopen _).measurableSet _
    _ ≤ ∫⁻ y in interior {y ∈ Ω | ρ y ≤ (σ k : ℕ)},
        ENNReal.ofReal (‖g y - h (σ k) y‖ ^ 2 * Real.exp (-(φ y + W (σ k) y))) := lintegral_mono_set (h_step_hyp_29072 _)
    _ ≤ 2 * mass_2 Ω F (w + φ) := hest (σ k)

end Arithmetic2.Hyperbolic
