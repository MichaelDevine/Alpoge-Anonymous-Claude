import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureIntegrableMatrix3

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459

variable {N n : ℕ}

namespace MeasurableMeasureNs98

private lemma continuous_lem_26 : Continuous (aux_sym_1914 : AuxStruct22 N → ℝ) := by
  unfold aux_sym_1914; fun_prop

private lemma aux_sym_6697 (v : AuxStruct22 N) : 0 ≤ aux_sym_1914 v := by
  unfold aux_sym_1914; positivity

private lemma aux_lt_lem_989 {v : AuxStruct22 N} (aux_sym_6589 : v ≠ 0) : 0 < aux_sym_1914 v := by
  unfold aux_sym_1914
  obtain ⟨i, hi⟩ := Function.ne_iff.mp aux_sym_6589
  have hi' : 0 < ‖v i‖ ^ 2 := pow_pos (norm_pos_iff.mpr hi) 2
  exact lt_of_lt_of_le hi' (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i))

private lemma continuous_lem_222 (y : AuxStruct22 N) : Continuous (aux_decl_566 y) := by
  unfold aux_decl_566 aux_sym_1914 dotProduct; fun_prop

private lemma aux_le_lem_10161 {b e c s : ℝ} (he : 0 ≤ e) (aux_sym_7728 : e ≤ c) (hs : 0 ≤ s) :
    b * e * s ≤ |b| * c * s := by
  apply mul_le_mul_of_nonneg_right _ hs
  exact (mul_le_mul_of_nonneg_right (le_abs_self b) he).trans (mul_le_mul_of_nonneg_left aux_sym_7728 (abs_nonneg b))

theorem frequently_filter_le_of_complex_lem (hG : sum_aux_7) (hF : aux_decl_748) (hD : integralComplexDerivDef)
    (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (hφ : auxDef_262 φ) (x : AuxStruct22 N) (ε L : ℝ) (hε : 0 < ε)
    (X : ℕ → ℂ → AuxStruct22 N) (hX : ∀ k, C.AuxNs331 x (X k)) (h_step_54353 : ∀ k, X k 0 = x) (h_step_54773 : ∀ k, aux_sym_1195 (X k) ≤ L)
    (Y : ℂ → AuxStruct22 N) (hY : DifferentiableOn ℂ Y (ball 0 1)) (h_step_48024 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.aux_sym_8060)
    (hconv : TendstoLocallyUniformlyOn X Y atTop (ball 0 1)) :
    C.AuxNs331 x Y ∧ ∀ θ > 0, ∃ᶠ k in atTop, C.aux_sym_5421 δ φ ε (X k) ≤ C.aux_sym_5421 δ φ ε Y + θ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_step_37235 : ∀ k, DifferentiableOn ℂ (X k) (ball 0 1) := fun k => (hX k).1.1
  have aux_sym_2202 : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => X k z) atTop (𝓝 (Y z)) := fun z hz => hconv.tendsto_at hz
  have hderiv : TendstoLocallyUniformlyOn (deriv ∘ X) (deriv Y) atTop (ball 0 1) :=
    hconv.deriv (Eventually.of_forall h_step_37235) isOpen_ball
  have h_step_38723 : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => deriv (X k) z) atTop (𝓝 (deriv Y z)) :=
    fun z hz => hderiv.tendsto_at hz
  have h_step_33655 : Y 0 = x := by
    have h := aux_sym_2202 0 h0
    simp only [h_step_54353] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  set f : ℕ → ℂ → ℝ := fun k z => aux_sym_1914 (deriv (X k) z) / aux_sym_1914 (X k z) with hf
  set g : ℂ → ℝ := fun z => aux_sym_1914 (deriv Y z) / aux_sym_1914 (Y z) with hg
  have hfg : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => f k z) atTop (𝓝 (g z)) := by
    intro z hz
    exact ((continuous_lem_26.tendsto _).comp (h_step_38723 z hz)).div ((continuous_lem_26.tendsto _).comp (aux_sym_2202 z hz))
      (aux_lt_lem_989 (h_step_48024 z hz).1).ne'
  have h_step_101 : ∀ k z, 0 ≤ f k z := fun k z => div_nonneg (aux_sym_6697 _) (aux_sym_6697 _)
  have h_step_10590 : ∀ z, 0 ≤ g z := fun z => div_nonneg (aux_sym_6697 _) (aux_sym_6697 _)
  set μ := volume.restrict (ball (0 : ℂ) 1) with hμ
  have hfi : ∀ k, Integrable (f k) μ := fun k => (hX k).2.2
  have hae : ∀ᵐ z ∂μ, z ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
  have hgm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hfi k).aestronglyMeasurable)
      (hae.mono fun z hz => hfg z hz)
  have h_step_55144 : ∀ k, ∫⁻ z, ENNReal.ofReal (f k z) ∂μ = ENNReal.ofReal (aux_sym_1195 (X k)) := fun k =>
    (ofReal_integral_eq_lintegral_ofReal (hfi k) (Eventually.of_forall (h_step_101 k))).symm
  have h_step_32421 : ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≤ liminf (fun k => ENNReal.ofReal (aux_sym_1195 (X k))) atTop := by
    calc ∫⁻ z, ENNReal.ofReal (g z) ∂μ = ∫⁻ z, liminf (fun k => ENNReal.ofReal (f k z)) atTop ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [hae] with z hz
          exact (((ENNReal.continuous_ofReal.tendsto _).comp (hfg z hz)).liminf_eq).symm
      _ ≤ liminf (fun k => ∫⁻ z, ENNReal.ofReal (f k z) ∂μ) atTop :=
          lintegral_liminf_le' (fun k => (hfi k).aemeasurable.ennreal_ofReal)
      _ = liminf (fun k => ENNReal.ofReal (aux_sym_1195 (X k))) atTop := by simp_rw [h_step_55144]
  have h_step_15415 : liminf (fun k => ENNReal.ofReal (aux_sym_1195 (X k))) atTop ≤ ENNReal.ofReal L :=
    liminf_le_of_frequently_le' (Frequently.of_forall fun k => ENNReal.ofReal_le_ofReal (h_step_54773 k))
  have hgi : Integrable g μ := by
    refine ⟨hgm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h_step_10590)]
    exact (h_step_32421.trans h_step_15415).trans_lt ENNReal.ofReal_lt_top
  have h_step_23228 : C.AuxNs331 x Y := ⟨⟨hY, h_step_48024⟩, ⟨1, by rw [one_smul, h_step_33655]⟩, hgi⟩
  have h_step_38122 : ENNReal.ofReal (aux_sym_1195 Y) = ∫⁻ z, ENNReal.ofReal (g z) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall h_step_10590)
  have h_step_28638 : ∀ k, 0 ≤ aux_sym_1195 (X k) := fun k => integral_nonneg (h_step_101 k)
  have h_step_32652 : 0 ≤ aux_sym_1195 Y := integral_nonneg h_step_10590
  have h_step_26695 : ∀ t > 0, ∀ᶠ k in atTop, aux_sym_1195 Y - t ≤ aux_sym_1195 (X k) := by
    intro t ht
    by_cases hpos : aux_sym_1195 Y - t ≤ 0
    · exact Eventually.of_forall fun k => hpos.trans (h_step_28638 k)
    · replace hpos := not_le.mp hpos
      have hlt : ENNReal.ofReal (aux_sym_1195 Y - t) < liminf (fun k => ENNReal.ofReal (aux_sym_1195 (X k))) atTop := by
        calc ENNReal.ofReal (aux_sym_1195 Y - t) < ENNReal.ofReal (aux_sym_1195 Y) :=
              (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
          _ ≤ _ := h_step_38122 ▸ h_step_32421
      filter_upwards [eventually_lt_of_lt_liminf hlt] with k hk
      exact ((ENNReal.ofReal_lt_ofReal_iff' ).1 hk).1.le
  have h_step_2681 : Tendsto (fun k => aux_decl_566 (X k 0) (deriv (X k) 0)) atTop (𝓝 (aux_decl_566 (Y 0) (deriv Y 0))) := by
    simp only [h_step_54353, h_step_33655]
    exact ((continuous_lem_222 x).tendsto _).comp (h_step_38723 0 h0)
  obtain ⟨b, hb⟩ := hD N n C δ φ hφ
  have h_step_1809 : ∀ t > 0, ∀ᶠ k in atTop, C.integralComplexDerivDef_2 δ φ Y ≤ C.integralComplexDerivDef_2 δ φ (X k) + t := by
    intro t ht
    set K := |b| * (|L| + aux_sym_1195 Y) with hK
    have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg b) (add_nonneg (abs_nonneg L) h_step_32652)
    set s := t / (4 * (K + 1)) with hs
    have hs0 : 0 < s := by positivity
    have hKs : K * s ≤ t / 4 := by
      rw [hs, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    set r := Real.exp (-s) with hr
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith⟩
    have h_step_23593 : -Real.log r = s := by rw [hr, Real.log_exp, neg_neg]
    have hlim := MeasureIntegrableNs43.tendsto_nhds_of_complex_lem_10 hF C δ φ hφ X Y (fun k => (hX k).1)
      ⟨hY, h_step_48024⟩ hconv r hr1
    have aux_sym_398 := hlim.eventually (Ioi_mem_nhds (by linarith : C.integralComplexDerivDef_2 δ φ (fun z => Y (r * z)) - t / 4 <
      C.integralComplexDerivDef_2 δ φ (fun z => Y (r * z))))
    filter_upwards [aux_sym_398] with k hk
    have h_step_5450 := abs_le.mp (hb x Y h_step_23228 r hr1).2.2
    have h_step_2843 := abs_le.mp (hb x (X k) (hX k) r hr1).2.2
    rw [h_step_23593] at h_step_5450 h_step_2843
    have h1 : b * aux_sym_1195 Y * s ≤ |b| * aux_sym_1195 Y * s := aux_le_lem_10161 h_step_32652 le_rfl hs0.le
    have h2 : b * aux_sym_1195 (X k) * s ≤ |b| * |L| * s := aux_le_lem_10161 (h_step_28638 k) ((h_step_54773 k).trans (le_abs_self L)) hs0.le
    have h3 : K * s = |b| * |L| * s + |b| * aux_sym_1195 Y * s := by rw [hK]; ring
    linarith [h_step_5450.1, h_step_5450.2, h_step_2843.1, h_step_2843.2]
  refine ⟨h_step_23228, fun θ hθ => ?_⟩
  have h1 := h_step_2681.eventually (Iio_mem_nhds (by linarith : aux_decl_566 (Y 0) (deriv Y 0) <
    aux_decl_566 (Y 0) (deriv Y 0) + θ / 3))
  have h2 := h_step_1809 (θ / 3) (by positivity)
  have h3 := h_step_26695 (θ / (3 * ε)) (by positivity)
  refine Eventually.frequently ?_
  filter_upwards [h1, h2, h3] with k aux_sym_6640 aux_sym_969 aux_sym_9068
  have h4 : ε * (aux_sym_1195 Y - θ / (3 * ε)) ≤ ε * aux_sym_1195 (X k) := mul_le_mul_of_nonneg_left aux_sym_9068 hε.le
  have h5 : ε * (θ / (3 * ε)) = θ / 3 := by field_simp
  rw [mul_sub, h5] at h4
  unfold aux_sym_1527.aux_sym_5421
  linarith

end MeasurableMeasureNs98

end aux_sym_5167.AuxNs5459
