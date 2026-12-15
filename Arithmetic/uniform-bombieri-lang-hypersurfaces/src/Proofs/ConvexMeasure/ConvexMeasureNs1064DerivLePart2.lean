import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1064

open Arithmetic2.Hyperbolic

private lemma deriv_le_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (artin_galois_exists_of_submodule_matrix_lem : IsLocalMin f y) (u : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) y u u := by
  by_contra h_eventually_hyp_108
  have hneg : fderiv ℝ (fderiv ℝ f) y u u < 0 := lt_of_not_ge h_eventually_hyp_108
  set D := fderiv ℝ (fderiv ℝ f) y
  have hγ : Continuous fun t : ℝ => y + t • u := by fun_prop
  have h_le_hyp_8336 : (fun t : ℝ => y + t • u) 0 = y := by simp
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg : HasDerivAt (fun t : ℝ => fderiv ℝ f (y + t • u) u) (D u u) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => y + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
    have h2 : HasFDerivAt (fderiv ℝ f) D ((fun t : ℝ => y + t • u) 0) := by
      rw [h_le_hyp_8336]; exact hdiff.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    exact h4
  have hg0 : fderiv ℝ f (y + (0 : ℝ) • u) u = 0 := by
    simp [artin_galois_exists_of_submodule_matrix_lem.fderiv_eq_zero]
  have h_step_hyp_49996 := hasDerivAt_iff_tendsto_slope.1 hg
  have h_eventually_hyp_108 : ∀ᶠ t in 𝓝[>] (0 : ℝ), fderiv ℝ f (y + t • u) u < 0 := by
    have h := (h_step_hyp_49996.mono_left (nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) =>
      (ne_of_gt ht : t ≠ 0)))).eventually (gt_mem_nhds hneg)
    filter_upwards [h, self_mem_nhdsWithin] with t ht h_lt_hyp_462
    rw [slope_def_field, hg0, sub_zero, sub_zero] at ht
    exact ((div_neg_iff.1 ht).resolve_left (fun h => absurd h.2 (not_lt.2 (le_of_lt h_lt_hyp_462)))).1
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (y + t • u) := by
    have := hγ.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.eventually (hf.eventually (by simp))
  have h_eventually_hyp_196 : ∀ᶠ t in 𝓝 (0 : ℝ), f y ≤ f (y + t • u) := by
    have := hγ.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.eventually artin_galois_exists_of_submodule_matrix_lem
  have core_arithmetic_eq_lem_7230 : ∀ᶠ t in 𝓝[>] (0 : ℝ), fderiv ℝ f (y + t • u) u < 0 ∧
      ContDiffAt ℝ 2 f (y + t • u) ∧ f y ≤ f (y + t • u) := by
    filter_upwards [h_eventually_hyp_108, nhdsWithin_le_nhds matrix_linear_eq_of_mvpoly_poly_lem_12, nhdsWithin_le_nhds h_eventually_hyp_196] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ε, hε', h_lt_hyp_750⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 core_arithmetic_eq_lem_7230
  have hε : 0 < ε := hε'
  have hφ : ∀ t, ContDiffAt ℝ 2 f (y + t • u) →
      HasDerivAt (fun s : ℝ => f (y + s • u)) (fderiv ℝ f (y + t • u) u) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => y + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add y
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t h1
  set t := ε / 2
  have matrix_linear_exists_lem_1318 : 0 < t := by positivity
  have h_eq_hyp_2690 : t ∈ Ioo 0 ε := ⟨matrix_linear_exists_lem_1318, by simp [t]; linarith⟩
  obtain ⟨ξ, hξ, h_step_hyp_26808⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => f (y + s • u))
    (fun s => fderiv ℝ f (y + s • u) u) matrix_linear_exists_lem_1318
    (by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with h | h
      · subst h
        have : ContDiffAt ℝ 2 f (y + (0 : ℝ) • u) := by simpa using hf
        exact (hφ 0 this).continuousAt.continuousWithinAt
      · exact (hφ s (h_lt_hyp_750 ⟨h, lt_of_le_of_lt hs.2 h_eq_hyp_2690.2⟩).2.1).continuousAt.continuousWithinAt)
    (fun s hs => hφ s (h_lt_hyp_750 ⟨hs.1, lt_trans hs.2 h_eq_hyp_2690.2⟩).2.1)
  have h_eq_hyp_962 := (h_lt_hyp_750 ⟨hξ.1, lt_trans hξ.2 h_eq_hyp_2690.2⟩).1
  have hle := (h_lt_hyp_750 h_eq_hyp_2690).2.2
  rw [h_step_hyp_26808] at h_eq_hyp_962
  simp only [zero_smul, add_zero, sub_zero] at h_eq_hyp_962
  have : f (y + t • u) - f y < 0 := by
    have := (div_neg_iff.1 h_eq_hyp_962)
    rcases this with h | h
    · exact absurd h.2 (not_lt.2 matrix_linear_exists_lem_1318.le)
    · exact h.1
  linarith

private lemma convex_measure_le_lem_1168 {n : ℕ} {Q ψ : Space2 n → ℝ} {y : Space2 n}
    (hQ : ContDiffAt ℝ 2 Q y) (hψ : ContDiff ℝ ∞ ψ) (hmax : IsLocalMax (Q - ψ) y) (v : Space2 n) :
    derivDef_60 Q y v ≤ derivDef_60 ψ y v := by
  have h_step_hyp_6334 : ContDiffAt ℝ 2 ψ y := hψ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hf : ContDiffAt ℝ 2 (ψ - Q) y := h_step_hyp_6334.sub hQ
  have artin_galois_exists_of_submodule_matrix_lem : IsLocalMin (ψ - Q) y := by
    unfold IsLocalMax IsMaxFilter at hmax
    unfold IsLocalMin IsMinFilter
    filter_upwards [hmax] with z hz
    simp only [Pi.sub_apply] at hz ⊢
    linarith
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : fderiv ℝ (ψ - Q) =ᶠ[𝓝 y] fun z => fderiv ℝ ψ z - fderiv ℝ Q z := by
    filter_upwards [hQ.eventually (by simp)] with z hz
    exact fderiv_sub (hψ.contDiffAt.differentiableAt (by simp)) (hz.differentiableAt (by norm_num))
  have hd : fderiv ℝ (fderiv ℝ (ψ - Q)) y = fderiv ℝ (fderiv ℝ ψ) y - fderiv ℝ (fderiv ℝ Q) y := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq]
    exact fderiv_sub ((h_step_hyp_6334.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      ((hQ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have h1 := deriv_le_lem hf artin_galois_exists_of_submodule_matrix_lem v
  have h2 := deriv_le_lem hf artin_galois_exists_of_submodule_matrix_lem (I • v)
  rw [hd] at h1 h2
  simp only [FunLike.coe_sub, Pi.sub_apply] at h1 h2
  unfold derivDef_60
  linarith

private lemma complex_analytic_prop_lem_38 (hP : IsConvexMeasureIffPred16) {n : ℕ} {Ω : Set (Space2 n)} {Q : Space2 n → ℝ}
    (h_step_hyp_61992 : IsOpen Ω) (hQ : ∀ z ∈ Ω, ContDiffAt ℝ 2 Q z ∧ ∀ v, 0 ≤ derivDef_60 Q z v) : IsConvexMeasureLePred104 Ω Q := by
  have hw : ConvexMeasureNs1542 Ω Q := by
    refine ⟨fun z hz => (hQ z hz).1.continuousAt.upperSemicontinuousAt.upperSemicontinuousWithinAt _,
      fun z hz => ⟨Q z - 1, ?_⟩⟩
    exact (hQ z hz).1.continuousAt.eventually (lt_mem_nhds (by linarith : Q z - 1 < Q z)) |>.mono
      fun _ h => h.le
  refine (hP n Ω Q h_step_hyp_61992 hw).1 ?_
  intro y hy ψ hψ hmax v
  exact le_trans ((hQ y hy).2 v) (convex_measure_le_lem_1168 (hQ y hy).1 hψ hmax v)

private lemma abs_exists_lem_274 {F : ℝ → ℝ} (hF : ∀ θ, ∃ B, ∀ᶠ x in 𝓝 θ, |F x| ≤ B) (a b : ℝ) :
    ∃ B, ∀ x ∈ Icc a b, |F x| ≤ B := by
  refine (isCompact_Icc (a := a) (b := b)).induction_on (p := fun t => ∃ B, ∀ x ∈ t, |F x| ≤ B)
    ⟨0, by simp⟩ (fun s t hst ⟨B, hB⟩ => ⟨B, fun x hx => hB x (hst hx)⟩)
    (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', fun x hx => hx.elim (fun h => (hB x h).trans (le_max_left _ _))
      (fun h => (hB' x h).trans (le_max_right _ _))⟩) ?_
  intro x _
  obtain ⟨B, hB⟩ := hF x
  exact ⟨{z | |F z| ≤ B}, mem_nhdsWithin_of_mem_nhds hB, B, fun z hz => hz⟩

private lemma integrable_eq_lem_8 {n : ℕ} {Ω : Set (Space2 n)} {W : Space2 n → ℝ} (hW : IsConvexMeasureLePred104 Ω W)
    {y v : Space2 n} (hdisc : ∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) :
    CircleIntegrable (fun ζ => W (y + ζ • v)) 0 1 := by
  set γ : ℝ → Space2 n := fun θ => y + circleMap 0 1 θ • v
  have h_step_hyp_3590 : Continuous γ := by
    have := continuous_circleMap (0 : ℂ) 1
    fun_prop
  have h_integral_hyp_46 : ∀ θ, γ θ ∈ Ω := fun θ => hdisc _ (by simp)
  have hT : ∀ θ, Tendsto γ (𝓝 θ) (𝓝[Ω] (γ θ)) := fun θ =>
    tendsto_nhdsWithin_iff.2 ⟨h_step_hyp_3590.tendsto θ, Eventually.of_forall h_integral_hyp_46⟩
  have h_step_hyp_21888 : UpperSemicontinuous (W ∘ γ) := fun θ c hc => (hT θ).eventually (hW.1.1 (γ θ) (h_integral_hyp_46 θ) c hc)
  have hloc : ∀ θ, ∃ B, ∀ᶠ x in 𝓝 θ, |(W ∘ γ) x| ≤ B := by
    intro θ
    obtain ⟨b, hb⟩ := hW.1.2 (γ θ) (h_integral_hyp_46 θ)
    refine ⟨|b| + |(W ∘ γ) θ| + 1, ?_⟩
    filter_upwards [(h_step_hyp_3590.tendsto θ).eventually hb, h_step_hyp_21888 θ ((W ∘ γ) θ + 1) (by linarith)] with x h1 h2
    simp only [Function.comp_apply] at h1 h2 ⊢
    have := neg_abs_le b
    have := abs_nonneg (W (γ θ))
    have := le_abs_self (W (γ θ))
    have := abs_nonneg b
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨B, hB⟩ := abs_exists_lem_274 hloc 0 (2 * Real.pi)
  unfold CircleIntegrable
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := B)
    (by rw [uIoc_of_le (by positivity)]; exact measure_Ioc_lt_top.ne) h_step_hyp_21888.measurable.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_uIoc]
  refine Eventually.of_forall fun x hx => ?_
  have hx' : x ∈ Icc 0 (2 * Real.pi) := by
    rw [uIoc_of_le (by positivity)] at hx
    exact Ioc_subset_Icc_self hx
  simpa [Real.norm_eq_abs, γ] using hB x hx'

theorem convex_measure_prop_lem_1328 (hP : IsConvexMeasureIffPred16) {n : ℕ} {Ω : Set (Space2 n)} {W Q : Space2 n → ℝ}
    (h_step_hyp_61992 : IsOpen Ω) (hW : IsConvexMeasureLePred104 Ω W) (hQ : ∀ z ∈ Ω, ContDiffAt ℝ 2 Q z ∧ ∀ v, 0 ≤ derivDef_60 Q z v) :
    IsConvexMeasureLePred104 Ω (W + Q) := by
  have hQp := complex_analytic_prop_lem_38 hP h_step_hyp_61992 hQ
  refine ⟨⟨fun z hz => ?_, fun z hz => ?_⟩, fun y v hdisc => ?_⟩
  · exact UpperSemicontinuousWithinAt.add (hW.1.1 z hz)
      ((hQ z hz).1.continuousAt.upperSemicontinuousAt.upperSemicontinuousWithinAt _)
  · obtain ⟨b, hb⟩ := hW.1.2 z hz
    obtain ⟨b', hb'⟩ := hQp.1.2 z hz
    exact ⟨b + b', by filter_upwards [hb, hb'] with x h1 h2; simp only [Pi.add_apply]; linarith⟩
  · have matrix_linear_eq_lem_12664 : CircleIntegrable (fun ζ => Q (y + ζ • v)) 0 1 := by
      refine ContinuousOn.circleIntegrable zero_le_one fun ζ hζ => ?_
      have hz : y + ζ • v ∈ Ω := hdisc ζ (sphere_subset_closedBall hζ)
      exact ContinuousAt.continuousWithinAt (ContinuousAt.comp (x := ζ) (g := Q) (hQ _ hz).1.continuousAt
        (by fun_prop))
    have h := Real.circleAverage_add (integrable_eq_lem_8 hW hdisc) matrix_linear_eq_lem_12664
    have e : (fun ζ : ℂ => (W + Q) (y + ζ • v)) = (fun ζ => W (y + ζ • v)) + (fun ζ => Q (y + ζ • v)) := rfl
    rw [e, h]
    simp only [Pi.add_apply]
    linarith [hW.2 y v hdisc, hQp.2 y v hdisc]

end Arithmetic2.Hyperbolic.ConvexMeasureNs1064
