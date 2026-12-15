import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1022ConvexMeasure846
import Proofs.ConvexMeasure.ConvexMeasureNs96ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs496IntegrableCompact


noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic

variable {n : ℕ}

open ConvexMeasureNs1022 ConvexMeasureNs96 ConvexMeasureNs496

private theorem convex_measure_exists_lem_246 {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {y : Space2 n} {r : ℝ} (hr : 0 ≤ r)
    (hy : closedBall y r ⊆ Ω) : ∃ δ > 0, closedBall y (r + δ) ⊆ Ω := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall y r).exists_cthickening_subset_open h_step_hyp_61992 hy
  exact ⟨δ, hδ, by rwa [cthickening_closedBall hδ.le hr, add_comm] at hsub⟩

private theorem integral_eq_of_integrable_lem_16 {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) (h_step_hyp_57186 : ConvexMeasureNs608)
    {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω) {u : Space2 n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h_integral_hyp_28 : ∀ θ, IsSuppSubsetPred4 Ω θ → ∀ j, ∫ y in Ω, u y * derivDef_32 θ y (convexMeasureDef_898 j) = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : Space2 n} (hy : closedBall y (s + t) ⊆ Ω) :
    IsIntegralLePred2 ρ s (Ω.indicator u) y =
      ∫ x, (∫ z, convexMeasureDef_846 ρ t y z * convexMeasureDef_846 ρ s z x) • Ω.indicator u x := by
  obtain ⟨δ, hδ, h_step_hyp_39310⟩ := convex_measure_exists_lem_246 h_step_hyp_61992 (by positivity) hy
  set h_step_hyp_13562 : Set (Space2 n) := {z | ∃ ε > 0, closedBall z (s + ε) ⊆ Ω} with h_step_hyp_47940
  have h_step_hyp_45440 : IsOpen h_step_hyp_13562 := by
    rw [Metric.isOpen_iff]
    rintro z ⟨ε, hε, hz⟩
    refine ⟨ε / 2, half_pos hε, fun w hw => ⟨ε / 2, half_pos hε, ?_⟩⟩
    refine (closedBall_subset_closedBall' ?_).trans hz
    rw [mem_ball] at hw
    linarith
  have hdiff : DifferentiableOn ℂ (IsIntegralLePred2 ρ s (Ω.indicator u)) h_step_hyp_13562 := by
    rintro z ⟨ε, hε, hz⟩
    exact (diff_prop_of_integrable_integral_lem hρ h_step_hyp_61992 hu h_integral_hyp_28 hs
      ((closedBall_subset_closedBall (by linarith)).trans hz)).differentiableWithinAt
  have hball : closedBall y t ⊆ h_step_hyp_13562 := by
    intro z hz
    refine ⟨δ, hδ, (closedBall_subset_closedBall' ?_).trans h_step_hyp_39310⟩
    rw [mem_closedBall] at hz
    linarith
  have h_cont_hyp_126 := integral_eq_of_diff_on_diff_lem h_step_hyp_57186 hρ h_step_hyp_45440 hdiff ht hball
  rw [← integral_eq_lem_376 ht] at h_cont_hyp_126
  rw [← h_cont_hyp_126]
  have hsupp : Function.support (convexMeasureDef_846 ρ t y) ⊆ closedBall y t := by
    intro x hx
    by_contra hx'
    rw [mem_closedBall, not_le] at hx'
    exact hx (convex_measure_eq_zero_lem_870 hρ ht hx'.le)
  have h_supp_hyp_4 : tsupport (convexMeasureDef_846 ρ t y) ⊆ closedBall y t :=
    closure_minimal hsupp isClosed_closedBall
  refine integral_eq_of_cont_integrable_lem hρ h_step_hyp_61992 hu hs
    ((convex_measure_eq_of_cont_lem_30 hρ t).comp (continuous_const.prodMk continuous_id))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y t) hsupp) ?_
  refine (cthickening_subset_of_subset s h_supp_hyp_4).trans ?_
  rw [cthickening_closedBall hs.le ht.le]
  simpa [add_comm] using hy

private theorem convex_measure_eq_of_integrable_integral_lem {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) (h_step_hyp_57186 : ConvexMeasureNs608) {Ω : Set (Space2 n)}
    (h_step_hyp_61992 : IsOpen Ω) {u : Space2 n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h_integral_hyp_28 : ∀ θ, IsSuppSubsetPred4 Ω θ → ∀ j, ∫ y in Ω, u y * derivDef_32 θ y (convexMeasureDef_898 j) = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : Space2 n} (hy : closedBall y (s + t) ⊆ Ω) :
    IsIntegralLePred2 ρ s (Ω.indicator u) y = IsIntegralLePred2 ρ t (Ω.indicator u) y := by
  rw [integral_eq_of_integrable_lem_16 hρ h_step_hyp_57186 h_step_hyp_61992 hu h_integral_hyp_28 hs ht hy,
    integral_eq_of_integrable_lem_16 hρ h_step_hyp_57186 h_step_hyp_61992 hu h_integral_hyp_28 ht hs (by rwa [add_comm])]
  simp_rw [integral_eq_lem_378 (ρ := ρ) s t]

private theorem tendsto_integral_eq_of_cont_norm_lem {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) {ψ : Space2 n → ℝ} (hψ : Continuous ψ)
    {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) (x : Space2 n) :
    Tendsto (fun s : ℝ => ∫ ζ, ρ ζ * ψ (x + s • ζ)) (𝓝[>] 0) (𝓝 (ψ x)) := by
  have h_mem_hyp_3336 : Continuous ρ := hρ.1.continuous
  have h_integrable_hyp_104 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; exact one_ne_zero)
  have hlim : Tendsto (fun s : ℝ => ∫ ζ, ρ ζ * ψ (x + s • ζ)) (𝓝 0) (𝓝 (∫ ζ, ρ ζ * ψ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ζ => ρ ζ * M) ?_ ?_ (h_integrable_hyp_104.mul_const M) ?_
    · exact Eventually.of_forall fun s => Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun s => Eventually.of_forall fun ζ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
      exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
    · refine Eventually.of_forall fun ζ => ?_
      have : Continuous fun s : ℝ => ρ ζ * ψ (x + s • ζ) :=
        continuous_const.mul (hψ.comp (continuous_const.add (continuous_id.smul continuous_const)))
      simpa using this.tendsto 0
  rw [integral_mul_const, hρ.2.2.2.1, one_mul] at hlim
  exact tendsto_nhdsWithin_of_tendsto_nhds hlim

private theorem tendsto_integral_eq_of_cont_integrable_lem {ρ : Space2 n → ℝ} (hρ : ConvexMeasureNs466 ρ) {Ω : Set (Space2 n)}
    (h_step_hyp_61992 : IsOpen Ω) {u : Space2 n → ℂ} (hu : LocallyIntegrableOn u Ω) {ψ : Space2 n → ℝ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (h_supp_subset_hyp_40 : tsupport ψ ⊆ Ω) :
    Tendsto (fun s => ∫ z, ψ z • IsIntegralLePred2 ρ s (Ω.indicator u) z) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x • Ω.indicator u x)) := by
  obtain ⟨δ, hδ, h_step_hyp_39310⟩ := hψs.isCompact.exists_cthickening_subset_open h_step_hyp_61992 h_supp_subset_hyp_40
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψs
  have h_mem_hyp_3336 : Continuous ρ := hρ.1.continuous
  have h_integrable_hyp_104 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; exact one_ne_zero)
  set C := cthickening δ (tsupport ψ) with hC
  have h_compact_hyp_6 : IsCompact C := hψs.isCompact.cthickening
  set h_step_hyp_50902 : ℝ → Space2 n → ℝ := fun s x => ∫ ζ, ρ ζ * ψ (x + s • ζ) with h_step_hyp_29114
  have hconv : ∀ s, 0 < s → ∀ x, ∫ z, ψ z * convexMeasureDef_846 ρ s z x = h_step_hyp_50902 s x := by
    intro s hs x
    simp_rw [convex_measure_eq_lem_7660 hρ s _ x, mul_comm (ψ _), ← smul_eq_mul]
    exact integral_eq_lem_376 hs ψ x
  have hbound : ∀ s, 0 < s → s < δ → ∀ x, ‖h_step_hyp_50902 s x‖ ≤ C.indicator (fun _ => M) x := by
    intro s hs hsδ x
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      calc ‖h_step_hyp_50902 s x‖ ≤ ∫ ζ, ‖ρ ζ * ψ (x + s • ζ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ζ, ρ ζ * M := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (h_integrable_hyp_104.mul_const M)
            (Eventually.of_forall fun ζ => ?_)
          simp only
          rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
          exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
        _ = M := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
    · rw [indicator_of_notMem hx, norm_le_zero_iff]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ζ => ?_)
      by_cases hζ : ρ ζ = 0
      · simp [hζ]
      have h_mem_hyp_2364 : ζ ∈ ball (0 : Space2 n) 1 := hρ.2.2.1 (subset_tsupport _ hζ)
      have hnot : x + s • ζ ∉ tsupport ψ := by
        intro hmem
        apply hx
        refine mem_cthickening_of_dist_le x (x + s • ζ) δ _ hmem ?_
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
        rw [mem_ball_zero_iff] at h_mem_hyp_2364
        nlinarith [norm_nonneg ζ]
      simp [image_eq_zero_of_notMem_tsupport hnot]
  have h_cont_hyp_254 : ∀ s, Continuous (h_step_hyp_50902 s) := by
    intro s
    refine continuous_of_dominated (bound := fun ζ => ρ ζ * M) (fun x => ?_) (fun x => ?_)
      (h_integrable_hyp_104.mul_const M) (Eventually.of_forall fun ζ => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun ζ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
      exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
    · exact continuous_const.mul (hψ.comp (continuous_id.add continuous_const))
  have h_mem_hyp_2970 : IntegrableOn (Ω.indicator u) C :=
    (hu.integrableOn_compact_subset h_step_hyp_39310 h_compact_hyp_6).indicator h_step_hyp_61992.measurableSet
  have hlim : Tendsto (fun s => ∫ x, h_step_hyp_50902 s x • Ω.indicator u x) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x • Ω.indicator u x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (C.indicator fun x => M * ‖Ω.indicator u x‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun s => ((h_cont_hyp_254 s).aestronglyMeasurable).smul
        ((aestronglyMeasurable_indicator_iff h_step_hyp_61992.measurableSet).2 hu.aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      refine Eventually.of_forall fun x => ?_
      rw [norm_smul]
      have := hbound s hs.1 hs.2 x
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx] at this ⊢
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      · rw [indicator_of_notMem hx] at this ⊢
        have h0 : ‖h_step_hyp_50902 s x‖ = 0 := le_antisymm this (norm_nonneg _)
        simp [h0]
    · exact (integrable_indicator_iff h_compact_hyp_6.measurableSet).2 (h_mem_hyp_2970.norm.const_mul M)
    · exact Eventually.of_forall fun x =>
        (tendsto_integral_eq_of_cont_norm_lem hρ hψ hM x).smul_const (Ω.indicator u x)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  rw [integral_eq_of_cont_integrable_lem hρ h_step_hyp_61992 hu hs.1 hψ hψs
    ((cthickening_mono hs.2.le _).trans h_step_hyp_39310)]
  simp_rw [hconv s hs.1]

theorem convex_measure_eq_lem_3704 : IsCoreArithmeticEqPred2052 := by
  intro _ h_step_hyp_57186 n Ω u h_step_hyp_61992 hu h_integral_hyp_28
  obtain ⟨ρ, hρ⟩ := (h_step_hyp_57186 n).1
  set T := fun s => IsIntegralLePred2 ρ s (Ω.indicator u) with hT
  have hr : ∀ y, ∃ r : ℝ, y ∈ Ω → 0 < r ∧ closedBall y r ⊆ Ω := by
    intro y
    by_cases hy : y ∈ Ω
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h_step_hyp_61992 y hy
      exact ⟨ε / 2, fun _ => ⟨half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hb⟩⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose r hr using hr
  set h : Space2 n → ℂ := fun y => T (r y / 2) y with hh
  have key : ∀ y ∈ Ω, ∀ s, 0 < s → closedBall y (2 * s) ⊆ Ω → h y = T s y := by
    intro y hy s hs hsub
    obtain ⟨hr0, core_arithmetic_eq_lem_22782⟩ := hr y hy
    have hm : 0 < min (r y / 2) s := lt_min (half_pos hr0) hs
    have e1 : T (r y / 2) y = T (min (r y / 2) s) y :=
      convex_measure_eq_of_integrable_integral_lem hρ h_step_hyp_57186 h_step_hyp_61992 hu h_integral_hyp_28 (half_pos hr0) hm
        ((closedBall_subset_closedBall (by linarith [min_le_left (r y / 2) s])).trans core_arithmetic_eq_lem_22782)
    have e2 : T s y = T (min (r y / 2) s) y :=
      convex_measure_eq_of_integrable_integral_lem hρ h_step_hyp_57186 h_step_hyp_61992 hu h_integral_hyp_28 hs hm
        ((closedBall_subset_closedBall (by linarith [min_le_right (r y / 2) s])).trans hsub)
    simp only [hh]
    rw [e1, e2]
  have hdiff : DifferentiableOn ℂ h Ω := by
    intro sumDef_200 hy0
    obtain ⟨hr0, core_arithmetic_eq_lem_22782⟩ := hr sumDef_200 hy0
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : T (r sumDef_200 / 4) =ᶠ[𝓝 sumDef_200] h := by
      filter_upwards [ball_mem_nhds sumDef_200 (by positivity : 0 < r sumDef_200 / 4)] with y hy
      have hsub : closedBall y (2 * (r sumDef_200 / 4)) ⊆ Ω := by
        refine (closedBall_subset_closedBall' ?_).trans core_arithmetic_eq_lem_22782
        rw [mem_ball] at hy
        linarith
      exact (key y (core_arithmetic_eq_lem_22782 (ball_subset_closedBall (ball_subset_ball (by linarith) hy)))
        _ (by positivity) hsub).symm
    exact ((diff_prop_of_integrable_integral_lem hρ h_step_hyp_61992 hu h_integral_hyp_28 (by positivity)
      ((closedBall_subset_closedBall (by linarith)).trans core_arithmetic_eq_lem_22782)).congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12.symm).differentiableWithinAt
  refine ⟨h, hdiff, ?_⟩
  have hloc : LocallyIntegrableOn (fun x => u x - h x) Ω :=
    hu.sub (hdiff.continuousOn.locallyIntegrableOn h_step_hyp_61992.measurableSet)
  have hz := h_step_hyp_61992.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · rw [EventuallyEq, ae_restrict_iff' h_step_hyp_61992.measurableSet]
    filter_upwards [hz] with x hx h_mem_hyp_2324
    exact sub_eq_zero.1 (hx h_mem_hyp_2324)
  intro ψ hψ hψs h_supp_subset_hyp_40
  obtain ⟨δ, hδ, h_step_hyp_39310⟩ := hψs.isCompact.exists_cthickening_subset_open h_step_hyp_61992 h_supp_subset_hyp_40
  have hK : IsCompact (tsupport ψ) := hψs
  have h_integrable_hyp_66 : Integrable fun x => ψ x • u x := by
    have := (hu.integrableOn_compact_subset h_supp_subset_hyp_40 hK).continuousOn_smul hψ.continuous.continuousOn hK
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    intro x hx
    exact subset_tsupport _ (left_ne_zero_of_smul hx)
  have h_integrable_hyp_106 : Integrable fun x => ψ x • h x := by
    have := (hdiff.continuousOn.mono h_supp_subset_hyp_40).integrableOn_compact (μ := volume) hK
    have := this.continuousOn_smul hψ.continuous.continuousOn hK
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    intro x hx
    exact subset_tsupport _ (left_ne_zero_of_smul hx)
  have h_eq_hyp_4380 : (fun x => ψ x • Ω.indicator u x) = fun x => ψ x • u x := by
    ext x
    by_cases hx : ψ x = 0
    · simp [hx]
    · rw [indicator_of_mem (h_supp_subset_hyp_40 (subset_tsupport _ hx))]
  have hconst : Tendsto (fun s => ∫ z, ψ z • T s z) (𝓝[>] 0) (𝓝 (∫ z, ψ z • h z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with s hs
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport ψ
    · simp only
      rw [key z (h_supp_subset_hyp_40 hz) s hs.1 ((closedBall_subset_cthickening hz _).trans
        ((cthickening_mono (by linarith [hs.2]) _).trans h_step_hyp_39310))]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hlim := tendsto_integral_eq_of_cont_integrable_lem hρ h_step_hyp_61992 hu hψ.continuous hψs h_supp_subset_hyp_40
  rw [h_eq_hyp_4380] at hlim
  have heq := tendsto_nhds_unique hlim hconst
  simp only [smul_sub]
  rw [integral_sub h_integrable_hyp_66 h_integrable_hyp_106, heq, sub_self]

end Arithmetic2.Hyperbolic
