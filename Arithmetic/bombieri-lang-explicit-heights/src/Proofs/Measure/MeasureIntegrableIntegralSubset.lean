import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureIntegralFinrank
import Proofs.Measure.MeasureIntegrableIntegral26
import Proofs.Measure.MeasurableMeasureIntegrable41


noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459

variable {n : ℕ}

open MeasureIntegralNs18 MeasureIntegrableNs MeasurableMeasureNs28

private theorem dist_subset_lem_2 {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {y : AuxStruct22 n} {r : ℝ} (hr : 0 ≤ r)
    (hy : closedBall y r ⊆ Ω) : ∃ δ > 0, closedBall y (r + δ) ⊆ Ω := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall y r).exists_cthickening_subset_open h_step_54887 hy
  exact ⟨δ, hδ, by rwa [cthickening_closedBall hδ.le hr, add_comm] at hsub⟩

private theorem integral_indicator_of_complex_lem_2 {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) (h_step_50624 : AuxNs1989)
    {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {u : AuxStruct22 n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h_step_27722 : ∀ θ, auxDef_8083 Ω θ → ∀ j, ∫ y in Ω, u y * aux_sym_1609 θ y (aux_decl_1015 j) = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : AuxStruct22 n} (hy : closedBall y (s + t) ⊆ Ω) :
    integralComplexDef_10 ρ s (Ω.indicator u) y =
      ∫ x, (∫ z, auxDef_13300 ρ t y z * auxDef_13300 ρ s z x) • Ω.indicator u x := by
  obtain ⟨δ, hδ, h_step_34741⟩ := dist_subset_lem_2 h_step_54887 (by positivity) hy
  set h_step_11967 : Set (AuxStruct22 n) := {z | ∃ ε > 0, closedBall z (s + ε) ⊆ Ω} with h_step_42404
  have h_step_40108 : IsOpen h_step_11967 := by
    rw [Metric.isOpen_iff]
    rintro z ⟨ε, hε, hz⟩
    refine ⟨ε / 2, half_pos hε, fun w hw => ⟨ε / 2, half_pos hε, ?_⟩⟩
    refine (closedBall_subset_closedBall' ?_).trans hz
    rw [mem_ball] at hw
    linarith
  have hdiff : DifferentiableOn ℂ (integralComplexDef_10 ρ s (Ω.indicator u)) h_step_11967 := by
    rintro z ⟨ε, hε, hz⟩
    exact (complex_deriv_of_integral_lem hρ h_step_54887 hu h_step_27722 hs
      ((closedBall_subset_closedBall (by linarith)).trans hz)).differentiableWithinAt
  have hball : closedBall y t ⊆ h_step_11967 := by
    intro z hz
    refine ⟨δ, hδ, (closedBall_subset_closedBall' ?_).trans h_step_34741⟩
    rw [mem_closedBall] at hz
    linarith
  have h_step_27897 := integral_eq_of_complex_deriv_lem_4 h_step_50624 hρ h_step_40108 hdiff ht hball
  rw [← integral_eq_of_norm_lem ht] at h_step_27897
  rw [← h_step_27897]
  have hsupp : Function.support (auxDef_13300 ρ t y) ⊆ closedBall y t := by
    intro x hx
    by_contra hx'
    rw [mem_closedBall, not_le] at hx'
    exact hx (eq_zero_of_dist_lem hρ ht hx'.le)
  have h_step_30645 : tsupport (auxDef_13300 ρ t y) ⊆ closedBall y t :=
    closure_minimal hsupp isClosed_closedBall
  refine integral_indicator_of_complex_lem hρ h_step_54887 hu hs
    ((continuous_lem_98 hρ t).comp (continuous_const.prodMk continuous_id))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y t) hsupp) ?_
  refine (cthickening_subset_of_subset s h_step_30645).trans ?_
  rw [cthickening_closedBall hs.le ht.le]
  simpa [add_comm] using hy

private theorem indicator_eq_of_integral_complex_lem {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) (h_step_50624 : AuxNs1989) {Ω : Set (AuxStruct22 n)}
    (h_step_54887 : IsOpen Ω) {u : AuxStruct22 n → ℂ} (hu : LocallyIntegrableOn u Ω)
    (h_step_27722 : ∀ θ, auxDef_8083 Ω θ → ∀ j, ∫ y in Ω, u y * aux_sym_1609 θ y (aux_decl_1015 j) = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : AuxStruct22 n} (hy : closedBall y (s + t) ⊆ Ω) :
    integralComplexDef_10 ρ s (Ω.indicator u) y = integralComplexDef_10 ρ t (Ω.indicator u) y := by
  rw [integral_indicator_of_complex_lem_2 hρ h_step_50624 h_step_54887 hu h_step_27722 hs ht hy,
    integral_indicator_of_complex_lem_2 hρ h_step_50624 h_step_54887 hu h_step_27722 ht hs (by rwa [add_comm])]
  simp_rw [integral_eq_lem_98 (ρ := ρ) s t]

private theorem integral_tendsto_of_continuous_lem_6 {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) {ψ : AuxStruct22 n → ℝ} (hψ : Continuous ψ)
    {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) (x : AuxStruct22 n) :
    Tendsto (fun s : ℝ => ∫ ζ, ρ ζ * ψ (x + s • ζ)) (𝓝[>] 0) (𝓝 (ψ x)) := by
  have h_step_43467 : Continuous ρ := hρ.1.continuous
  have h_step_31008 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; exact one_ne_zero)
  have hlim : Tendsto (fun s : ℝ => ∫ ζ, ρ ζ * ψ (x + s • ζ)) (𝓝 0) (𝓝 (∫ ζ, ρ ζ * ψ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ζ => ρ ζ * M) ?_ ?_ (h_step_31008.mul_const M) ?_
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

private theorem integral_tendsto_of_complex_lem {ρ : AuxStruct22 n → ℝ} (hρ : AuxNs1583 ρ) {Ω : Set (AuxStruct22 n)}
    (h_step_54887 : IsOpen Ω) {u : AuxStruct22 n → ℂ} (hu : LocallyIntegrableOn u Ω) {ψ : AuxStruct22 n → ℝ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (h_step_51609 : tsupport ψ ⊆ Ω) :
    Tendsto (fun s => ∫ z, ψ z • integralComplexDef_10 ρ s (Ω.indicator u) z) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x • Ω.indicator u x)) := by
  obtain ⟨δ, hδ, h_step_34741⟩ := hψs.isCompact.exists_cthickening_subset_open h_step_54887 h_step_51609
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψs
  have h_step_43467 : Continuous ρ := hρ.1.continuous
  have h_step_31008 : Integrable ρ := Integrable.of_integral_ne_zero (by rw [hρ.2.2.2.1]; exact one_ne_zero)
  set C := cthickening δ (tsupport ψ) with hC
  have h_step_10688 : IsCompact C := hψs.isCompact.cthickening
  set h_step_45066 : ℝ → AuxStruct22 n → ℝ := fun s x => ∫ ζ, ρ ζ * ψ (x + s • ζ) with h_step_25732
  have hconv : ∀ s, 0 < s → ∀ x, ∫ z, ψ z * auxDef_13300 ρ s z x = h_step_45066 s x := by
    intro s hs x
    simp_rw [aux_eq_lem_16545 hρ s _ x, mul_comm (ψ _), ← smul_eq_mul]
    exact integral_eq_of_norm_lem hs ψ x
  have hbound : ∀ s, 0 < s → s < δ → ∀ x, ‖h_step_45066 s x‖ ≤ C.indicator (fun _ => M) x := by
    intro s hs hsδ x
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      calc ‖h_step_45066 s x‖ ≤ ∫ ζ, ‖ρ ζ * ψ (x + s • ζ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ζ, ρ ζ * M := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (h_step_31008.mul_const M)
            (Eventually.of_forall fun ζ => ?_)
          simp only
          rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
          exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
        _ = M := by rw [integral_mul_const, hρ.2.2.2.1, one_mul]
    · rw [indicator_of_notMem hx, norm_le_zero_iff]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun ζ => ?_)
      by_cases hζ : ρ ζ = 0
      · simp [hζ]
      have h_step_30632 : ζ ∈ ball (0 : AuxStruct22 n) 1 := hρ.2.2.1 (subset_tsupport _ hζ)
      have hnot : x + s • ζ ∉ tsupport ψ := by
        intro hmem
        apply hx
        refine mem_cthickening_of_dist_le x (x + s • ζ) δ _ hmem ?_
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
        rw [mem_ball_zero_iff] at h_step_30632
        nlinarith [norm_nonneg ζ]
      simp [image_eq_zero_of_notMem_tsupport hnot]
  have h_step_49109 : ∀ s, Continuous (h_step_45066 s) := by
    intro s
    refine continuous_of_dominated (bound := fun ζ => ρ ζ * M) (fun x => ?_) (fun x => ?_)
      (h_step_31008.mul_const M) (Eventually.of_forall fun ζ => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun ζ => ?_
      rw [norm_mul, Real.norm_of_nonneg (hρ.2.1 ζ)]
      exact mul_le_mul_of_nonneg_left (hM _) (hρ.2.1 ζ)
    · exact continuous_const.mul (hψ.comp (continuous_id.add continuous_const))
  have h_step_38457 : IntegrableOn (Ω.indicator u) C :=
    (hu.integrableOn_compact_subset h_step_34741 h_step_10688).indicator h_step_54887.measurableSet
  have hlim : Tendsto (fun s => ∫ x, h_step_45066 s x • Ω.indicator u x) (𝓝[>] 0)
      (𝓝 (∫ x, ψ x • Ω.indicator u x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (C.indicator fun x => M * ‖Ω.indicator u x‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun s => ((h_step_49109 s).aestronglyMeasurable).smul
        ((aestronglyMeasurable_indicator_iff h_step_54887.measurableSet).2 hu.aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      refine Eventually.of_forall fun x => ?_
      rw [norm_smul]
      have := hbound s hs.1 hs.2 x
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx] at this ⊢
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      · rw [indicator_of_notMem hx] at this ⊢
        have h0 : ‖h_step_45066 s x‖ = 0 := le_antisymm this (norm_nonneg _)
        simp [h0]
    · exact (integrable_indicator_iff h_step_10688.measurableSet).2 (h_step_38457.norm.const_mul M)
    · exact Eventually.of_forall fun x =>
        (integral_tendsto_of_continuous_lem_6 hρ hψ hM x).smul_const (Ω.indicator u x)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  rw [integral_indicator_of_complex_lem hρ h_step_54887 hu hs.1 hψ hψs
    ((cthickening_mono hs.2.le _).trans h_step_34741)]
  simp_rw [hconv s hs.1]

theorem aux_lem_16482 : auxDef_9766 := by
  intro _ h_step_50624 n Ω u h_step_54887 hu h_step_27722
  obtain ⟨ρ, hρ⟩ := (h_step_50624 n).1
  set T := fun s => integralComplexDef_10 ρ s (Ω.indicator u) with hT
  have hr : ∀ y, ∃ r : ℝ, y ∈ Ω → 0 < r ∧ closedBall y r ⊆ Ω := by
    intro y
    by_cases hy : y ∈ Ω
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h_step_54887 y hy
      exact ⟨ε / 2, fun _ => ⟨half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hb⟩⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose r hr using hr
  set h : AuxStruct22 n → ℂ := fun y => T (r y / 2) y with hh
  have key : ∀ y ∈ Ω, ∀ s, 0 < s → closedBall y (2 * s) ⊆ Ω → h y = T s y := by
    intro y hy s hs hsub
    obtain ⟨hr0, aux_sym_9763⟩ := hr y hy
    have hm : 0 < min (r y / 2) s := lt_min (half_pos hr0) hs
    have e1 : T (r y / 2) y = T (min (r y / 2) s) y :=
      indicator_eq_of_integral_complex_lem hρ h_step_50624 h_step_54887 hu h_step_27722 (half_pos hr0) hm
        ((closedBall_subset_closedBall (by linarith [min_le_left (r y / 2) s])).trans aux_sym_9763)
    have e2 : T s y = T (min (r y / 2) s) y :=
      indicator_eq_of_integral_complex_lem hρ h_step_50624 h_step_54887 hu h_step_27722 hs hm
        ((closedBall_subset_closedBall (by linarith [min_le_right (r y / 2) s])).trans hsub)
    simp only [hh]
    rw [e1, e2]
  have hdiff : DifferentiableOn ℂ h Ω := by
    intro aux_sym_3129 hy0
    obtain ⟨hr0, aux_sym_9763⟩ := hr aux_sym_3129 hy0
    have aux_sym_398 : T (r aux_sym_3129 / 4) =ᶠ[𝓝 aux_sym_3129] h := by
      filter_upwards [ball_mem_nhds aux_sym_3129 (by positivity : 0 < r aux_sym_3129 / 4)] with y hy
      have hsub : closedBall y (2 * (r aux_sym_3129 / 4)) ⊆ Ω := by
        refine (closedBall_subset_closedBall' ?_).trans aux_sym_9763
        rw [mem_ball] at hy
        linarith
      exact (key y (aux_sym_9763 (ball_subset_closedBall (ball_subset_ball (by linarith) hy)))
        _ (by positivity) hsub).symm
    exact ((complex_deriv_of_integral_lem hρ h_step_54887 hu h_step_27722 (by positivity)
      ((closedBall_subset_closedBall (by linarith)).trans aux_sym_9763)).congr_of_eventuallyEq aux_sym_398.symm).differentiableWithinAt
  refine ⟨h, hdiff, ?_⟩
  have hloc : LocallyIntegrableOn (fun x => u x - h x) Ω :=
    hu.sub (hdiff.continuousOn.locallyIntegrableOn h_step_54887.measurableSet)
  have hz := h_step_54887.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · rw [EventuallyEq, ae_restrict_iff' h_step_54887.measurableSet]
    filter_upwards [hz] with x hx h_step_30220
    exact sub_eq_zero.1 (hx h_step_30220)
  intro ψ hψ hψs h_step_51609
  obtain ⟨δ, hδ, h_step_34741⟩ := hψs.isCompact.exists_cthickening_subset_open h_step_54887 h_step_51609
  have hK : IsCompact (tsupport ψ) := hψs
  have h_step_23711 : Integrable fun x => ψ x • u x := by
    have := (hu.integrableOn_compact_subset h_step_51609 hK).continuousOn_smul hψ.continuous.continuousOn hK
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    intro x hx
    exact subset_tsupport _ (left_ne_zero_of_smul hx)
  have h_step_31336 : Integrable fun x => ψ x • h x := by
    have := (hdiff.continuousOn.mono h_step_51609).integrableOn_compact (μ := volume) hK
    have := this.continuousOn_smul hψ.continuous.continuousOn hK
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    intro x hx
    exact subset_tsupport _ (left_ne_zero_of_smul hx)
  have h_step_25004 : (fun x => ψ x • Ω.indicator u x) = fun x => ψ x • u x := by
    ext x
    by_cases hx : ψ x = 0
    · simp [hx]
    · rw [indicator_of_mem (h_step_51609 (subset_tsupport _ hx))]
  have hconst : Tendsto (fun s => ∫ z, ψ z • T s z) (𝓝[>] 0) (𝓝 (∫ z, ψ z • h z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with s hs
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport ψ
    · simp only
      rw [key z (h_step_51609 hz) s hs.1 ((closedBall_subset_cthickening hz _).trans
        ((cthickening_mono (by linarith [hs.2]) _).trans h_step_34741))]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hlim := integral_tendsto_of_complex_lem hρ h_step_54887 hu hψ.continuous hψs h_step_51609
  rw [h_step_25004] at hlim
  have heq := tendsto_nhds_unique hlim hconst
  simp only [smul_sub]
  rw [integral_sub h_step_23711 h_step_31336, heq, sub_self]

end aux_sym_5167.AuxNs5459
