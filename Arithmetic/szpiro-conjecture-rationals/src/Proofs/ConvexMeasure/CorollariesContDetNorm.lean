module
public import Proofs.ConvexMeasure.CorollariesNormIntegral

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup Set
open scoped MatrixGroups ModularForm ENNReal

private noncomputable def contDetNormDef (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ

private lemma cont_det_norm_eq_lem (c : ℂ) : (contDetNormDef c).det = ‖c‖ ^ 2 := by
  simp [contDetNormDef, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

private lemma det_norm_abs_eq_lem_2 (c : ℂ) :
    ENNReal.ofReal |(contDetNormDef c).det| = ‖c‖ₑ ^ 2 := by
  rw [cont_det_norm_eq_lem, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

private lemma deriv_prop_of_diff_lem_2 {g : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ g z) :
    HasFDerivAt g (contDetNormDef (deriv g z)) z := by
  have := h.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  convert this using 1
  ext
  simp [contDetNormDef]

private lemma convex_measure_mem_of_diff_on_diff_lem {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {z : ℂ} (hz : z ∈ U) (hd : deriv g z ≠ 0) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ InjOn g V := by
  have hs := ((hg.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt).hasStrictFDerivAt_equiv hd
  refine ⟨_, (hs.toOpenPartialHomeomorph g).open_source, hs.mem_toOpenPartialHomeomorph_source, ?_⟩
  simpa using (hs.toOpenPartialHomeomorph g).injOn

private lemma deriv_abs_ne_zero_of_diff_on_diff_lem {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) :
    ∃ W : ℕ → Set ℂ, (∀ n, IsOpen (W n)) ∧ (∀ n, InjOn g (W n)) ∧
      {z ∈ U | deriv g z ≠ 0} ⊆ ⋃ n, W n := by
  classical
  have key : ∀ z, ∃ V : Set ℂ, IsOpen V ∧ InjOn g V ∧ (z ∈ U → deriv g z ≠ 0 → z ∈ V) := by
    intro z
    by_cases h : z ∈ U ∧ deriv g z ≠ 0
    · obtain ⟨V, hV, hzV, hi⟩ := convex_measure_mem_of_diff_on_diff_lem hU hg h.1 h.2
      exact ⟨V, hV, hi, fun _ _ => hzV⟩
    · exact ⟨∅, isOpen_empty, injOn_empty _, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose V hV hi hz using key
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  obtain ⟨f, hf⟩ := countable_iff_exists_subset_range.mp hT
  refine ⟨fun n => V (f n), fun n => hV _, fun n => hi _, ?_⟩
  rintro z ⟨h_mem_hyp_1992, h_norm_lt_hyp_44⟩
  have : z ∈ ⋃ i ∈ T, V i := hTU ▸ mem_iUnion.2 ⟨z, hz z h_mem_hyp_1992 h_norm_lt_hyp_44⟩
  obtain ⟨i, h_mem_hyp_4128, hzi⟩ := mem_iUnion₂.1 this
  obtain ⟨n, rfl⟩ := hf h_mem_hyp_4128
  exact mem_iUnion.2 ⟨n, hzi⟩

theorem convex_measure_eq_lem_1824 : IsDiffOnDiffMeasurableEqZeroPred := by
  intro g U s hU hg hsU hs hC
  classical
  set C := {z ∈ U | deriv g z = 0} with h_step_hyp_33144
  obtain ⟨W, h_eq_hyp_8942, h_integrable_hyp_114, h_cont_hyp_88⟩ := deriv_abs_ne_zero_of_diff_on_diff_lem hU hg
  set E := disjointed (fun n => (s \ C) ∩ W n) with hE
  have prop_fld_2190 : MeasurableSet C := hC.measurableSet
  have h_le_hyp_2016 : ∀ n, MeasurableSet (E n) :=
    MeasurableSet.disjointed fun n => (hs.diff prop_fld_2190).inter (h_eq_hyp_8942 n).measurableSet
  have h_subset_hyp_258 : ∀ n, E n ⊆ (s \ C) ∩ W n := disjointed_subset _
  have h_step_hyp_13476 : Pairwise (Function.onFun Disjoint E) := disjoint_disjointed _
  have h_step_hyp_54936 : ⋃ n, E n = s \ C := by
    rw [hE, iUnion_disjointed, ← inter_iUnion]
    exact inter_eq_left.2 fun z hz => h_cont_hyp_88 ⟨hsU hz.1, fun h => hz.2 ⟨hsU hz.1, h⟩⟩
  have h_lt_hyp_2190 : ∀ n, InjOn g (E n) := fun n => (h_integrable_hyp_114 n).mono fun z hz => (h_subset_hyp_258 n hz).2
  have hderiv : ∀ n, ∀ z ∈ E n, HasFDerivWithinAt g (contDetNormDef (deriv g z)) (E n) z :=
    fun n z hz => (deriv_prop_of_diff_lem_2
      (hg.differentiableAt (hU.mem_nhds (hsU (h_subset_hyp_258 n hz).1.1)))).hasFDerivWithinAt
  have h_measurable_hyp_6 : ∀ n, MeasurableSet (g '' E n) :=
    fun n => measurable_image_of_fderivWithin (h_le_hyp_2016 n) (hderiv n) (h_lt_hyp_2190 n)
  set N : ℂ → ℝ≥0∞ := fun w => ∑' n, (g '' E n).indicator 1 w with hN
  have h_eq_hyp_1912 : Measurable N := Measurable.tsum fun n => measurable_one.indicator (h_measurable_hyp_6 n)
  have h_step_hyp_34084 : volume (g '' (s ∩ C)) = 0 :=
    ((hC.mono inter_subset_right).image g).measure_zero _
  have h_card_hyp_132 : ∀ w, w ∉ g '' (s ∩ C) → ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞) = N w := by
    intro w hw
    have hA : s ∩ g ⁻¹' {w} = ⋃ n, E n ∩ g ⁻¹' {w} := by
      rw [← iUnion_inter, h_step_hyp_54936]
      ext z
      simp only [mem_inter_iff, mem_sdiff, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨hzs, hzw⟩
        exact ⟨⟨hzs, fun hzC => hw ⟨z, ⟨hzs, hzC⟩, hzw⟩⟩, hzw⟩
      · rintro ⟨⟨hzs, _⟩, hzw⟩
        exact ⟨hzs, hzw⟩
    have hsub : ∀ n, (E n ∩ g ⁻¹' {w}).Subsingleton := fun n x hx y hy =>
      h_lt_hyp_2190 n hx.1 hy.1 (by rw [show g x = w from hx.2, show g y = w from hy.2])
    have hmeas : ∀ n, MeasurableSet (E n ∩ g ⁻¹' {w}) := fun n => (hsub n).finite.measurableSet
    rw [hA, ← Measure.count_apply (MeasurableSet.iUnion hmeas),
      measure_iUnion (fun i j hij => (h_step_hyp_13476 hij).mono inter_subset_left inter_subset_left) hmeas]
    refine tsum_congr fun n => ?_
    rw [Measure.count_apply (hmeas n)]
    by_cases hwn : w ∈ g '' E n
    · obtain ⟨z, hz, rfl⟩ := hwn
      rw [indicator_of_mem (mem_image_of_mem g hz), (hsub n).eq_singleton_of_mem ⟨hz, rfl⟩,
        encard_singleton]
      simp
    · rw [indicator_of_notMem hwn]
      have : E n ∩ g ⁻¹' {w} = ∅ := eq_empty_iff_forall_notMem.2 fun z hz => hwn ⟨z, hz.1, hz.2⟩
      simp [this]
  have hae : (fun w => ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞)) =ᵐ[volume] N := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h_step_hyp_34084] with w hw using h_card_hyp_132 w hw
  refine ⟨h_eq_hyp_1912.aemeasurable.congr hae.symm, ?_⟩
  rw [lintegral_congr_ae hae, lintegral_tsum fun n => (measurable_one.indicator (h_measurable_hyp_6 n)).aemeasurable]
  simp_rw [lintegral_indicator_one (h_measurable_hyp_6 _)]
  have hs' : ∫⁻ z in s, ‖deriv g z‖ₑ ^ 2 = ∫⁻ z in s \ C, ‖deriv g z‖ₑ ^ 2 :=
    setLIntegral_congr (sdiff_ae_eq_self.2 ((hC.mono inter_subset_right).measure_zero _)).symm
  rw [hs', ← h_step_hyp_54936, lintegral_iUnion h_le_hyp_2016 h_step_hyp_13476]
  refine tsum_congr fun n => ?_
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (h_le_hyp_2016 n) (hderiv n) (h_lt_hyp_2190 n)]
  simp_rw [det_norm_abs_eq_lem_2]

end Corollaries
