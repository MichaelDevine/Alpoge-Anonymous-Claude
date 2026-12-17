module
public import Proofs.Measure.MeasurableMeasureIntegral66

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup Set
open scoped MatrixGroups ModularForm ENNReal

private noncomputable def complexDef_627 (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ

private lemma det_norm_eq_of_complex_lem (c : ℂ) : (complexDef_627 c).det = ‖c‖ ^ 2 := by
  simp [complexDef_627, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

private lemma det_norm_eq_of_complex_lem_4 (c : ℂ) :
    ENNReal.ofReal |(complexDef_627 c).det| = ‖c‖ₑ ^ 2 := by
  rw [det_norm_eq_of_complex_lem, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

private lemma deriv_of_complex_lem_48 {g : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ g z) :
    HasFDerivAt g (complexDef_627 (deriv g z)) z := by
  have := h.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  convert this using 1
  ext
  simp [complexDef_627]

private lemma complex_mem_of_deriv_lem {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {z : ℂ} (hz : z ∈ U) (hd : deriv g z ≠ 0) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ InjOn g V := by
  have hs := ((hg.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt).hasStrictFDerivAt_equiv hd
  refine ⟨_, (hs.toOpenPartialHomeomorph g).open_source, hs.mem_toOpenPartialHomeomorph_source, ?_⟩
  simpa using (hs.toOpenPartialHomeomorph g).injOn

private lemma complex_deriv_ne_zero_lem_16 {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) :
    ∃ W : ℕ → Set ℂ, (∀ n, IsOpen (W n)) ∧ (∀ n, InjOn g (W n)) ∧
      {z ∈ U | deriv g z ≠ 0} ⊆ ⋃ n, W n := by
  classical
  have key : ∀ z, ∃ V : Set ℂ, IsOpen V ∧ InjOn g V ∧ (z ∈ U → deriv g z ≠ 0 → z ∈ V) := by
    intro z
    by_cases h : z ∈ U ∧ deriv g z ≠ 0
    · obtain ⟨V, hV, hzV, hi⟩ := complex_mem_of_deriv_lem hU hg h.1 h.2
      exact ⟨V, hV, hi, fun _ _ => hzV⟩
    · exact ⟨∅, isOpen_empty, injOn_empty _, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose V hV hi hz using key
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  obtain ⟨f, hf⟩ := countable_iff_exists_subset_range.mp hT
  refine ⟨fun n => V (f n), fun n => hV _, fun n => hi _, ?_⟩
  rintro z ⟨h_step_25586, h_step_24935⟩
  have : z ∈ ⋃ i ∈ T, V i := hTU ▸ mem_iUnion.2 ⟨z, hz z h_step_25586 h_step_24935⟩
  obtain ⟨i, h_step_53039, hzi⟩ := mem_iUnion₂.1 this
  obtain ⟨n, rfl⟩ := hf h_step_53039
  exact mem_iUnion.2 ⟨n, hzi⟩

theorem aux_lem_7659 : measurableIntegralComplexDef_3 := by
  intro g U s hU hg hsU hs hC
  classical
  set C := {z ∈ U | deriv g z = 0} with h_step_29206
  obtain ⟨W, h_step_51250, h_step_34015, h_step_16388⟩ := complex_deriv_ne_zero_lem_16 hU hg
  set E := disjointed (fun n => (s \ C) ∩ W n) with hE
  have aux_sym_10051 : MeasurableSet C := hC.measurableSet
  have h_step_7437 : ∀ n, MeasurableSet (E n) :=
    MeasurableSet.disjointed fun n => (hs.diff aux_sym_10051).inter (h_step_51250 n).measurableSet
  have h_step_55409 : ∀ n, E n ⊆ (s \ C) ∩ W n := disjointed_subset _
  have h_step_11870 : Pairwise (Function.onFun Disjoint E) := disjoint_disjointed _
  have h_step_48640 : ⋃ n, E n = s \ C := by
    rw [hE, iUnion_disjointed, ← inter_iUnion]
    exact inter_eq_left.2 fun z hz => h_step_16388 ⟨hsU hz.1, fun h => hz.2 ⟨hsU hz.1, h⟩⟩
  have h_step_53596 : ∀ n, InjOn g (E n) := fun n => (h_step_34015 n).mono fun z hz => (h_step_55409 n hz).2
  have hderiv : ∀ n, ∀ z ∈ E n, HasFDerivWithinAt g (complexDef_627 (deriv g z)) (E n) z :=
    fun n z hz => (deriv_of_complex_lem_48
      (hg.differentiableAt (hU.mem_nhds (hsU (h_step_55409 n hz).1.1)))).hasFDerivWithinAt
  have h_step_3133 : ∀ n, MeasurableSet (g '' E n) :=
    fun n => measurable_image_of_fderivWithin (h_step_7437 n) (hderiv n) (h_step_53596 n)
  set N : ℂ → ℝ≥0∞ := fun w => ∑' n, (g '' E n).indicator 1 w with hN
  have h_step_10881 : Measurable N := Measurable.tsum fun n => measurable_one.indicator (h_step_3133 n)
  have h_step_30039 : volume (g '' (s ∩ C)) = 0 :=
    ((hC.mono inter_subset_right).image g).measure_zero _
  have h_step_40890 : ∀ w, w ∉ g '' (s ∩ C) → ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞) = N w := by
    intro w hw
    have hA : s ∩ g ⁻¹' {w} = ⋃ n, E n ∩ g ⁻¹' {w} := by
      rw [← iUnion_inter, h_step_48640]
      ext z
      simp only [mem_inter_iff, mem_sdiff, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨hzs, hzw⟩
        exact ⟨⟨hzs, fun hzC => hw ⟨z, ⟨hzs, hzC⟩, hzw⟩⟩, hzw⟩
      · rintro ⟨⟨hzs, _⟩, hzw⟩
        exact ⟨hzs, hzw⟩
    have hsub : ∀ n, (E n ∩ g ⁻¹' {w}).Subsingleton := fun n x hx y hy =>
      h_step_53596 n hx.1 hy.1 (by rw [show g x = w from hx.2, show g y = w from hy.2])
    have hmeas : ∀ n, MeasurableSet (E n ∩ g ⁻¹' {w}) := fun n => (hsub n).finite.measurableSet
    rw [hA, ← Measure.count_apply (MeasurableSet.iUnion hmeas),
      measure_iUnion (fun i j hij => (h_step_11870 hij).mono inter_subset_left inter_subset_left) hmeas]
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
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h_step_30039] with w hw using h_step_40890 w hw
  refine ⟨h_step_10881.aemeasurable.congr hae.symm, ?_⟩
  rw [lintegral_congr_ae hae, lintegral_tsum fun n => (measurable_one.indicator (h_step_3133 n)).aemeasurable]
  simp_rw [lintegral_indicator_one (h_step_3133 _)]
  have hs' : ∫⁻ z in s, ‖deriv g z‖ₑ ^ 2 = ∫⁻ z in s \ C, ‖deriv g z‖ₑ ^ 2 :=
    setLIntegral_congr (sdiff_ae_eq_self.2 ((hC.mono inter_subset_right).measure_zero _)).symm
  rw [hs', ← h_step_48640, lintegral_iUnion h_step_7437 h_step_11870]
  refine tsum_congr fun n => ?_
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (h_step_7437 n) (hderiv n) (h_step_53596 n)]
  simp_rw [det_norm_eq_of_complex_lem_4]

end AuxNs3019
