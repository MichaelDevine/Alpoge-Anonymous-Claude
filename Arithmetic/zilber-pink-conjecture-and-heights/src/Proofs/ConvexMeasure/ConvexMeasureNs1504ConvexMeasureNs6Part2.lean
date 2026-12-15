module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleFilteredRingGradingPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1504
open ConvexMeasureNs2062 CoreArithmeticExtendNs4

structure ConvexMeasureNs6 (w : ℝ → ℝ) : Prop where
  lim : Tendsto w atTop (𝓝 0)
  int : ∃ r, IntegrableOn (fun a => a * w a) (Ioi r)

theorem ConvexMeasureNs6.mvpoly_poly_eq_lem_20 : ConvexMeasureNs6 fun _ => 0 := ⟨tendsto_const_nhds, 0, by simp⟩

theorem ConvexMeasureNs6.add {u w : ℝ → ℝ} (hu : ConvexMeasureNs6 u) (hw : ConvexMeasureNs6 w) : ConvexMeasureNs6 fun a => u a + w a := by
  obtain ⟨r, hr⟩ := hu.int
  obtain ⟨r', hr'⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r r', ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r r'))).add
    (hr'.mono_set (Ioi_subset_Ioi (le_max_right r r')))

theorem ConvexMeasureNs6.sum_mem_lem_8 {w : ℝ → ℝ} (hw : ConvexMeasureNs6 w) (C : ℝ) : ConvexMeasureNs6 fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  exact ⟨by simpa using hw.lim.const_mul C, r, by simp only [mul_left_comm]; exact hr.const_mul C⟩

theorem ConvexMeasureNs6.core_arithmetic_eq_lem_300 {w : ℝ → ℝ} (hw : ConvexMeasureNs6 w) {k : ℝ} (hk : 0 < k) : ConvexMeasureNs6 fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun t => t * w t) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  field_simp

theorem ConvexMeasureNs6.integrable_eq_lem_52 {v w : ℝ → ℝ} (hw : ConvexMeasureNs6 w) (anti : Antitone v)
    (nonneg : ∀ a, 0 ≤ v a) (le : ∀ᶠ a in atTop, v a ≤ w a) :
    IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 le
  obtain ⟨R, hrR, h_le_hyp_12428, hR⟩ : ∃ R, r ≤ R ∧ R₀ ≤ R ∧ 0 ≤ R := ⟨max r (max R₀ 0), by simp⟩
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  refine IntegrableOn.union (IntegrableOn.mono_set ?_ Ioc_subset_Icc_self) ?_
  · exact (anti.locallyIntegrable.integrableOn_isCompact isCompact_Icc).continuousOn_mul
      continuousOn_id isCompact_Icc
  refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
    (measurable_id.mul anti.measurable).aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  have ha0 : 0 ≤ a := hR.trans ha.le
  rw [Real.norm_of_nonneg (mul_nonneg ha0 (nonneg a))]
  exact mul_le_mul_of_nonneg_left (hR₀ a (h_le_hyp_12428.trans ha.le)) ha0

variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem integrable_iff_lem (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  have e := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun a => a * v a) (s := Iio 0)
  rw [show Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 by ext; simp] at e
  simpa [Function.comp_def, neg_mul, IntegrableOn] using e.symm

theorem convex_measure_eq_lem_620 (x : FilteredRingGrading L) : ConvexMeasureNs6 fun a => val (x.step a) :=
  ⟨by simpa [x.bot, CoreArithmeticExtendNs4.val_bot] using CoreArithmeticExtendNs4.tendsto_eq_lem_404 x.anti, 0, x.integrable_eq_fld⟩

theorem mono_eq_lem_108 (x : FilteredRingGrading L) : ConvexMeasureNs6 fun a => mass_2 L - val (x.step (-a)) := by
  have h := (CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 fun a b h => x.anti (neg_le_neg h)).const_sub (mass_2 L)
  rw [neg_surjective.iSup_comp x.step, x.top] at h
  exact ⟨by simpa [mass_2] using h, 0,
    (integrable_iff_lem fun a => mass_2 L - val (x.step a)).1 x.integrable_eq_fld_6⟩

def IsConvexMeasureEventuallyPred20 (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem convex_measure_prop_lem_1640 {s : ℝ → L} (anti : Antitone s) (left : IsConvexMeasureEventuallyPred20 s) {u w : ℝ → ℝ}
    (hu : ConvexMeasureNs6 u) (hw : ConvexMeasureNs6 w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a)
    (lo : ∀ᶠ a in atTop, mass_2 L - val (s (-a)) ≤ w a) : ConvexMeasureRingNs s := by
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (left a), ?_, ?_,
    hu.integrable_eq_lem_52 (fun a b h => convex_measure_le_lem_2072 (anti h)) (fun a => convex_measure_le_lem_4022 _) hi, ?_⟩
  · refine convex_measure_le_lem_2720 (le_of_tendsto (f := fun a => mass_2 L - w a)
      (by simpa using hw.lim.const_sub (mass_2 L)) (lo.mono fun a h => ?_))
    linarith [convex_measure_le_lem_2072 (le_iSup s (-a))]
  · exact convex_measure_le_lem_4276 (ge_of_tendsto hu.lim (hi.mono fun a h => (convex_measure_le_lem_2072 (iInf_le s a)).trans h))
  · exact (integrable_iff_lem fun a => mass_2 L - val (s a)).2
      (hw.integrable_eq_lem_52 (fun a b h => sub_le_sub_left (convex_measure_le_lem_2072 (anti (neg_le_neg h))) _)
        (fun a => sub_nonneg.2 (convex_measure_le_lem_156 _)) lo)

theorem convex_measure_prop_lem_1410 {s : ℝ → L} (anti : Antitone s) (left : IsConvexMeasureEventuallyPred20 s) (x y : FilteredRingGrading L) {k : ℝ}
    (hk : 0 < k) (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k))
    (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : ConvexMeasureRingNs s :=
  convex_measure_prop_lem_1640 anti left ((convex_measure_eq_lem_620 x).core_arithmetic_eq_lem_300 hk) ((mono_eq_lem_108 y).core_arithmetic_eq_lem_300 hk)
    (hi.mono fun _ h => convex_measure_le_lem_2072 h) (lo.mono fun _ h => sub_le_sub_left (convex_measure_le_lem_2072 h) _)

theorem convex_measure_prop_lem_1394 {s : ℝ → L} (anti : Antitone s) (left : IsConvexMeasureEventuallyPred20 s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : ConvexMeasureRingNs s :=
  convex_measure_prop_lem_1640 anti left ConvexMeasureNs6.mvpoly_poly_eq_lem_20 ConvexMeasureNs6.mvpoly_poly_eq_lem_20 (hi.mono fun _ h => by simp [h, CoreArithmeticExtendNs4.val_bot])
    (lo.mono fun _ h => by simp [h, mass_2])

theorem convex_measure_eq_lem_2576 {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : IsConvexMeasureEventuallyPred20 s := by
  intro a
  obtain ⟨b, hb, hb'⟩ := ((h a).and eventually_mem_nhdsWithin).exists
  exact (iInf₂_le b hb').trans hb

theorem abs_iff_lem_216 (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · exact eventually_mem_nhdsWithin.mono fun b hb => iff_of_true ((le_of_lt hb).trans h) h
  · exact Eventually.mono (Ioo_mem_nhdsLT h) fun b hb =>
      iff_of_false (not_le.2 hb.1) (not_le.2 h)

theorem convex_measure_prop_lem_1456 (x : FilteredRingGrading L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem convex_measure_eq_lem_5468 (x : FilteredRingGrading L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  fun i j => ⟨⟨max (i : ℝ) j, max_lt i.2 j.2⟩, x.anti (le_max_left _ _), x.anti (le_max_right _ _)⟩

theorem mono_eventually_lem_2 (x : FilteredRingGrading L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem convex_measure_eq_of_mono_lem_26 (x : FilteredRingGrading L) {g : ℝ → ℝ} (mono : Monotone g)
    (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    ConvexMeasureRingNs fun a => x.step (g a) := by
  refine convex_measure_prop_lem_1410 (fun a b h => x.anti (mono h)) (fun a => convex_measure_prop_lem_1456 x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact (iInf₂_le c hc).trans (x.anti hbc)

end PlacedTensorLiouville.ConvexMeasureNs1504
