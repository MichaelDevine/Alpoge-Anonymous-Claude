module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleFilteredRingGrading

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
  obtain ⟨t, ht⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r t, ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r t))).add (ht.mono_set (Ioi_subset_Ioi (le_max_right r t)))

theorem ConvexMeasureNs6.sum_mem_lem_8 {w : ℝ → ℝ} (hw : ConvexMeasureNs6 w) (C : ℝ) : ConvexMeasureNs6 fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨by simpa using hw.lim.const_mul C, r, ?_⟩
  simp only [mul_left_comm _ C]
  exact hr.const_mul C

theorem ConvexMeasureNs6.core_arithmetic_eq_lem_300 {w : ℝ → ℝ} (hw : ConvexMeasureNs6 w) {k : ℝ} (hk : 0 < k) : ConvexMeasureNs6 fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun a => a * w a) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  simp only [div_eq_mul_inv]
  field_simp

theorem ConvexMeasureNs6.integrable_eq_lem_52 {v w : ℝ → ℝ} (hw : ConvexMeasureNs6 w) (anti : Antitone v) (nonneg : ∀ a, 0 ≤ v a)
    (le : ∀ᶠ a in atTop, v a ≤ w a) : IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨t, ht⟩ := eventually_atTop.1 le
  set R := max 0 (max r t)
  have hR : 0 ≤ R := le_max_left _ _
  have hrR : r ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h_norm_le_hyp_128 : t ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have sum_ne_zero_of_abs_lem : IntegrableOn (fun a => a * v a) (Icc 0 R) :=
    ((anti.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id isCompact_Icc
  have log_eventually_lem_8 : IntegrableOn (fun a => a * v a) (Ioi R) := by
    refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
      (measurable_id.mul anti.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    have ha₀ : 0 ≤ a := hR.trans (le_of_lt ha)
    rw [Real.norm_of_nonneg (mul_nonneg ha₀ (nonneg a))]
    exact mul_le_mul_of_nonneg_left (ht a (h_norm_le_hyp_128.trans (le_of_lt ha))) ha₀
  refine (sum_ne_zero_of_abs_lem.union log_eventually_lem_8).mono_set fun a ha => ?_
  rcases le_or_gt a R with h | h
  · exact Or.inl ⟨le_of_lt ha, h⟩
  · exact Or.inr h

variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem integrable_iff_lem (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  constructor
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Ioi.neg
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Iio.neg

theorem convex_measure_eq_lem_620 (x : FilteredRingGrading L) : ConvexMeasureNs6 fun a => val (x.step a) := by
  refine ⟨?_, 0, x.integrable_eq_fld⟩
  have := tendsto_eq_lem_404 x.anti
  rwa [x.bot, val_bot] at this

theorem mono_eq_lem_108 (x : FilteredRingGrading L) : ConvexMeasureNs6 fun a => mass_2 L - val (x.step (-a)) := by
  refine ⟨?_, 0, (integrable_iff_lem _).1 x.integrable_eq_fld_6⟩
  have mono : Monotone fun a => x.step (-a) := fun a b h => x.anti (neg_le_neg h)
  have top : ⨆ a, x.step (-a) = ⊤ := by rw [← x.top]; exact neg_surjective.iSup_comp x.step
  have := (tendsto_eq_of_mono_lem_2 mono).const_sub (mass_2 L)
  rwa [top, mass_2, sub_self] at this

def IsConvexMeasureEventuallyPred20 (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem convex_measure_prop_lem_1640 {s : ℝ → L} (anti : Antitone s) (left : IsConvexMeasureEventuallyPred20 s) {u w : ℝ → ℝ} (hu : ConvexMeasureNs6 u)
    (hw : ConvexMeasureNs6 w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a) (lo : ∀ᶠ a in atTop, mass_2 L - val (s (-a)) ≤ w a) :
    ConvexMeasureRingNs s where
  anti := anti
  left a := le_antisymm (le_iInf₂ fun _ hb => anti (le_of_lt hb)) (left a)
  top := by
    refine convex_measure_le_lem_2720 (sub_nonpos.1 (ge_of_tendsto hw.lim (lo.mono fun a ha => le_trans ?_ ha)))
    exact sub_le_sub_left (convex_measure_le_lem_2072 (le_iSup s (-a))) _
  bot := convex_measure_le_lem_4276 (ge_of_tendsto hu.lim (hi.mono fun a ha => (convex_measure_le_lem_2072 (iInf_le s a)).trans ha))
  integrable_eq_fld := hu.integrable_eq_lem_52 (fun _ _ h => convex_measure_le_lem_2072 (anti h)) (fun _ => convex_measure_le_lem_4022 _) hi
  integrable_eq_fld_6 := (integrable_iff_lem fun a => mass_2 L - val (s a)).2 <|
    hw.integrable_eq_lem_52 (fun _ _ h => sub_le_sub_left (convex_measure_le_lem_2072 (anti (neg_le_neg h))) _)
      (fun _ => sub_nonneg.2 (convex_measure_le_lem_156 _)) lo

theorem convex_measure_prop_lem_1410 {s : ℝ → L} (anti : Antitone s) (left : IsConvexMeasureEventuallyPred20 s) (x y : FilteredRingGrading L) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k)) (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : ConvexMeasureRingNs s :=
  convex_measure_prop_lem_1640 anti left ((convex_measure_eq_lem_620 x).core_arithmetic_eq_lem_300 hk) ((mono_eq_lem_108 y).core_arithmetic_eq_lem_300 hk) (hi.mono fun _ h => convex_measure_le_lem_2072 h)
    (lo.mono fun _ h => sub_le_sub_left (convex_measure_le_lem_2072 h) _)

theorem convex_measure_prop_lem_1394 {s : ℝ → L} (anti : Antitone s) (left : IsConvexMeasureEventuallyPred20 s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : ConvexMeasureRingNs s :=
  convex_measure_prop_lem_1640 anti left .mvpoly_poly_eq_lem_20 .mvpoly_poly_eq_lem_20 (hi.mono fun _ h => by rw [h, val_bot])
    (lo.mono fun _ h => by rw [h, mass_2, sub_self])

theorem convex_measure_eq_lem_2576 {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : IsConvexMeasureEventuallyPred20 s := fun a => by
  obtain ⟨b, hb, hba⟩ := ((h a).and self_mem_nhdsWithin).exists
  exact iInf₂_le_of_le b hba hb

theorem abs_iff_lem_216 (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact iff_of_true ((le_of_lt hb).trans h) h
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with b hb
    exact iff_of_false (not_le.2 hb) h.not_ge

theorem convex_measure_prop_lem_1456 (x : FilteredRingGrading L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem convex_measure_eq_lem_5468 (x : FilteredRingGrading L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  Antitone.directed_ge fun _ _ h => x.anti h

theorem mono_eventually_lem_2 (x : FilteredRingGrading L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem convex_measure_eq_of_mono_lem_26 (x : FilteredRingGrading L) {g : ℝ → ℝ} (mono : Monotone g) (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c)
    {k : ℝ} (hk : 0 < k) (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    ConvexMeasureRingNs fun a => x.step (g a) := by
  refine convex_measure_prop_lem_1410 (x.anti.comp_monotone mono) (fun a => convex_measure_prop_lem_1456 x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact iInf₂_le_of_le c hc (x.anti hbc)

end PlacedTensorLiouville.ConvexMeasureNs1504
