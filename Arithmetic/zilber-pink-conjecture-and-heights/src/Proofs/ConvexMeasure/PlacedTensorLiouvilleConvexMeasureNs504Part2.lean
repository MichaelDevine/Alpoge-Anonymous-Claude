module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L] {s s' : ℝ → L} {x y : FilteredRingGrading L}

structure ConvexMeasureNs504 (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem ConvexMeasureNs78.convex_measure_eq_lem_2594 {R : ℝ} (h : ConvexMeasureNs78 x R) : ConvexMeasureNs504 x.step :=
  ⟨x.anti, ⟨-R, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by linarith)⟩⟩

theorem convex_measure_eq_lem_3180 (h : (range x.step).Finite) : ConvexMeasureNs504 x.step :=
  (convex_measure_eq_lem_3892 h).choose_spec.convex_measure_eq_lem_2594

theorem ConvexMeasureNs504.convex_measure_exists_lem_244 (h : ConvexMeasureNs504 s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  refine ⟨|a| + |b|, by positivity, fun c hc => top_unique ?_, fun c hc => bot_unique ?_⟩
  · exact ha.ge.trans (anti (by linarith [neg_abs_le a, abs_nonneg b]))
  · exact (anti (by linarith [le_abs_self b, abs_nonneg a])).trans hb.le

theorem ConvexMeasureNs504.core_arithmetic_prop_lem_12 (h : ConvexMeasureNs504 s) (c : ℝ) : ConvexMeasureNs504 fun a => s (a - c) := by
  obtain ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  exact ⟨fun u v huv => anti (by linarith), ⟨a + c, by simpa using ha⟩, b + c, by simpa using hb⟩

private theorem ConvexMeasureNs504.map₂ {f : L → L → L} (hf : ∀ {a b c d : L}, a ≤ b → c ≤ d → f a c ≤ f b d)
    (ht : f ⊤ ⊤ = ⊤) (hb : f ⊥ ⊥ = ⊥) (h : ConvexMeasureNs504 s) (h' : ConvexMeasureNs504 s') :
    ConvexMeasureNs504 fun a => f (s a) (s' a) := by
  obtain ⟨R, -, hl, hh⟩ := h.convex_measure_exists_lem_244
  obtain ⟨R', -, hl', hh'⟩ := h'.convex_measure_exists_lem_244
  refine ⟨fun a b hab => hf (h.anti hab) (h'.anti hab), ⟨-max R R', ?_⟩, max R R', ?_⟩
  · rw [hl _ (by simp), hl' _ (by simp), ht]
  · rw [hh _ (by simp), hh' _ (by simp), hb]

theorem ConvexMeasureNs504.convex_measure_prop_lem_8 (h : ConvexMeasureNs504 s) (h' : ConvexMeasureNs504 s') : ConvexMeasureNs504 fun a => s a ⊓ s' a :=
  h.map₂ inf_le_inf (by simp) (by simp) h'

theorem ConvexMeasureNs504.abs_eq_lem_14 (h : ConvexMeasureNs504 s) (h' : ConvexMeasureNs504 s') : ConvexMeasureNs504 fun a => s a ⊔ s' a :=
  h.map₂ sup_le_sup (by simp) (by simp) h'

def core_arithmetic_eq_of_matrix_lem_476 (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then mass_2 L else 0

private theorem convex_measure_eq_zero_lem_908 {R : ℝ} (hR : 0 ≤ R) (hl : ∀ a ≤ -R, s a = ⊤) (hh : ∀ a ≥ R, s a = ⊥)
    {a : ℝ} (ha : a ∉ Icc (-R) R) : core_arithmetic_eq_of_matrix_lem_476 s a = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ha
  rcases ha with ha | ha
  · simp [core_arithmetic_eq_of_matrix_lem_476, hl a ha.le, show a < 0 by linarith, mass_2]
  · simp [core_arithmetic_eq_of_matrix_lem_476, hh a ha.le, CoreArithmeticExtendNs4.val_bot, show ¬a < 0 by linarith]

private theorem integrable_eq_lem_96 (h : Antitone s) : Antitone fun a => val (s a) :=
  fun _ _ hab => convex_measure_le_lem_2072 (h hab)

theorem ConvexMeasureNs504.integrable_eq_lem_70 (h : ConvexMeasureNs504 s) : Integrable (core_arithmetic_eq_of_matrix_lem_476 s) := by
  obtain ⟨R, hR, hl, hh⟩ := h.convex_measure_exists_lem_244
  have hm : Measurable (core_arithmetic_eq_of_matrix_lem_476 s) :=
    (integrable_eq_lem_96 h.anti).measurable.sub
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc (-R) R) ?_ fun a ha => ?_
  · refine Measure.integrableOn_of_bounded (M := 2 * mass_2 L) measure_Icc_lt_top.ne
      hm.aestronglyMeasurable (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_le, core_arithmetic_eq_of_matrix_lem_476]
    split_ifs <;> constructor <;> linarith [CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (s a), CoreArithmeticExtendNs4.convex_measure_le_lem_156 (s a)]
  · exact convex_measure_eq_zero_lem_908 hR hl hh ha

theorem convex_measure_eq_lem_7430 (s s' : ℝ → L) (a : ℝ) :
    rel (s a) (s' a) = core_arithmetic_eq_of_matrix_lem_476 s a - core_arithmetic_eq_of_matrix_lem_476 (fun a => s a ⊓ s' a) a := by
  simp [core_arithmetic_eq_of_matrix_lem_476, rel]

theorem integrable_eq_lem_242 (s s' : ℝ → L) (a : ℝ) :
    rel (s a) (s' a) = core_arithmetic_eq_of_matrix_lem_476 (fun a => s a ⊔ s' a) a - core_arithmetic_eq_of_matrix_lem_476 s' a := by
  simp [convex_measure_eq_zero_lem_872, core_arithmetic_eq_of_matrix_lem_476]

theorem ConvexMeasureNs504.integrable_integral_eq_lem_6 (h : ConvexMeasureNs504 s) (h' : ConvexMeasureNs504 s') :
    Integrable fun a => rel (s a) (s' a) :=
  (h.integrable_eq_lem_70.sub (h.convex_measure_prop_lem_8 h').integrable_eq_lem_70).congr
    (ae_of_all _ fun a => (convex_measure_eq_lem_7430 s s' a).symm)

theorem ConvexMeasureNs504.integral_eq_lem_68 (h : ConvexMeasureNs504 s) (h' : ConvexMeasureNs504 s') :
    ∫ a, rel (s a) (s' a) = (∫ a, core_arithmetic_eq_of_matrix_lem_476 s a) - ∫ a, core_arithmetic_eq_of_matrix_lem_476 (fun a => s a ⊓ s' a) a := by
  simp_rw [convex_measure_eq_lem_7430 s s']
  exact integral_sub h.integrable_eq_lem_70 (h.convex_measure_prop_lem_8 h').integrable_eq_lem_70

theorem ConvexMeasureNs504.integral_eq_lem_126 (h : ConvexMeasureNs504 s) (h' : ConvexMeasureNs504 s') :
    ∫ a, rel (s a) (s' a) = (∫ a, core_arithmetic_eq_of_matrix_lem_476 (fun a => s a ⊔ s' a) a) - ∫ a, core_arithmetic_eq_of_matrix_lem_476 s' a := by
  simp_rw [integrable_eq_lem_242 s s']
  exact integral_sub (h.abs_eq_lem_14 h').integrable_eq_lem_70 h'.integrable_eq_lem_70

theorem integral_eq_zero_lem_2 : ConvexMeasureNs78 (0 : FilteredRingGrading L) 0 :=
  ⟨fun a ha => by simp [convex_measure_ne_zero_lem_168, show a ≤ 0 by linarith],
    fun a ha => by simp [convex_measure_ne_zero_lem_168, not_le.2 ha]⟩

theorem ConvexMeasureNs504.integral_eq_lem_234 (h : ConvexMeasureNs504 x.step) : x.integrable_integral_eq_of_tendsto_lem = ∫ a, core_arithmetic_eq_of_matrix_lem_476 x.step a := by
  obtain ⟨R, hR, hl, hh⟩ := h.convex_measure_exists_lem_244
  have e := integral_eq_lem_346 hR (hl _ le_rfl) (fun a ha => hh a ha.le) (propIndicator ⊤)
  simp only [convex_measure_eq_lem_1918, inf_top_eq, convex_measure_eq_lem_3758] at e
  rw [convex_measure_eq_lem_500, abs_eq_zero_lem_96, convex_measure_eq_lem_1096, one_mul] at e
  have hc : IntervalIntegrable (fun a : ℝ => if a < 0 then mass_2 L else 0) volume (-R) R :=
    (show Antitone fun a : ℝ => if a < 0 then mass_2 L else 0 from fun a b hab => by
      dsimp only
      split_ifs <;> linarith [CoreArithmeticExtendNs4.fin_place_log_le_lem (L := L)]).intervalIntegrable
  have hi : ∫ a in (-R)..R, (if a < 0 then mass_2 L else 0) = R * mass_2 L := by
    rw [intervalIntegral.integral_of_le (by linarith),
      show (fun a : ℝ => if a < 0 then mass_2 L else 0) = (Iio 0).indicator fun _ => mass_2 L from rfl,
      integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, setIntegral_const,
      show Iio 0 ∩ Ioc (-R) R = Ioo (-R) 0 by ext; simp; grind]
    simp [hR]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => convex_measure_eq_zero_lem_908 hR hl hh ha,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), e]
  unfold core_arithmetic_eq_of_matrix_lem_476
  rw [intervalIntegral.integral_sub (integrable_eq_lem_96 x.anti).intervalIntegrable hc, hi, mass_2]
  ring

theorem abs_integral_ne_zero_lem : ∫ a, core_arithmetic_eq_of_matrix_lem_476 (0 : FilteredRingGrading L).step a = 0 := by
  rw [← integral_eq_zero_lem_2.convex_measure_eq_lem_2594.integral_eq_lem_234, convex_measure_eq_zero_lem_854]

theorem ConvexMeasureNs504.integrable_eq_lem_38 (hx : ConvexMeasureNs504 x.step) (hy : ConvexMeasureNs504 y.step) :
    IntegrableOn (coeffAbsSumDef x y) (Ioi 0) := by
  obtain ⟨R, -, -, hh⟩ := hx.convex_measure_exists_lem_244
  obtain ⟨R', -, hl', -⟩ := hy.convex_measure_exists_lem_244
  have hint : ∀ r, Integrable fun a => rel (x.step a) (y.step (a - r)) :=
    fun r => hx.integrable_integral_eq_lem_6 (hy.core_arithmetic_prop_lem_12 r)
  have anti : Antitone (coeffAbsSumDef x y) := fun r r' hr => by
    unfold coeffAbsSumDef
    exact integral_mono (hint r') (hint r) fun a => convex_measure_le_lem_3936 _ (hy.anti (by linarith))
  have zero : ∀ r ∈ Ioi (R + R'), coeffAbsSumDef x y r = 0 := fun r hr =>
    integral_eq_zero_of_ae (ae_of_all _ fun a => by
      by_cases ha : R ≤ a
      · simp [hh a ha, rel]
      · simp [hl' (a - r) (by linarith [mem_Ioi.1 hr]), rel])
  refine (((anti.antitoneOn (Icc 0 (R + R'))).integrableOn_isCompact isCompact_Icc).union
    (integrableOn_zero.congr_fun (fun r hr => (zero r hr).symm) measurableSet_Ioi)).mono_set
    fun r (hr : 0 < r) => (le_or_gt r (R + R')).imp (⟨hr.le, ·⟩) id

theorem convex_measure_eventually_lem_144 (hx : (range x.step).Finite) :
    ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  obtain ⟨n, β, -, -, hβ⟩ := convex_measure_le_lem_3354 hx
  filter_upwards [(finite_range β).countable.ae_notMem volume] with a ha
  have : ∀ᶠ b in 𝓝 a, ∀ i, (b ≤ β i ↔ a ≤ β i) := by
    refine eventually_all.2 fun i => ?_
    rcases lt_or_gt_of_ne (fun e => ha ⟨i, e.symm⟩ : a ≠ β i) with h | h
    · filter_upwards [Iio_mem_nhds h] with b hb
      exact iff_of_true hb.le h.le
    · filter_upwards [Ioi_mem_nhds h] with b hb
      exact iff_of_false (not_le.2 hb) (not_le.2 h)
  filter_upwards [this] with b hb
  rw [hβ b, hβ a]
  exact iSup_congr fun i => iSup_congr_Prop (hb i) fun _ => rfl

theorem abs_eq_lem_816 : Dense {y : FilteredRingGrading L | (range y.step).Finite} :=
  abs_eq_lem_1412

theorem convex_measure_eq_lem_798 (hx : (range x.step).Finite) (c : ℝ) : (range (x.convex_measure_eq_lem_126 c).step).Finite :=
  hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - c, (convex_measure_eq_zero_lem_412 x c a).symm⟩)

theorem convex_measure_lt_lem_4 : (range (0 : FilteredRingGrading L).step).Finite :=
  (toFinite ({⊤, ⊥} : Set L)).subset (by rintro _ ⟨a, rfl⟩; rw [convex_measure_ne_zero_lem_168]; split_ifs <;> simp)

theorem abs_eq_lem_826 (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [CoreArithmeticNs3666.zero_smul' x]
    exact convex_measure_lt_lem_4
  · exact hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a / t, (convex_measure_eq_lem_7182 ht x a).symm⟩)

theorem cont_eq_lem_338 (c : ℝ) : Isometry fun x : FilteredRingGrading L => x.convex_measure_eq_lem_126 c :=
  Isometry.of_dist_eq fun x y => convex_measure_eq_lem_4590 x y c

theorem cont_eq_lem_164 : Continuous (integrable_integral_eq_of_tendsto_lem : FilteredRingGrading L → ℝ) :=
  (cont_eq_lem_206.comp ((continuous_const (y := (const 1 : FilteredRingGrading L))).prodMk continuous_id)).congr
    fun x => by simp [convex_measure_eq_lem_1096]

theorem convex_measure_eq_zero_lem_720 : (0 : FilteredRingGrading L).matrix_linear_eq_lem_3254 = 0 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, convex_measure_eq_zero_lem_854, neg_zero, convex_measure_eq_lem_2798]

theorem abs_eq_lem_792 (t : ℝ≥0) (x : FilteredRingGrading L) : (t • x).matrix_linear_eq_lem_3254 = t • x.matrix_linear_eq_lem_3254 := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [CoreArithmeticNs3666.zero_smul', CoreArithmeticNs3666.zero_smul', convex_measure_eq_zero_lem_720]
  · ext a
    simp only [FilteredRingGrading.matrix_linear_eq_lem_3254, convex_measure_eq_zero_lem_412, integral_le_lem_12, convex_measure_eq_lem_7182 ht]
    congr 1
    field_simp

end FilteredRingGrading
end PlacedTensorLiouville
