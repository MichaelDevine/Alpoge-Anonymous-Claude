module

public import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L : Type*} [aux_sym_7861 L] {s s' : ℝ → L} {x y : aux_sym_6440 L}

structure AuxNs1718 (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem AuxNs381.aux_sym_3831 {R : ℝ} (h : AuxNs381 x R) : AuxNs1718 x.step :=
  ⟨x.anti, ⟨-R, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by linarith)⟩⟩

theorem aux_lem_14077 (h : (range x.step).Finite) : AuxNs1718 x.step :=
  (nnreal_exists_lem_5 h).choose_spec.aux_sym_3831

theorem AuxNs1718.aux_lem_15416 (h : AuxNs1718 s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  refine ⟨|a| + |b|, by positivity, fun c hc => top_unique ?_, fun c hc => bot_unique ?_⟩
  · exact ha.ge.trans (anti (by linarith [neg_abs_le a, abs_nonneg b]))
  · exact (anti (by linarith [le_abs_self b, abs_nonneg a])).trans hb.le

theorem AuxNs1718.aux_sym_60 (h : AuxNs1718 s) (c : ℝ) : AuxNs1718 fun a => s (a - c) := by
  obtain ⟨anti, ⟨a, ha⟩, b, hb⟩ := h
  exact ⟨fun u v huv => anti (by linarith), ⟨a + c, by simpa using ha⟩, b + c, by simpa using hb⟩

private theorem AuxNs1718.map₂ {f : L → L → L} (hf : ∀ {a b c d : L}, a ≤ b → c ≤ d → f a c ≤ f b d)
    (ht : f ⊤ ⊤ = ⊤) (hb : f ⊥ ⊥ = ⊥) (h : AuxNs1718 s) (h' : AuxNs1718 s') :
    AuxNs1718 fun a => f (s a) (s' a) := by
  obtain ⟨R, -, hl, hh⟩ := h.aux_lem_15416
  obtain ⟨R', -, hl', hh'⟩ := h'.aux_lem_15416
  refine ⟨fun a b hab => hf (h.anti hab) (h'.anti hab), ⟨-max R R', ?_⟩, max R R', ?_⟩
  · rw [hl _ (by simp), hl' _ (by simp), ht]
  · rw [hh _ (by simp), hh' _ (by simp), hb]

theorem AuxNs1718.aux_decl_208 (h : AuxNs1718 s) (h' : AuxNs1718 s') : AuxNs1718 fun a => s a ⊓ s' a :=
  h.map₂ inf_le_inf (by simp) (by simp) h'

theorem AuxNs1718.aux_decl_213 (h : AuxNs1718 s) (h' : AuxNs1718 s') : AuxNs1718 fun a => s a ⊔ s' a :=
  h.map₂ sup_le_sup (by simp) (by simp) h'

def aux_sym_5807 (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then aux_sym_127 L else 0

private theorem aux_eq_zero_lem_1734 {R : ℝ} (hR : 0 ≤ R) (hl : ∀ a ≤ -R, s a = ⊤) (hh : ∀ a ≥ R, s a = ⊥)
    {a : ℝ} (ha : a ∉ Icc (-R) R) : aux_sym_5807 s a = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ha
  rcases ha with ha | ha
  · simp [aux_sym_5807, hl a ha.le, show a < 0 by linarith, aux_sym_127]
  · simp [aux_sym_5807, hh a ha.le, aux_sym_7861.val_bot, show ¬a < 0 by linarith]

private theorem aux_lem_14652 (h : Antitone s) : Antitone fun a => val (s a) :=
  fun _ _ hab => aux_sym_5520 (h hab)

theorem AuxNs1718.integrable_lem_30 (h : AuxNs1718 s) : Integrable (aux_sym_5807 s) := by
  obtain ⟨R, hR, hl, hh⟩ := h.aux_lem_15416
  have hm : Measurable (aux_sym_5807 s) :=
    (aux_lem_14652 h.anti).measurable.sub
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Icc (-R) R) ?_ fun a ha => ?_
  · refine Measure.integrableOn_of_bounded (M := 2 * aux_sym_127 L) measure_Icc_lt_top.ne
      hm.aestronglyMeasurable (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_le, aux_sym_5807]
    split_ifs <;> constructor <;> linarith [aux_sym_7861.aux_sym_10201 (s a), aux_sym_7861.aux_sym_630 (s a)]
  · exact aux_eq_zero_lem_1734 hR hl hh ha

theorem aux_eq_lem_16015 (s s' : ℝ → L) (a : ℝ) :
    rel (s a) (s' a) = aux_sym_5807 s a - aux_sym_5807 (fun a => s a ⊓ s' a) a := by
  simp [aux_sym_5807, rel]

theorem aux_eq_lem_15328 (s s' : ℝ → L) (a : ℝ) :
    rel (s a) (s' a) = aux_sym_5807 (fun a => s a ⊔ s' a) a - aux_sym_5807 s' a := by
  simp [aux_eq_lem_12754, aux_sym_5807]

theorem AuxNs1718.integrable_lem_19 (h : AuxNs1718 s) (h' : AuxNs1718 s') :
    Integrable fun a => rel (s a) (s' a) :=
  (h.integrable_lem_30.sub (h.aux_decl_208 h').integrable_lem_30).congr
    (ae_of_all _ fun a => (aux_eq_lem_16015 s s' a).symm)

theorem AuxNs1718.integral_eq_lem_18 (h : AuxNs1718 s) (h' : AuxNs1718 s') :
    ∫ a, rel (s a) (s' a) = (∫ a, aux_sym_5807 s a) - ∫ a, aux_sym_5807 (fun a => s a ⊓ s' a) a := by
  simp_rw [aux_eq_lem_16015 s s']
  exact integral_sub h.integrable_lem_30 (h.aux_decl_208 h').integrable_lem_30

theorem AuxNs1718.integral_eq_lem_34 (h : AuxNs1718 s) (h' : AuxNs1718 s') :
    ∫ a, rel (s a) (s' a) = (∫ a, aux_sym_5807 (fun a => s a ⊔ s' a) a) - ∫ a, aux_sym_5807 s' a := by
  simp_rw [aux_eq_lem_15328 s s']
  exact integral_sub (h.aux_decl_213 h').integrable_lem_30 h'.integrable_lem_30

theorem aux_lem_2976 : AuxNs381 (0 : aux_sym_6440 L) 0 :=
  ⟨fun a ha => by simp [aux_sym_8603, show a ≤ 0 by linarith],
    fun a ha => by simp [aux_sym_8603, not_le.2 ha]⟩

theorem AuxNs1718.aux_sym_5814 (h : AuxNs1718 x.step) : x.aux_sym_181 = ∫ a, aux_sym_5807 x.step a := by
  obtain ⟨R, hR, hl, hh⟩ := h.aux_lem_15416
  have e := integral_eq_lem_85 hR (hl _ le_rfl) (fun a ha => hh a ha.le) (aux_sym_294 ⊤)
  simp only [aux_eq_lem_4130, inf_top_eq, aux_eq_lem_8348] at e
  rw [aux_sym_876, aux_eq_lem_4087, aux_eq_lem_2372, one_mul] at e
  have hc : IntervalIntegrable (fun a : ℝ => if a < 0 then aux_sym_127 L else 0) volume (-R) R :=
    (show Antitone fun a : ℝ => if a < 0 then aux_sym_127 L else 0 from fun a b hab => by
      dsimp only
      split_ifs <;> linarith [aux_sym_7861.aux_sym_505 (L := L)]).intervalIntegrable
  have hi : ∫ a in (-R)..R, (if a < 0 then aux_sym_127 L else 0) = R * aux_sym_127 L := by
    rw [intervalIntegral.integral_of_le (by linarith),
      show (fun a : ℝ => if a < 0 then aux_sym_127 L else 0) = (Iio 0).indicator fun _ => aux_sym_127 L from rfl,
      integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, setIntegral_const,
      show Iio 0 ∩ Ioc (-R) R = Ioo (-R) 0 by ext; simp; grind]
    simp [hR]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => aux_eq_zero_lem_1734 hR hl hh ha,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), e]
  unfold aux_sym_5807
  rw [intervalIntegral.integral_sub (aux_lem_14652 x.anti).intervalIntegrable hc, hi, aux_sym_127]
  ring

theorem integral_eq_zero_lem_3 : ∫ a, aux_sym_5807 (0 : aux_sym_6440 L).step a = 0 := by
  rw [← aux_lem_2976.aux_sym_3831.aux_sym_5814, aux_sym_8397]

theorem AuxNs1718.integrable_lem_15 (hx : AuxNs1718 x.step) (hy : AuxNs1718 y.step) :
    IntegrableOn (aux_sym_3447 x y) (Ioi 0) := by
  obtain ⟨R, -, -, hh⟩ := hx.aux_lem_15416
  obtain ⟨R', -, hl', -⟩ := hy.aux_lem_15416
  have hint : ∀ r, Integrable fun a => rel (x.step a) (y.step (a - r)) :=
    fun r => hx.integrable_lem_19 (hy.aux_sym_60 r)
  have anti : Antitone (aux_sym_3447 x y) := fun r r' hr => by
    unfold aux_sym_3447
    exact integral_mono (hint r') (hint r) fun a => aux_le_lem_9646 _ (hy.anti (by linarith))
  have zero : ∀ r ∈ Ioi (R + R'), aux_sym_3447 x y r = 0 := fun r hr =>
    integral_eq_zero_of_ae (ae_of_all _ fun a => by
      by_cases ha : R ≤ a
      · simp [hh a ha, rel]
      · simp [hl' (a - r) (by linarith [mem_Ioi.1 hr]), rel])
  refine (((anti.antitoneOn (Icc 0 (R + R'))).integrableOn_isCompact isCompact_Icc).union
    (integrableOn_zero.congr_fun (fun r hr => (zero r hr).symm) measurableSet_Ioi)).mono_set
    fun r (hr : 0 < r) => (le_or_gt r (R + R')).imp (⟨hr.le, ·⟩) id

theorem eventually_nhds_eq_lem_13 (hx : (range x.step).Finite) :
    ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  obtain ⟨n, β, -, -, hβ⟩ := i_sup_le_lem_24 hx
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

theorem aux_lem_17952 : Dense {y : aux_sym_6440 L | (range y.step).Finite} :=
  aux_lem_30340

theorem aux_lem_3373 (hx : (range x.step).Finite) (c : ℝ) : (range (x.aux_sym_366 c).step).Finite :=
  hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - c, (aux_sym_3903 x c a).symm⟩)

theorem aux_lem_573 : (range (0 : aux_sym_6440 L).step).Finite :=
  (toFinite ({⊤, ⊥} : Set L)).subset (by rintro _ ⟨a, rfl⟩; rw [aux_sym_8603]; split_ifs <;> simp)

theorem of_nnreal_lem_266 (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [aux_sym_10020.zero_smul' x]
    exact aux_lem_573
  · exact hx.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a / t, (aux_sym_10291 ht x a).symm⟩)

theorem aux_lem_28296 (c : ℝ) : Isometry fun x : aux_sym_6440 L => x.aux_sym_366 c :=
  Isometry.of_dist_eq fun x y => dist_eq_lem_94 x y c

theorem continuous_lem_94 : Continuous (aux_sym_181 : aux_sym_6440 L → ℝ) :=
  (continuous_lem_125.comp ((continuous_const (y := (const 1 : aux_sym_6440 L))).prodMk continuous_id)).congr
    fun x => by simp [aux_eq_lem_2372]

theorem aux_eq_zero_lem_1335 : (0 : aux_sym_6440 L).aux_sym_2728 = 0 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_8397, neg_zero, aux_eq_lem_6083]

theorem eq_of_nnreal_lem_268 (t : ℝ≥0) (x : aux_sym_6440 L) : (t • x).aux_sym_2728 = t • x.aux_sym_2728 := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [aux_sym_10020.zero_smul', aux_sym_10020.zero_smul', aux_eq_zero_lem_1335]
  · ext a
    simp only [aux_sym_6440.aux_sym_2728, aux_sym_3903, aux_sym_1080, aux_sym_10291 ht]
    congr 1
    field_simp

end aux_sym_6440
end aux_sym_4249
