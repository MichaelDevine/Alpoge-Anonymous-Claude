module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart57

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1990

structure ConvexMeasureNs54 (E : ℝ) (e : ℝ → ℝ) : Prop where
  anti : Antitone e
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t - ε) t, e s = e t
  low : ∃ a, ∀ t ≤ a, e t = E
  high : ∃ b, ∀ t, b ≤ t → e t = 0

def IsAbsIffPred46 (e : ℝ → ℝ) (h : ℝ) : ℝ := sSup {t | h ≤ e t}

theorem abs_le_lem_242 {e : ℝ → ℝ} {h a : ℝ} (ha : ∀ t, h ≤ e t ↔ t ≤ a) : IsAbsIffPred46 e h = a := by
  rw [IsAbsIffPred46, show {t | h ≤ e t} = Iic a from Set.ext ha, csSup_Iic]

namespace ConvexMeasureNs54
variable {E F G : ℝ} {e e' f f' g g' : ℝ → ℝ}

theorem le (p : ConvexMeasureNs54 E e) (t : ℝ) : e t ≤ E :=
  p.low.elim fun a ha => (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem tensor_liouville_le_lem_6 (p : ConvexMeasureNs54 E e) (t : ℝ) : 0 ≤ e t :=
  p.high.elim fun b hb => (hb _ (le_max_right t b)).symm.le.trans (p.anti (le_max_left t b))

theorem convex_measure_iff_lem_300 (p : ConvexMeasureNs54 E e) : 0 ≤ E :=
  p.low.elim fun a ha => (p.tensor_liouville_le_lem_6 a).trans_eq (ha a le_rfl)

theorem convex_measure_iff_lem_366 (p : ConvexMeasureNs54 E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ IsAbsIffPred46 e h ↔ h ≤ e t := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  have ne : {s | h ≤ e s}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  have bdd : BddAbove {s | h ≤ e s} :=
    ⟨b, fun s (hs : h ≤ e s) => not_lt.1 fun hbs => by linarith [hb s hbs.le, hh.1]⟩
  have mem : h ≤ e (IsAbsIffPred46 e h) := by
    obtain ⟨ε, hε, hc⟩ := p.left (IsAbsIffPred46 e h)
    obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (IsAbsIffPred46 e h) hε)
    exact (hc s ⟨lt, le_csSup bdd hs⟩) ▸ hs
  exact ⟨fun ht => mem.trans (p.anti ht), fun ht => le_csSup bdd ht⟩

theorem measurable_eq_lem_104 (p : ConvexMeasureNs54 E e) : AntitoneOn (IsAbsIffPred46 e) (Ioc 0 E) := fun _ hh _ hh' le =>
  (p.convex_measure_iff_lem_366 hh _).2 (le.trans ((p.convex_measure_iff_lem_366 hh' _).1 le_rfl))

theorem measurable_abs_exists_lem (p : ConvexMeasureNs54 E e) : AEMeasurable (IsAbsIffPred46 e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.measurable_eq_lem_104

theorem witt_subspace_exists_lem_6 (p : ConvexMeasureNs54 E e) : ∃ C, ∀ h ∈ Ioc 0 E, |IsAbsIffPred46 e h| ≤ C := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  refine ⟨max |a| |b|, fun h hh => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [(p.convex_measure_iff_lem_366 hh a).2 (hh.2.trans_eq (ha a le_rfl).symm), neg_abs_le a, le_max_left |a| |b|]
  · have : IsAbsIffPred46 e h < b := not_le.1 fun hbq => by linarith [hb _ hbq, hh.1, (p.convex_measure_iff_lem_366 hh _).1 le_rfl]
    linarith [le_abs_self b, le_max_right |a| |b|]

theorem integrable_eq_lem_20 (p : ConvexMeasureNs54 E e) (p' : ConvexMeasureNs54 E e') :
    IntegrableOn (fun h => IsAbsIffPred46 e h * IsAbsIffPred46 e' h) (Ioc 0 E) := by
  obtain ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩ := And.intro p.witt_subspace_exists_lem_6 p'.witt_subspace_exists_lem_6
  refine Integrable.of_bound (p.measurable_abs_exists_lem.mul p'.measurable_abs_exists_lem).aestronglyMeasurable (C * C')
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun h hh => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem integrable_eq_lem_60 (p : ConvexMeasureNs54 E e) (p' : ConvexMeasureNs54 E e') :
    IntervalIntegrable (fun h => IsAbsIffPred46 e h * IsAbsIffPred46 e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.convex_measure_iff_lem_300).2 (p.integrable_eq_lem_20 p')

def schemes_curves_eq_lem_2 (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (IsAbsIffPred46 e h, IsAbsIffPred46 e' h)

instance : IsFiniteMeasure (schemes_curves_eq_lem_2 E e e') := by unfold schemes_curves_eq_lem_2; infer_instance
private theorem measurable_eq_lem_206 (p : ConvexMeasureNs54 E e) (p' : ConvexMeasureNs54 E e') :
    AEMeasurable (fun h => (IsAbsIffPred46 e h, IsAbsIffPred46 e' h)) (volume.restrict (Ioc 0 E)) :=
  p.measurable_abs_exists_lem.prodMk p'.measurable_abs_exists_lem

theorem convex_measure_eq_lem_5846 (p : ConvexMeasureNs54 E e) (p' : ConvexMeasureNs54 E e') (s t : ℝ) :
    (schemes_curves_eq_lem_2 E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have h_closed_hyp_32 : (fun h => (IsAbsIffPred46 e h, IsAbsIffPred46 e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    exact ⟨fun ⟨⟨hs, ht⟩, h0, hE⟩ =>
        ⟨h0, (p.convex_measure_iff_lem_366 ⟨h0, hE⟩ s).1 hs, (p'.convex_measure_iff_lem_366 ⟨h0, hE⟩ t).1 ht⟩,
      fun ⟨h0, hs, ht⟩ => have hE := hs.trans (p.le s)
        ⟨⟨(p.convex_measure_iff_lem_366 ⟨h0, hE⟩ s).2 hs, (p'.convex_measure_iff_lem_366 ⟨h0, hE⟩ t).2 ht⟩, h0, hE⟩⟩
  rw [schemes_curves_eq_lem_2, measureReal_def, Measure.map_apply_of_aemeasurable (measurable_eq_lem_206 p p')
    (measurableSet_Ici.prod measurableSet_Ici), Measure.restrict_apply' measurableSet_Ioc, h_closed_hyp_32,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_min (p.tensor_liouville_le_lem_6 s) (p'.tensor_liouville_le_lem_6 t))]

theorem integrable_eq_lem_170 (p : ConvexMeasureNs54 E e) (p' : ConvexMeasureNs54 E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (schemes_curves_eq_lem_2 E e e') :=
  (integrable_map_measure (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).aestronglyMeasurable
    (measurable_eq_lem_206 p p')).2 (p.integrable_eq_lem_20 p')

theorem integral_eq_lem_160 (p : ConvexMeasureNs54 E e) (p' : ConvexMeasureNs54 E e') :
    ∫ z, z.1 * z.2 ∂schemes_curves_eq_lem_2 E e e' = ∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e' h := by
  rw [schemes_curves_eq_lem_2, integral_map (measurable_eq_lem_206 p p')
    (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).aestronglyMeasurable,
    intervalIntegral.integral_of_le p.convex_measure_iff_lem_300]

theorem integral_eq_lem_4 (combinatorics_graph_eq_lem_5482 : ConvexMeasureNs54 E e) (pe' : ConvexMeasureNs54 E e') (pf : ConvexMeasureNs54 F f) (pf' : ConvexMeasureNs54 F f')
    (logSuppCoeffDef : ConvexMeasureNs54 G g) (h_step_hyp_55012 : ConvexMeasureNs54 G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, IsAbsIffPred46 g h * IsAbsIffPred46 g' h =
      (∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e' h) + ∫ h in (0 : ℝ)..F, IsAbsIffPred46 f h * IsAbsIffPred46 f' h := by
  have hl : schemes_curves_eq_lem_2 G g g' = schemes_curves_eq_lem_2 E e e' + schemes_curves_eq_lem_2 F f f' := FilteredRingGrading.convex_measure_eq_lem_4226 fun s t => by
    rw [measureReal_add_apply, logSuppCoeffDef.convex_measure_eq_lem_5846 h_step_hyp_55012, combinatorics_graph_eq_lem_5482.convex_measure_eq_lem_5846 pe', pf.convex_measure_eq_lem_5846 pf', h]
  rw [← logSuppCoeffDef.integral_eq_lem_160 h_step_hyp_55012, ← combinatorics_graph_eq_lem_5482.integral_eq_lem_160 pe', ← pf.integral_eq_lem_160 pf', hl,
    integral_add_measure (combinatorics_graph_eq_lem_5482.integrable_eq_lem_170 pe') (pf.integrable_eq_lem_170 pf')]

theorem integral_eq_lem_158 (combinatorics_graph_eq_lem_5482 : ConvexMeasureNs54 E e) (pf : ConvexMeasureNs54 F f) (logSuppCoeffDef : ConvexMeasureNs54 G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, IsAbsIffPred46 g h * IsAbsIffPred46 g h =
      (∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e h) + ∫ h in (0 : ℝ)..F, IsAbsIffPred46 f h * IsAbsIffPred46 f h :=
  integral_eq_lem_4 combinatorics_graph_eq_lem_5482 combinatorics_graph_eq_lem_5482 pf pf logSuppCoeffDef logSuppCoeffDef fun s t => by
    rcases le_total s t with st | st
    · rw [min_eq_right (logSuppCoeffDef.anti st), min_eq_right (combinatorics_graph_eq_lem_5482.anti st), min_eq_right (pf.anti st), h]
    · rw [min_eq_left (logSuppCoeffDef.anti st), min_eq_left (combinatorics_graph_eq_lem_5482.anti st), min_eq_left (pf.anti st), h]

theorem convex_measure_eq_zero_of_integral_lem (p : ConvexMeasureNs54 E e) (h : ∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.convex_measure_iff_lem_300,
    integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) (p.integrable_eq_lem_20 p)] at h
  have h := (ae_restrict_iff' measurableSet_Ioc).1 h
  have key : ∀ c d, 0 ≤ c → c < d → d ≤ E → ∃ x ∈ Ioc c d, IsAbsIffPred46 e x = 0 := fun c d hc hcd hd => by
    by_contra! coeff_ne_zero_of_val_lem
    refine (ENNReal.ofReal_pos.2 (sub_pos.2 hcd)).ne' ((Real.volume_Ioc (a := c) (b := d)).symm.trans <|
      measure_mono_null (fun x hx => ?_) (ae_iff.1 h))
    simp only [mem_ofPred_eq, Pi.zero_apply, mul_self_eq_zero, not_imp]
    exact ⟨⟨hc.trans_lt hx.1, hx.2.trans hd⟩, coeff_ne_zero_of_val_lem x hx⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · by_contra coeff_ne_zero_of_val_lem
    obtain ⟨x, hx, hq⟩ := key 0 (e t) le_rfl ((p.tensor_liouville_le_lem_6 t).lt_of_ne' coeff_ne_zero_of_val_lem) (p.le t)
    linarith [(p.convex_measure_iff_lem_366 ⟨hx.1, hx.2.trans (p.le t)⟩ t).2 hx.2]
  · by_contra coeff_ne_zero_of_val_lem
    obtain ⟨x, hx, hq⟩ := key (e t) E (p.tensor_liouville_le_lem_6 t) ((p.le t).lt_of_ne coeff_ne_zero_of_val_lem) le_rfl
    linarith [not_le.1 ((p.convex_measure_iff_lem_366 ⟨(p.tensor_liouville_le_lem_6 t).trans_lt hx.1, hx.2⟩ t).not.2 (not_le.2 hx.1))]

theorem integral_eq_lem_212 (p : ConvexMeasureNs54 E e) (p' : ConvexMeasureNs54 E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * IsAbsIffPred46 e h - IsAbsIffPred46 e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e h) +
      (∫ h in (0 : ℝ)..E, IsAbsIffPred46 e' h * IsAbsIffPred46 e' h) - 2 * c * ∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e' h := by
  have hq : (fun h => (c * IsAbsIffPred46 e h - IsAbsIffPred46 e' h) ^ 2) = fun h =>
      c ^ 2 * (IsAbsIffPred46 e h * IsAbsIffPred46 e h) + IsAbsIffPred46 e' h * IsAbsIffPred46 e' h - 2 * c * (IsAbsIffPred46 e h * IsAbsIffPred46 e' h) := by
    funext h
    ring
  have core_arithmetic_le_lem_4728 := (p.integrable_eq_lem_60 p).const_mul (c ^ 2)
  rw [hq, intervalIntegral.integral_sub (core_arithmetic_le_lem_4728.add (p'.integrable_eq_lem_60 p'))
    ((p.integrable_eq_lem_60 p').const_mul _), intervalIntegral.integral_add core_arithmetic_le_lem_4728 (p'.integrable_eq_lem_60 p'),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem integral_le_lem_34 (p : ConvexMeasureNs54 E e) (p' : ConvexMeasureNs54 E e') :
    (∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e h) * ∫ h in (0 : ℝ)..E, IsAbsIffPred46 e' h * IsAbsIffPred46 e' h := by
  have hd := discrim_le_zero (K := ℝ) (a := ∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e' h) (c := ∫ h in (0 : ℝ)..E, IsAbsIffPred46 e' h * IsAbsIffPred46 e' h)
    fun c => by
      have := intervalIntegral.integral_nonneg (μ := volume) p.convex_measure_iff_lem_300
        fun h _ => sq_nonneg (c * IsAbsIffPred46 e h - IsAbsIffPred46 e' h)
      rw [p.integral_eq_lem_212 p' c] at this
      nlinarith [this]
  rw [discrim] at hd
  nlinarith [hd]

end ConvexMeasureNs54
end PlacedTensorLiouville.ConvexMeasureNs1990
