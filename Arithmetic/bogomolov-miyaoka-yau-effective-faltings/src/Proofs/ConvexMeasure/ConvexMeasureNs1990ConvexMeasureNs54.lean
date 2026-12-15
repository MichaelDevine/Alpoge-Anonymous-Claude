module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart26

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
  let ⟨a, ha⟩ := p.low
  (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem tensor_liouville_le_lem_6 (p : ConvexMeasureNs54 E e) (t : ℝ) : 0 ≤ e t :=
  let ⟨b, hb⟩ := p.high
  (hb _ (le_max_right t b)).ge.trans (p.anti (le_max_left t b))

theorem convex_measure_iff_lem_300 (p : ConvexMeasureNs54 E e) : 0 ≤ E := (p.tensor_liouville_le_lem_6 0).trans (p.le 0)

theorem convex_measure_iff_lem_366 (p : ConvexMeasureNs54 E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ IsAbsIffPred46 e h ↔ h ≤ e t := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  have bdd : BddAbove {t | h ≤ e t} := ⟨b, fun s hs => le_of_not_gt fun hbs =>
    hh.1.not_ge (le_of_le_of_eq hs (hb s hbs.le))⟩
  have ne : {t | h ≤ e t}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  refine ⟨fun ht => ?_, fun ht => le_csSup bdd ht⟩
  obtain ⟨ε, hε, sum_ne_zero_of_abs_lem⟩ := p.left (IsAbsIffPred46 e h)
  obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (IsAbsIffPred46 e h) hε)
  exact (le_of_le_of_eq hs (sum_ne_zero_of_abs_lem s ⟨lt, le_csSup bdd hs⟩)).trans (p.anti ht)

theorem measurable_eq_lem_104 (p : ConvexMeasureNs54 E e) : AntitoneOn (IsAbsIffPred46 e) (Ioc 0 E) := fun _ h₁ _ h₂ le =>
  (p.convex_measure_iff_lem_366 h₁ _).2 (le.trans ((p.convex_measure_iff_lem_366 h₂ _).1 le_rfl))

theorem measurable_abs_exists_lem (p : ConvexMeasureNs54 E e) : AEMeasurable (IsAbsIffPred46 e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.measurable_eq_lem_104

theorem witt_subspace_exists_lem_6 (p : ConvexMeasureNs54 E e) : ∃ C, ∀ h ∈ Ioc 0 E, |IsAbsIffPred46 e h| ≤ C := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  refine ⟨max |a| |b|, fun h hh => abs_le_max_abs_abs ?_ ?_⟩
  · exact (p.convex_measure_iff_lem_366 hh a).2 (hh.2.trans_eq (ha a le_rfl).symm)
  · exact le_of_not_ge fun le => hh.1.not_ge (((p.convex_measure_iff_lem_366 hh b).1 le).trans_eq (hb b le_rfl))

theorem integrable_eq_lem_20 (p : ConvexMeasureNs54 E e) (p' : ConvexMeasureNs54 E e') :
    IntegrableOn (fun h => IsAbsIffPred46 e h * IsAbsIffPred46 e' h) (Ioc 0 E) := by
  obtain ⟨C, hC⟩ := p.witt_subspace_exists_lem_6
  obtain ⟨C', hC'⟩ := p'.witt_subspace_exists_lem_6
  refine (integrable_const (C * C')).mono' (p.measurable_abs_exists_lem.mul p'.measurable_abs_exists_lem).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun h hh => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem integrable_eq_lem_60 (p : ConvexMeasureNs54 E e) (p' : ConvexMeasureNs54 E e') :
    IntervalIntegrable (fun h => IsAbsIffPred46 e h * IsAbsIffPred46 e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.convex_measure_iff_lem_300).2 (p.integrable_eq_lem_20 p')

def schemes_curves_eq_lem_2 (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (IsAbsIffPred46 e h, IsAbsIffPred46 e' h)

instance : IsFiniteMeasure (schemes_curves_eq_lem_2 E e e') := by unfold schemes_curves_eq_lem_2; infer_instance

theorem convex_measure_eq_lem_5846 (p : ConvexMeasureNs54 E e) (p' : ConvexMeasureNs54 E e') (s t : ℝ) :
    (schemes_curves_eq_lem_2 E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have convexMeasureDef_116 : MeasurableSet (Ici s ×ˢ Ici t) := measurableSet_Ici.prod measurableSet_Ici
  have pre : (fun h => (IsAbsIffPred46 e h, IsAbsIffPred46 e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hh⟩
      exact ⟨hh.1, (p.convex_measure_iff_lem_366 hh s).1 h₁, (p'.convex_measure_iff_lem_366 hh t).1 h₂⟩
    · rintro ⟨h₀, h₁, h₂⟩
      have hh : h ∈ Ioc 0 E := ⟨h₀, h₁.trans (p.le s)⟩
      exact ⟨⟨(p.convex_measure_iff_lem_366 hh s).2 h₁, (p'.convex_measure_iff_lem_366 hh t).2 h₂⟩, hh⟩
  rw [measureReal_def, schemes_curves_eq_lem_2, Measure.map_apply_of_aemeasurable (p.measurable_abs_exists_lem.prodMk p'.measurable_abs_exists_lem) convexMeasureDef_116,
    Measure.restrict_apply' measurableSet_Ioc, pre, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (le_min (p.tensor_liouville_le_lem_6 s) (p'.tensor_liouville_le_lem_6 t))]

theorem integrable_eq_lem_170 (p : ConvexMeasureNs54 E e) (p' : ConvexMeasureNs54 E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (schemes_curves_eq_lem_2 E e e') :=
  (integrable_map_measure (by fun_prop) (p.measurable_abs_exists_lem.prodMk p'.measurable_abs_exists_lem)).2 (p.integrable_eq_lem_20 p')

theorem integral_eq_lem_160 (p : ConvexMeasureNs54 E e) (p' : ConvexMeasureNs54 E e') :
    ∫ z, z.1 * z.2 ∂schemes_curves_eq_lem_2 E e e' = ∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e' h := by
  rw [schemes_curves_eq_lem_2, integral_map (p.measurable_abs_exists_lem.prodMk p'.measurable_abs_exists_lem) (by fun_prop),
    intervalIntegral.integral_of_le p.convex_measure_iff_lem_300]

theorem integral_eq_lem_4 (combinatorics_graph_eq_lem_5482 : ConvexMeasureNs54 E e) (pe' : ConvexMeasureNs54 E e') (pf : ConvexMeasureNs54 F f) (pf' : ConvexMeasureNs54 F f')
    (logSuppCoeffDef : ConvexMeasureNs54 G g) (h_step_hyp_55012 : ConvexMeasureNs54 G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, IsAbsIffPred46 g h * IsAbsIffPred46 g' h =
      (∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e' h) + ∫ h in (0 : ℝ)..F, IsAbsIffPred46 f h * IsAbsIffPred46 f' h := by
  have sum : schemes_curves_eq_lem_2 G g g' = schemes_curves_eq_lem_2 E e e' + schemes_curves_eq_lem_2 F f f' := FilteredRingGrading.convex_measure_eq_lem_4226 fun s t => by
    rw [measureReal_add_apply, logSuppCoeffDef.convex_measure_eq_lem_5846 h_step_hyp_55012, combinatorics_graph_eq_lem_5482.convex_measure_eq_lem_5846 pe', pf.convex_measure_eq_lem_5846 pf', h]
  rw [← logSuppCoeffDef.integral_eq_lem_160 h_step_hyp_55012, ← combinatorics_graph_eq_lem_5482.integral_eq_lem_160 pe', ← pf.integral_eq_lem_160 pf', sum,
    integral_add_measure (combinatorics_graph_eq_lem_5482.integrable_eq_lem_170 pe') (pf.integrable_eq_lem_170 pf')]

theorem integral_eq_lem_158 (combinatorics_graph_eq_lem_5482 : ConvexMeasureNs54 E e) (pf : ConvexMeasureNs54 F f) (logSuppCoeffDef : ConvexMeasureNs54 G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, IsAbsIffPred46 g h * IsAbsIffPred46 g h =
      (∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e h) + ∫ h in (0 : ℝ)..F, IsAbsIffPred46 f h * IsAbsIffPred46 f h := by
  refine integral_eq_lem_4 combinatorics_graph_eq_lem_5482 combinatorics_graph_eq_lem_5482 pf pf logSuppCoeffDef logSuppCoeffDef fun s t => ?_
  rcases le_total s t with st | st
  · rw [min_eq_right (logSuppCoeffDef.anti st), min_eq_right (combinatorics_graph_eq_lem_5482.anti st), min_eq_right (pf.anti st), h]
  · rw [min_eq_left (logSuppCoeffDef.anti st), min_eq_left (combinatorics_graph_eq_lem_5482.anti st), min_eq_left (pf.anti st), h]

theorem convex_measure_eq_zero_of_integral_lem (p : ConvexMeasureNs54 E e) (h : ∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.convex_measure_iff_lem_300, setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => mul_self_nonneg _) (p.integrable_eq_lem_20 p)] at h
  have null : ∀ a b, 0 ≤ a → b ≤ E → (∀ r ∈ Ioc a b, IsAbsIffPred46 e r ≠ 0) → b ≤ a := fun a b ha hb ne => by
    have : volume (Ioc a b) = 0 := by
      refine measure_mono_null (fun r hr => ?_) ((ae_restrict_iff' measurableSet_Ioc).1 h)
      exact fun zero => ne r hr (mul_self_eq_zero.1 (zero ⟨ha.trans_lt hr.1, hr.2.trans hb⟩))
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  refine ⟨fun t ht => le_antisymm (null 0 _ le_rfl (p.le t) fun r hr => ?_) (p.tensor_liouville_le_lem_6 t), fun t ht => ?_⟩
  · exact (ht.trans_le ((p.convex_measure_iff_lem_366 ⟨hr.1, hr.2.trans (p.le t)⟩ t).2 hr.2)).ne'
  · obtain ⟨ε, hε, sum_ne_zero_of_abs_lem⟩ := p.left t
    rw [← sum_ne_zero_of_abs_lem (t - ε / 2) ⟨by linarith, by linarith⟩]
    refine le_antisymm (p.le _) (null _ _ (p.tensor_liouville_le_lem_6 _) le_rfl fun r hr zero => hr.1.not_ge ?_)
    exact (p.convex_measure_iff_lem_366 ⟨(p.tensor_liouville_le_lem_6 _).trans_lt hr.1, hr.2⟩ _).1 (by rw [zero]; linarith)

theorem integral_eq_lem_212 (p : ConvexMeasureNs54 E e) (p' : ConvexMeasureNs54 E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * IsAbsIffPred46 e h - IsAbsIffPred46 e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e h) +
      (∫ h in (0 : ℝ)..E, IsAbsIffPred46 e' h * IsAbsIffPred46 e' h) - 2 * c * ∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e' h := by
  have i₁ := (p.integrable_eq_lem_60 p).const_mul (c ^ 2)
  have i₂ := p'.integrable_eq_lem_60 p'
  have i₃ := (p.integrable_eq_lem_60 p').const_mul (2 * c)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i₁ i₂, ← intervalIntegral.integral_sub (i₁.add i₂) i₃]
  exact intervalIntegral.integral_congr fun h _ => by ring

theorem integral_le_lem_34 (p : ConvexMeasureNs54 E e) (p' : ConvexMeasureNs54 E e') :
    (∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e h) * ∫ h in (0 : ℝ)..E, IsAbsIffPred46 e' h * IsAbsIffPred46 e' h := by
  have := discrim_le_zero (a := ∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, IsAbsIffPred46 e h * IsAbsIffPred46 e' h) (c := ∫ h in (0 : ℝ)..E, IsAbsIffPred46 e' h * IsAbsIffPred46 e' h)
    fun c => by
      have nonneg : 0 ≤ ∫ h in (0 : ℝ)..E, (c * IsAbsIffPred46 e h - IsAbsIffPred46 e' h) ^ 2 :=
        intervalIntegral.integral_nonneg p.convex_measure_iff_lem_300 fun _ _ => sq_nonneg _
      rw [p.integral_eq_lem_212 p'] at nonneg
      linarith
  rw [discrim] at this
  linarith

end ConvexMeasureNs54
end PlacedTensorLiouville.ConvexMeasureNs1990
