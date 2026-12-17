module
public import Proofs.Measure.MeasurableMeasureIntegrableLe66

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace aux_sym_4249.AuxNs6200

structure AuxNs224 (E : ℝ) (e : ℝ → ℝ) : Prop where
  anti : Antitone e
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t - ε) t, e s = e t
  low : ∃ a, ∀ t ≤ a, e t = E
  high : ∃ b, ∀ t, b ≤ t → e t = 0

def auxDef_14205 (e : ℝ → ℝ) (h : ℝ) : ℝ := sSup {t | h ≤ e t}

theorem aux_eq_lem_1642 {e : ℝ → ℝ} {h a : ℝ} (ha : ∀ t, h ≤ e t ↔ t ≤ a) : auxDef_14205 e h = a := by
  rw [auxDef_14205, show {t | h ≤ e t} = Iic a from Set.ext ha, csSup_Iic]

namespace AuxNs224
variable {E F G : ℝ} {e e' f f' g g' : ℝ → ℝ}

theorem le (p : AuxNs224 E e) (t : ℝ) : e t ≤ E :=
  p.low.elim fun a ha => (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem aux_sym_189 (p : AuxNs224 E e) (t : ℝ) : 0 ≤ e t :=
  p.high.elim fun b hb => (hb _ (le_max_right t b)).symm.le.trans (p.anti (le_max_left t b))

theorem aux_le_lem_8474 (p : AuxNs224 E e) : 0 ≤ E :=
  p.low.elim fun a ha => (p.aux_sym_189 a).trans_eq (ha a le_rfl)

theorem aux_iff_lem_2106 (p : AuxNs224 E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ auxDef_14205 e h ↔ h ≤ e t := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  have ne : {s | h ≤ e s}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  have bdd : BddAbove {s | h ≤ e s} :=
    ⟨b, fun s (hs : h ≤ e s) => not_lt.1 fun hbs => by linarith [hb s hbs.le, hh.1]⟩
  have mem : h ≤ e (auxDef_14205 e h) := by
    obtain ⟨ε, hε, hc⟩ := p.left (auxDef_14205 e h)
    obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (auxDef_14205 e h) hε)
    exact (hc s ⟨lt, le_csSup bdd hs⟩) ▸ hs
  exact ⟨fun ht => mem.trans (p.anti ht), fun ht => le_csSup bdd ht⟩

theorem aux_lem_11726 (p : AuxNs224 E e) : AntitoneOn (auxDef_14205 e) (Ioc 0 E) := fun _ hh _ hh' le =>
  (p.aux_iff_lem_2106 hh _).2 (le.trans ((p.aux_iff_lem_2106 hh' _).1 le_rfl))

theorem measurable_measure_lem (p : AuxNs224 E e) : AEMeasurable (auxDef_14205 e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.aux_lem_11726

theorem aux_sym_385 (p : AuxNs224 E e) : ∃ C, ∀ h ∈ Ioc 0 E, |auxDef_14205 e h| ≤ C := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  refine ⟨max |a| |b|, fun h hh => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [(p.aux_iff_lem_2106 hh a).2 (hh.2.trans_eq (ha a le_rfl).symm), neg_abs_le a, le_max_left |a| |b|]
  · have : auxDef_14205 e h < b := not_le.1 fun hbq => by linarith [hb _ hbq, hh.1, (p.aux_iff_lem_2106 hh _).1 le_rfl]
    linarith [le_abs_self b, le_max_right |a| |b|]

theorem integrable_lem_7 (p : AuxNs224 E e) (p' : AuxNs224 E e') :
    IntegrableOn (fun h => auxDef_14205 e h * auxDef_14205 e' h) (Ioc 0 E) := by
  obtain ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩ := And.intro p.aux_sym_385 p'.aux_sym_385
  refine Integrable.of_bound (p.measurable_measure_lem.mul p'.measurable_measure_lem).aestronglyMeasurable (C * C')
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun h hh => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem measure_lem_7 (p : AuxNs224 E e) (p' : AuxNs224 E e') :
    IntervalIntegrable (fun h => auxDef_14205 e h * auxDef_14205 e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.aux_le_lem_8474).2 (p.integrable_lem_7 p')

def aux_decl_3 (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (auxDef_14205 e h, auxDef_14205 e' h)

instance : IsFiniteMeasure (aux_decl_3 E e e') := by unfold aux_decl_3; infer_instance
private theorem measurable_lem_143 (p : AuxNs224 E e) (p' : AuxNs224 E e') :
    AEMeasurable (fun h => (auxDef_14205 e h, auxDef_14205 e' h)) (volume.restrict (Ioc 0 E)) :=
  p.measurable_measure_lem.prodMk p'.measurable_measure_lem

theorem aux_eq_lem_12794 (p : AuxNs224 E e) (p' : AuxNs224 E e') (s t : ℝ) :
    (aux_decl_3 E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have h_step_10179 : (fun h => (auxDef_14205 e h, auxDef_14205 e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    exact ⟨fun ⟨⟨hs, ht⟩, h0, hE⟩ =>
        ⟨h0, (p.aux_iff_lem_2106 ⟨h0, hE⟩ s).1 hs, (p'.aux_iff_lem_2106 ⟨h0, hE⟩ t).1 ht⟩,
      fun ⟨h0, hs, ht⟩ => have hE := hs.trans (p.le s)
        ⟨⟨(p.aux_iff_lem_2106 ⟨h0, hE⟩ s).2 hs, (p'.aux_iff_lem_2106 ⟨h0, hE⟩ t).2 ht⟩, h0, hE⟩⟩
  rw [aux_decl_3, measureReal_def, Measure.map_apply_of_aemeasurable (measurable_lem_143 p p')
    (measurableSet_Ici.prod measurableSet_Ici), Measure.restrict_apply' measurableSet_Ioc, h_step_10179,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_min (p.aux_sym_189 s) (p'.aux_sym_189 t))]

theorem integrable_lem_68 (p : AuxNs224 E e) (p' : AuxNs224 E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (aux_decl_3 E e e') :=
  (integrable_map_measure (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).aestronglyMeasurable
    (measurable_lem_143 p p')).2 (p.integrable_lem_7 p')

theorem integral_eq_lem_42 (p : AuxNs224 E e) (p' : AuxNs224 E e') :
    ∫ z, z.1 * z.2 ∂aux_decl_3 E e e' = ∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e' h := by
  rw [aux_decl_3, integral_map (measurable_lem_143 p p')
    (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).aestronglyMeasurable,
    intervalIntegral.integral_of_le p.aux_le_lem_8474]

theorem integral_lem_2 (aux_sym_9551 : AuxNs224 E e) (pe' : AuxNs224 E e') (pf : AuxNs224 F f) (pf' : AuxNs224 F f')
    (aux_sym_6909 : AuxNs224 G g) (h_step_48701 : AuxNs224 G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, auxDef_14205 g h * auxDef_14205 g' h =
      (∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e' h) + ∫ h in (0 : ℝ)..F, auxDef_14205 f h * auxDef_14205 f' h := by
  have hl : aux_decl_3 G g g' = aux_decl_3 E e e' + aux_decl_3 F f f' := aux_sym_6440.eq_of_measure_lem_8 fun s t => by
    rw [measureReal_add_apply, aux_sym_6909.aux_eq_lem_12794 h_step_48701, aux_sym_9551.aux_eq_lem_12794 pe', pf.aux_eq_lem_12794 pf', h]
  rw [← aux_sym_6909.integral_eq_lem_42 h_step_48701, ← aux_sym_9551.integral_eq_lem_42 pe', ← pf.integral_eq_lem_42 pf', hl,
    integral_add_measure (aux_sym_9551.integrable_lem_68 pe') (pf.integrable_lem_68 pf')]

theorem integral_lem_9 (aux_sym_9551 : AuxNs224 E e) (pf : AuxNs224 F f) (aux_sym_6909 : AuxNs224 G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, auxDef_14205 g h * auxDef_14205 g h =
      (∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e h) + ∫ h in (0 : ℝ)..F, auxDef_14205 f h * auxDef_14205 f h :=
  integral_lem_2 aux_sym_9551 aux_sym_9551 pf pf aux_sym_6909 aux_sym_6909 fun s t => by
    rcases le_total s t with st | st
    · rw [min_eq_right (aux_sym_6909.anti st), min_eq_right (aux_sym_9551.anti st), min_eq_right (pf.anti st), h]
    · rw [min_eq_left (aux_sym_6909.anti st), min_eq_left (aux_sym_9551.anti st), min_eq_left (pf.anti st), h]

theorem eq_zero_of_integral_lem (p : AuxNs224 E e) (h : ∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.aux_le_lem_8474,
    integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) (p.integrable_lem_7 p)] at h
  have h := (ae_restrict_iff' measurableSet_Ioc).1 h
  have key : ∀ c d, 0 ≤ c → c < d → d ≤ E → ∃ x ∈ Ioc c d, auxDef_14205 e x = 0 := fun c d hc hcd hd => by
    by_contra! aux_sym_8036
    refine (ENNReal.ofReal_pos.2 (sub_pos.2 hcd)).ne' ((Real.volume_Ioc (a := c) (b := d)).symm.trans <|
      measure_mono_null (fun x hx => ?_) (ae_iff.1 h))
    simp only [mem_ofPred_eq, Pi.zero_apply, mul_self_eq_zero, not_imp]
    exact ⟨⟨hc.trans_lt hx.1, hx.2.trans hd⟩, aux_sym_8036 x hx⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · by_contra aux_sym_8036
    obtain ⟨x, hx, hq⟩ := key 0 (e t) le_rfl ((p.aux_sym_189 t).lt_of_ne' aux_sym_8036) (p.le t)
    linarith [(p.aux_iff_lem_2106 ⟨hx.1, hx.2.trans (p.le t)⟩ t).2 hx.2]
  · by_contra aux_sym_8036
    obtain ⟨x, hx, hq⟩ := key (e t) E (p.aux_sym_189 t) ((p.le t).lt_of_ne aux_sym_8036) le_rfl
    linarith [not_le.1 ((p.aux_iff_lem_2106 ⟨(p.aux_sym_189 t).trans_lt hx.1, hx.2⟩ t).not.2 (not_le.2 hx.1))]

theorem integral_lem_12 (p : AuxNs224 E e) (p' : AuxNs224 E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * auxDef_14205 e h - auxDef_14205 e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e h) +
      (∫ h in (0 : ℝ)..E, auxDef_14205 e' h * auxDef_14205 e' h) - 2 * c * ∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e' h := by
  have hq : (fun h => (c * auxDef_14205 e h - auxDef_14205 e' h) ^ 2) = fun h =>
      c ^ 2 * (auxDef_14205 e h * auxDef_14205 e h) + auxDef_14205 e' h * auxDef_14205 e' h - 2 * c * (auxDef_14205 e h * auxDef_14205 e' h) := by
    funext h
    ring
  have aux_sym_7635 := (p.measure_lem_7 p).const_mul (c ^ 2)
  rw [hq, intervalIntegral.integral_sub (aux_sym_7635.add (p'.measure_lem_7 p'))
    ((p.measure_lem_7 p').const_mul _), intervalIntegral.integral_add aux_sym_7635 (p'.measure_lem_7 p'),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem integral_le_lem_9 (p : AuxNs224 E e) (p' : AuxNs224 E e') :
    (∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e h) * ∫ h in (0 : ℝ)..E, auxDef_14205 e' h * auxDef_14205 e' h := by
  have hd := discrim_le_zero (K := ℝ) (a := ∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e' h) (c := ∫ h in (0 : ℝ)..E, auxDef_14205 e' h * auxDef_14205 e' h)
    fun c => by
      have := intervalIntegral.integral_nonneg (μ := volume) p.aux_le_lem_8474
        fun h _ => sq_nonneg (c * auxDef_14205 e h - auxDef_14205 e' h)
      rw [p.integral_lem_12 p' c] at this
      nlinarith [this]
  rw [discrim] at hd
  nlinarith [hd]

end AuxNs224
end aux_sym_4249.AuxNs6200
